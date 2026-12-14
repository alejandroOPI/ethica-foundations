"""Compile Lean, check every displayed declaration, and package the offline explorer."""

import json
import re
import subprocess

from premises import write_inventory
from sources import ROOT, COUNTS, ROMAN


def read(name):
    return (ROOT / "edition" / name).read_text(encoding="utf8")


def catalog():
    texts = json.loads(read("texts.json"))
    readings = json.loads(read("readings.json"))
    expected = [f"{part}.{number}" for part, count in enumerate(COUNTS, 1)
                for number in range(1, count + 1)]
    if [row["id"] for row in texts] != expected:
        raise ValueError("Check the sequence of the 85 propositions")
    known = set()
    for row in texts:
        if not all(row[field] for field in ("latin", "english", "proof")):
            raise ValueError(row["id"])
        if not set(row["cites"]).issubset(known):
            raise ValueError(f"Invalid citation in {row['id']}")
        known.add(row["id"])
    layers = {}
    for line in read("layers.tsv").splitlines():
        key, layer = line.split("\t")
        if key in layers or layer not in {"Unified Core", "Epistemic/Signal Model", "Local Analogy"}:
            raise ValueError(f"Invalid model layer: {line}")
        layers[key] = layer
    if set(layers) != {r["id"] for r in readings}:
        raise ValueError("Supply exactly one model layer for each reading")
    seen = set()
    for row in readings:
        key = row["id"]
        row["layer"] = layers[key]
        if key in seen or key.rstrip("abcdefghijklmnopqrstuvwxyz") not in known:
            raise ValueError(key)
        if not set(row["inputs"]).issubset(seen):
            raise ValueError(f"Unknown or circular input to {key}")
        if not row["results"] or not row["title"].strip() or not row["note"].strip():
            raise ValueError(f"Empty reading at {key}")
        seen.add(key)
    if known - seen:
        raise ValueError(f"Missing readings: {sorted(known - seen)}")
    return texts, readings


def proof_ledger(texts, readings):
    by_id = {row["id"]: row for row in readings}
    reviewed = {}
    for line in read("proofs.tsv").splitlines():
        key, status, note, *tests = line.split("\t")
        if key in reviewed or status not in ("derived", "conditional", "partial") or not note:
            raise ValueError(f"Invalid proof review: {key}")
        if len(set(tests)) != len(tests):
            raise ValueError(f"Duplicate check in proof review: {key}")
        part, number = map(int, key.split("."))
        prefix = f"Ethica.Proofs.{ROMAN[part]}."
        primary = prefix + "p" + str(number)
        reviewed[key] = dict(layer=by_id[key]["layer"], status=status, note=note, primary=primary,
                             tests=[prefix + test for test in tests])
        by_id[key]["results"].insert(0, primary)
    if list(reviewed) != [row["id"] for row in texts]:
        raise ValueError("Proof ledger must cover all 85 targets once, in text order")
    for row in texts:
        row["audit"] = reviewed[row["id"]]


def verify(readings, texts):
    names = list(dict.fromkeys([name for row in readings for name in row["results"]] +
                               [name for row in texts for name in row["audit"]["tests"]] +
                               ["Ethica.Proofs.I.root"]))
    if not all(re.fullmatch(r"Ethica\.[\w.]+", name) for name in names):
        raise ValueError("Invalid Lean declaration name")
    commands = "\n".join(f"#check {name}\n#print axioms {name}" for name in names)
    # Decode names at runtime to avoid compiling a deeply nested list literal.
    audit = """
run_cmd do
  let env ← Lean.getEnv
  let roots := ("THEOREMS".splitOn " ").map String.toName
  for name in roots do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
  let mut seen : Lean.NameSet := {}
  let mut todo := roots
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some entry := env.find? name | throwError "Missing declaration {name}"
    let some value := entry.value? true | continue
    for dep in value.getUsedConstants do
      if (`Ethica).isPrefixOf (Lean.privateToUserName dep) then
        Lean.logInfo (toString name ++ " " ++ toString dep)
        todo := dep :: todo
""".replace("THEOREMS", " ".join(names))
    targets = {row["audit"]["primary"]: row["audit"] for row in texts}
    counter = (ROOT / "tools" / "SignatureAudit.lean").read_text(encoding="utf8")
    audit += counter.replace("PRIMARY_TARGETS", " ".join(targets))
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                            input="import Lean\nimport Ethica\n" + commands + "\n" + audit,
                            stdout=subprocess.PIPE)
    if result.returncode or "sorryAx" in result.stdout:
        raise ValueError(result.stdout)
    signatures = {}
    output = result.stdout
    # Advance through the audit once. Copying the remaining output
    # on every declaration made large inventories quadratic.
    pos = 0
    for name in names:
        marker = f"'{name}' "
        end = output.find(marker, pos)
        signature = output[pos:end]
        if end < 0 or not signature.startswith(name):
            raise ValueError(f"Unexpected Lean output for {name}: {signature}")
        # Lean wraps long lists after commas. Keep the complete axiom list
        # together without joining any lines of the next declaration.
        pos = end + len(marker)
        end = output.index("\n", pos)
        report, pos = output[pos:end], end + 1
        while report.startswith("depends on axioms: [") and report.endswith(","):
            end = output.index("\n", pos)
            more, pos = output[pos:end], end + 1
            report += " " + more.strip()
        if report != "does not depend on any axioms":
            listed = re.fullmatch(r"depends on axioms: \[(.+)\]", report)
            if not listed or set(listed[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"Audit {name}: {report}")
        signatures[name] = signature.strip() + "\n\nLean: " + report
    # Inspect all reachable project bodies, including helpers without an editorial entry.
    bodies = {}
    for line in output[pos:].splitlines():
        if line.startswith("@audit "):
            _, name, outer, used, count, props, grounds, named, extended, paths = line.split(maxsplit=9)
            if name.startswith(("Ethica.Proofs.I.", "Ethica.Proofs.II.")):
                targets[name].update(namedIdeas=named == "true", extendedName=extended == "true",
                                     bodyProofs=int(outer), explicitProofs=int(used))
            targets.pop(name).update(explicit=int(count), hypotheses=int(props),
                                     grounds=int(grounds), groundSources=json.loads(paths))
            continue
        caller, used = line.split()
        bodies.setdefault(caller, []).append(used)
    if targets:
        raise ValueError(f"Missing Lean signature audit for {list(targets)}")
    calls = {name: [used for used in bodies.get(name, ()) if used in signatures] for name in names}
    owners = {row["audit"]["primary"]: row for row in texts}
    reports = {}
    for reading in readings:
        if "reportLemma" not in reading:
            continue
        lemma = reading["reportLemma"]
        if lemma not in reading["results"] or lemma in reports or lemma in owners:
            raise ValueError(f"Invalid report lemma at {reading['id']}")
        reports[lemma] = reading["id"]
    for name, row in owners.items():
        upstream = set()
        todo = list(bodies.get(name, ()))
        while todo:
            dep = todo.pop()
            if dep in upstream:
                continue
            upstream.add(dep)
            if dep not in owners:
                todo.extend(bodies.get(dep, ()))
            elif row["audit"]["status"] == "derived" and owners[dep]["audit"]["status"] != "derived":
                raise ValueError(f"Review dependency: {name} uses {dep}")
        row["audit"]["inputs"] = [other["id"] for theorem, other in owners.items() if theorem in upstream]
        # Report lemmas are visible along the same paths but do not stop traversal.
        row["audit"]["reports"] = [key for lemma, key in reports.items() if lemma in upstream]
    return signatures, calls


def write_ledger(texts):
    # A proposition may have several narrower lemmas. Use the same
    # names as the explorer so their callers remain distinguishable.
    suffixes = json.loads(re.search(r"^const suffixes = (.+);$", read("graph.js"), re.M)[1])
    lines = ["# Proposition ledger", "",
             "Generated by `python3 tools/build.py` after checking the listed theorems in Lean.",
             "Status is an editorial assessment of the stated formalization. See the README for criteria.", "",
             "Model Layer describes the primary reading. Unified Core works directly with the shared ontology. "
             "Epistemic/Signal Model uses access to evidence or mental representations. "
             "Local Analogy isolates a proxy such as a capacity bound or a change in attribution. "
             "See [classification criteria](README.md#model-layers).", "",
             "Explicit hypotheses count proposition-valued explicit parameters in Lean’s outer telescope. "
             "Explicit arguments also include data, functions and records. Implicit parameters are excluded. "
             "A record counts once. See [the field audit](writing/assumptions.md) for bundled conditions. "
             "The [Parts I–II inventory](writing/parts-i-ii.md) traces direct and inherited premises.", "",
             "Uses lists the next proposition theorems reached through project helpers. "
             "Report labels identify narrower lemmas encountered along those paths. "
             "They do not credit the full proposition.", "",
             " · ".join(f"{sum(t['audit']['status'] == s for t in texts)} {s}"
                        for s in ("derived", "conditional", "partial")), ""]
    review = [row for row in texts if len(row["audit"]["groundSources"]) > 1]
    lines.extend(["## Ground inside records", "",
                  f"{len(review)} targets mention multiple frame expressions through direct parameters "
                  "and immediate record fields. Lean groups definitionally equal frames and shows one "
                  "source for each group. The scan includes implicit binders. Deeper fields and equality "
                  "premises require separate review. "
                  "See [the scope of the guard](writing/assumptions.md#scope-of-the-guard).",
                  "", "| Target | Sources of Ground before applying equality premises |",
                  "| --- | --- |"])
    for row in review:
        key = row["id"]
        paths = ", ".join(f"`{path}`" for path in row["audit"]["groundSources"])
        lines.append(f"| [{key}](Ethica.html#{key}) | {paths} |")
    lines.append("")
    for part, count in enumerate(COUNTS, 1):
        rows = [row for row in texts if row["id"].startswith(str(part) + ".")]
        lines.extend([f"## Part {ROMAN[part]} · {count} propositions", "",
                      "| Proposition | Status | Model Layer | Explicit hypotheses | Explicit arguments | Target theorem | Uses | Scope |",
                      "| --- | --- | --- | ---: | ---: | --- | --- | --- |"])
        for row in rows:
            audit = row["audit"]
            name = audit["primary"]
            reports = [key.rstrip("abcdefghijklmnopqrstuvwxyz") + suffixes[key] for key in audit["reports"]]
            uses = ", ".join(audit["inputs"] + reports) or "—"
            link = f"[{row['id']}](Ethica.html#{row['id']})"
            lines.append(f"| {link} | {audit['status']} | {audit['layer']} | {audit['hypotheses']} | {audit['explicit']} | `{name}` | {uses} | {audit['note']} |")
        lines.append("")
    (ROOT / "PROOFS.md").write_text("\n".join(lines), encoding="utf8")


if __name__ == "__main__":
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    texts, readings = catalog()
    proof_ledger(texts, readings)
    signatures, calls = verify(readings, texts)
    write_ledger(texts)
    trials, reviews = write_inventory(texts, readings, signatures)
    data = json.dumps(dict(texts=texts, readings=readings, signatures=signatures, calls=calls, trials=trials, reviews=reviews),
                      ensure_ascii=False).replace("</", "<\\/")
    page = read("index.html").replace("/*STYLE*/", read("style.css"))
    page = page.replace("/*SCRIPT*/", read("graph.js")).replace("/*DATA*/", data)
    target = ROOT / "Ethica.html"
    target.write_text(page, encoding="utf8")
    print(f"{target}: {len(texts)} propositions, {len(readings)} readings, "
          f"{len(signatures)} theorems, {sum(map(len, calls.values()))} direct theorem references")
