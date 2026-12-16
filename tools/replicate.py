"""Independently compare the published I–II audit with its inputs after a build."""

from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return (ROOT / name).read_text(encoding="utf8")


def require(test, label):
    if not test:
        raise ValueError(label)


def verify():
    # Use the distribution directly. Do not import the graph or premise builder.
    data = json.loads(read("Ethica.html").split('id="data">')[1].split("</script>")[0])
    keys = [f"{p}.{n}" for p, size in enumerate((36, 49), 1) for n in range(1, size + 1)]
    targets = {t["id"]: t["audit"] for t in data["texts"] if t["id"] in keys}
    require(list(targets) == keys and len(data["texts"]) == 85, "Target inventory")
    sigs = data["signatures"]
    for name, signature in sigs.items():
        report = signature.split("\n\nLean: ")[1]
        if report != "does not depend on any axioms":
            match = re.fullmatch(r"depends on axioms: \[(.*)\]", report)
            require(match and set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)
    # Check the statement inventory against both the edition and Lean.
    for example in ("TwoOfThree", "LatinExamples"):
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", f"examples/{example}.lean"],
                       cwd=ROOT, check=True)
    index = read("writing/Foundations.lean")
    labels = re.findall(r"^-- §(\d+) \|", index, re.M)
    require(labels == [str(i) for i in range(1, 17)], "Index sections")
    entries = re.findall(r"^#check @(\S+)$", index, re.M)
    require(len(set(entries)) == len(entries) == 107,
            "Index statement count")
    require(all(name in sigs for name in entries), "Missing theorem in the edition")
    require(Counter(row["status"] for row in targets.values()) ==
            {"derived": 7, "conditional": 78}, "Index primary grades")
    require(Counter(r["grade"] for r in data["reviews"]) ==
            {"Derived": 28, "Interpretive": 166, "Independent": 109, "Obstruction": 23},
            "Index premise grades")
    printed = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "writing/Foundations.lean"],
        cwd=ROOT, text=True)
    require(re.findall(r"^@?(Ethica\.Proofs\.\S+) :", printed, re.M) == entries,
            "Lean did not print every indexed statement in order")
    print(f"Checked {len(entries)} statements across {len(labels)} sections of the index.")
    layers = dict(line.split("\t") for line in read("edition/layers.tsv").splitlines())
    ledger = read("edition/proofs.tsv").splitlines()
    require(len(ledger) == 85, "Ledger length")
    for line in ledger:
        key, status, note, *_ = line.split("\t")
        if key in targets:
            a = targets[key]
            name = "Ethica.Proofs." + "I" * int(key[0]) + ".p" + key[2:]
            require((status, note, layers[key], name) == (a["status"], a["note"], a["layer"], a["primary"])
                    and name in sigs and a["bodyProofs"] >= a["explicitProofs"], key)
    # Recompute each route backwards, respecting discharges only on that branch.
    routes = {r["id"]: r for r in json.loads(read("edition/readings.json"))}
    refinements = {"1.26a", "1.29", "1.36", "1.36t", "2.13a", "2.44"}

    @lru_cache(None)
    def cost(key):
        item = routes[key]
        inherited = set()
        for dep in item["inputs"]:
            inherited.update(cost("1.16c" if key in refinements and dep == "1.16" else dep))
        return inherited.difference(item.get("supplied", {})).union(item["assumptions"])

    records = data["reviews"]
    require(Counter(r["role"] for r in records) ==
            {"Text": 18, "Derived": 28, "Commitment": 257, "Gap": 23}, "Premise roles")
    for key in keys:
        require(cost(key) == {r["claim"] for r in records if key in r["targets"]}, key)
    for filename, role in (("basis", "Commitment"), ("resolutions", "Gap")):
        expected = {r["claim"]: r for r in records if r["role"] == role}
        for line in read(f"edition/{filename}.tsv").splitlines():
            claim, kind, *_, refs, scope = line.split("\t")
            row = expected.pop(claim)
            require(row["kind"] == kind and row["note"] == ("" if scope == "-" else scope), claim)
            if refs != "-":
                for ref in refs.split():
                    name = "Ethica.Proofs." + ref
                    require(name in sigs and name in row["proofs"], name)
        require(not expected, filename)
    page = read("writing/parts-i-ii.md")
    anchors = re.findall(r'<a id="([^"]+)"></a>', page)
    require(len(anchors) == len(set(anchors)) and set(re.findall(r'\]\(#([^)]+)\)', page)) <= set(anchors),
            "Invalid inventory anchors")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "tools/CheckEnvironment.lean"],
                   cwd=ROOT, check=True)
    print(f"Reproduced {len(keys)} primary routes, {len(records)} premise records and "
          f"{len(sigs)} declaration audits. Checked {len(anchors)} internal anchors.")


if __name__ == "__main__":
    verify()
