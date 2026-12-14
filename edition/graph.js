const byId = id => document.getElementById(id);
const {texts, readings, signatures, calls, trials, reviews} = JSON.parse(byId("data").textContent);
const statements = new Map(texts.map(row => [row.id, row]));
const routes = new Map(readings.map(row => [row.id, row]));
const proofInputs = new Map(readings.map(row => {
  const used = new Set(row.results.flatMap(name => calls[name]));
  const peers = readings.filter(other => other.id !== row.id && other.results.some(name => used.has(name)));
  return [row.id, peers.map(other => other.id)];
}));
const titles = ["God", "Mind"];
const roman = ["I", "II"];
const disabled = new Set();
const base = id => id.replace(/[a-z]+$/, "");
const part = id => Number(id.split(".")[0]);
const suffixes = {"2.24s": " (strict)", "2.15n": " (necessity)", "2.15b": " (constituents)", "2.15a": " (sufficiency)", "2.15x": " (extra input)", "2.15r": " (rules)", "2.15s": " (strict)", "2.31t": " (contributors)", "2.30j": " (joint inputs)", "2.30s": " (sources)", "2.31a": " (explanation)", "2.30a": " (access)", "2.31m": " (same rule)", "2.31d": " (two dates)", "1.29t": " (total)", "1.29c": " (selection)", "1.29b": " (boundary)", "1.29u": " (comparisons)", "1.29w": " (lives)", "1.29s": " (dates)", "1.15a": " (absence)", "1.18p": " (production)", "2.40a": " (answer)", "2.40w": " (act)", "2.43p": " (occurrence)", "2.43s": " (path)", "1.24d": " (production)", "1.24x": " (exclusion)", "1.24c": " (converse)", "1.24r": " (accounts)", "2.40f": " (inference)", "1.30d": " (direct)", "1.30f": " (finite)", "1.30g": " (growth)", "1.30n": " (natures)", "1.30l": " (names)", "1.31r": " (contrast)", "1.31b": " (bearer)", "1.31c": " (requirement)", "1.32a": " (event)", "1.32d": " (exercise)", "1.32f": " (suppliers)", "1.32e": " (eternal)", "1.32h": " (histories)", "1.32t": " (operation)", "2.1t": " (acts)", "2.5r": " (roles)", "2.5t": " (thought)", "2.6r": " (roles)", "2.6s": " (source)", "2.6l": " (survival)", "2.6a": " (assignment)", "2.6v": " (contrast)", "2.6i": " (mode)", "2.7n": " (names)", "2.7m": " (identity)", "2.7p": " (converse)", "2.7d": " (biconditional)", "2.7t": " (acts)", "2.7a": " (analysis)", "2.7i": " (inputs)", "2.7s": " (source)", "2.7c": " (cost)", "2.7b": " (contents)", "2.7w": " (models)", "2.8e": " (expression)", "2.8t": " (mode)", "2.8p": " (transfer)", "2.8w": " (dates compared)", "2.4c": " (candidates)", "2.4d": " (profiles)", "2.4a": " (content)", "2.4m": " (multiplicity)", "2.3c": " (candidates)", "2.3b": " (analysis)", "2.3f": " (formation)", "2.3o": " (obstruction)", "2.1n": " (names)", "2.1p": " (rules)", "2.1f": " (growth)", "2.1c": " (common)", "2.1r": " (regress)", "2.2n": " (names)", "1.31g": " (gap)", "1.31a": " (act)", "2.45r": " (report)", "2.45d": " (duration)", "2.46r": " (report)", "2.46q": " (queries)", "2.46c": " (contact)", "2.47r": " (report)", "2.47e": " (encounter)", "2.47n": " (names)", "2.49r": " (replay)", "2.49c": " (certainty)", "2.49e": " (evening)", "2.40r": " (report)", "2.40c": " (common)", "2.40i": " (images)", "2.41g": " (global)", "2.41u": " (answer)", "2.42g": " (global)", "2.43r": " (report)", "2.43c": " (certainty)", "2.44a": " (grounded)", "2.44r": " (rivals)", "2.44s": " (evening)", "2.44e": " (eternity)", "2.32r": " (report)", "2.32v": " (representatives)", "2.32t": " (truth)", "2.33k": " (retention)", "2.33r": " (report)", "2.33s": " (scope)", "2.33t": " (transfer)", "2.34j": " (judgment)", "2.34d": " (tests)", "2.34x": " (scale)", "2.35j": " (judgment)", "2.35x": " (correction)", "2.34b": " (record)", "2.34l": " (local)", "2.35b": " (stocks)", "2.35e": " (encounter)", "2.35f": " (freedom)", "2.36t": " (total)", "2.36c": " (self)", "2.36x": " (two perceptions)", "2.36r": " (report)", "2.36p": " (other ideas)", "2.37r": " (report)", "2.37s": " (separation)", "2.37i": " (inseparable)", "2.38r": " (report)", "2.38m": " (mark)", "2.38p": " (profiles)", "2.39r": " (report)", "2.39m": " (occasion)", "2.39a": " (aptitude)", "2.24r": " (report)", "2.24l": " (local test)", "2.24x": " (exchange)", "2.24c": " (constitutive acts)", "2.24a": " (additional inputs)", "2.24t": " (two parts)", "2.24f": " (extra reading)", "2.25e": " (separate exercise)", "2.25a": " (input test)", "2.26e": " (exercise)", "2.26x": " (correlated bodies)", "2.27e": " (one encounter)", "2.25r": " (report)", "2.25t": " (responses)", "2.25c": " (coupling)", "2.25m": " (transmission)", "2.26r": " (report)", "2.26t": " (removal)", "2.26c": " (corollary)", "2.26i": " (image)", "2.27r": " (report)", "2.28p": " (profiles)", "2.29p": " (profiles)", "2.27f": " (formation)", "2.28x": " (inputs)", "2.29i": " (identity)", "2.29x": " (all orders)", "2.28r": " (report)", "2.28s": " (scholium)", "2.29r": " (report)", "2.29c": " (corollary)", "2.29s": " (comparison)", "2.29m": " (joint test)", "2.30r": " (report)", "2.30p": " (prior ideas)", "2.30e": " (renewal)", "2.30o": " (open dates)", "2.30w": " (warning)", "2.31r": " (report)", "2.31s": " (survival)", "2.31k": " (corollary)", "2.20r": " (report)", "2.20t": " (dates)", "2.20m": " (comparison)", "2.20a": " (chains)", "2.20c": " (choices)", "2.20s": " (source)", "2.20f": " (suppliers)", "2.20x": " (omission)", "2.20l": " (aligned)", "2.20w": " (obstruction)", "2.20d": " (steps)", "2.21u": " (union)", "2.22h": " (exercise)", "2.22b": " (direct input)", "2.23h": " (reflection)", "2.23x": " (silence)", "2.21b": " (report)", "2.21i": " (individual)", "2.22r": " (report)", "2.22c": " (conditions)", "2.22e": " (exact test)", "2.22f": " (rules)", "2.22v": " (removal)", "2.23r": " (report)", "2.23t": " (transfer)", "2.23c": " (calendar)", "2.17r": " (report)", "2.17d": " (duration)", "2.17m": " (motion)", "2.17c": " (return)", "2.18r": " (report)", "2.18p": " (appearance)", "2.18a": " (archive)", "2.18g": " (companions)", "2.18k": " (cue test)", "2.18i": " (immediate)", "2.18s": " (selection)", "2.18x": " (ambiguity)", "2.19r": " (report)", "2.19s": " (supplies)", "2.19i": " (interruption)", "2.19c": " (contributors)", "2.19b": " (first act)", "2.19d": " (changes)", "2.19x": " (two reports)", "2.19v": " (signals)", "2.19p": " (positive evidence)", "2.14i": " (dates)", "2.14w": " (replacement)", "2.14t": " (trials)", "2.14r": " (report)", "2.14d": " (responses)", "2.14s": " (settings)", "2.14a": " (reversal)", "2.14e": " (extension)", "2.15g": " (given)", "2.15c": " (components)", "2.15f": " (formation)", "2.15p": " (prediction)", "2.15h": " (last step)", "2.15w": " (ancestry)", "2.9t": " (occurrence)", "2.9r": " (choice)", "2.9i": " (test)", "2.9p": " (shared inputs)", "2.9l": " (paired chains)", "2.9w": " (limits)", "2.9u": " (all sources)", "2.9a": " (comparison)", "2.9b": " (selection)", "2.9m": " (paths)", "2.9c": " (events)", "2.9d": " (dates)", "2.9s": " (sufficiency)", "2.10c": " (modes)", "2.10p": " (price)", "2.10f": " (essence)", "2.10w": " (comparison)", "2.10d": " (reciprocal)", "2.10s": " (scholium)", "2.10m": " (monism)", "2.11u": " (omissions)", "2.11a": " (first act)", "2.11b": " (object)", "2.11w": " (limits)", "2.11o": " (priority)", "2.11g": " (absence)", "2.11t": " (mode)", "2.11s": " (focus)", "2.12e": " (input)", "2.12m": " (mind)", "2.12v": " (exercise)", "2.12w": " (contrast)", "2.12r": " (report)", "2.13u": " (production)", "2.13a": " (kinds)", "2.13d": " (presence)", "2.13o": " (profiles)", "2.13w": " (tied)", "2.13b": " (sensation)", "2.13v": " (variation)", "2.13j": " (joint)", "2.13e": " (effects)", "2.13t": " (trace)", "2.13r": " (report)", "2.14c": " (family)", "1.8h": " (independent)", "1.12l": " (survival)", "1.12f": " (pieces)", "1.13c": " (corollary)", "1.12p": " (cover)", "1.12u": " (link)", "1.13m": " (modes)", "1.8i": " (independence)", "1.8d": " (degrees)", "1.12d": " (dilemma)", "1.12c": " (conception)", "1.12j": " (joint)", "1.12t": " (examples)", "1.13d": " (dilemma)", "1.13p": " (partition)", "1.13s": " (scholium)", "1.13t": " (examples)", "1.8k": " (kind)", "1.8s": " (scholium 1)", "1.8r": " (rival)", "1.8p": " (possibility)", "1.8w": " (one world)", "1.8b": " (boundary)", "1.8t": " (countermodels)", "1.8c": " (converse)", "1.8e": " (extent)", "1.8m": " (size)", "1.8a": " (perception)", "1.8x": " (expression)", "2.48a": " (absence)", "2.48r": " (dated)", "2.49d": " (verdict)", "2.49a": " (answer)", "2.49u": " (unique)", "2.49i": " (identity)", "2.49h": " (horse)", "2.49t": " (triangle)", "2.49p": " (pairs)", "2.42e": " (explanation)", "1.26e": " (event)", "1.26a": " (suppliers)", "1.28o": " (origins)", "1.27s": " (silence)", "1.27c": " (complete cause)", "1.27u": " (sharpness)", "1.27d": " (alternatives)", "1.25d": " (demonstration)", "1.25g": " (generation)", "1.25m": " (mediation)", "1.25c": " (composition)", "1.25l": " (source)", "1.25s": " (response)", "2.42v": " (verdict)", "2.41r": " (report)", "2.42m": " (merchant)", "2.42t": " (tests)", "2.11p": " (alone)", "2.34c": " (transfer)", "2.34r": " (report)", "2.34g": " (grounds)", "2.35r": " (report)", "2.35a": " (finite)", "1.33o": " (observations)", "2.11f": " (given)", "2.11i": " (intellect)", "2.11j": " (joint)", "2.21p": " (presence)", "2.21r": " (reflection)", "2.16p": " (perception)", "2.16j": " (contact)", "2.16x": " (three inputs)", "2.17s": " (absence)", "2.17i": " (distinctions)", "2.17x": " (exchange)", "2.17h": " (history)", "2.17b": " (causal chain)", "2.17u": " (every visitor)", "2.7e": " (edges)", "2.7f": " (forward)", "2.7l": " (local)", "2.8c": " (calendar)", "2.8d": " (dates)", "2.32c": " (canonical)", "2.33c": " (canonical)", "1.16c": " (coverage)", "2.6e": " (exclusion)", "1.9c": " (count)", "1.10s": " (alone)", "1.10a": " (inheritance)", "2.1g": " (given)", "2.2g": " (given)", "2.6c": " (closure)", "2.5c": " (closure)", "1.2p": " (primitive)", "1.5n": " (number)", "1.7r": " (rules)", "1.11a": " (absence)", "1.14n": " (number)", "1.14g": " (independence)", "1.5w": " (profile)", "1.6c": " cor.", "1.33h": " (total)", "1.33a": " (source)", "1.33c": " (complete)", "1.33d": " (dates)", "1.33u": " (suppliers)", "1.33g": " (gap)", "1.33p": " (local)", "1.34p": " (profiles)", "1.34t": " (source)", "1.34s": " (loop)", "1.34a": " (action)", "1.34e": " (effects)", "1.35a": " (ability)", "1.35h": " (histories)", "1.35c": " (concept)", "1.35r": " (exercise)", "1.35u": " (range)", "1.35f": " (closure)", "1.36e": " (events)", "1.36o": " (observations)", "1.36d": " (deletion)", "1.36r": " (routes)", "1.36t": " (reductions)", "2.30d": " (one date)", "2.30i": " (ideas)", "2.30f": " (past)", "2.30g": " (governed acts)", "2.30b": " (calendars)", "2.31b": " (comparison)", "2.30c": " (contact)", "2.31g": " (fixed perceptions)", "2.31c": " (contact)"};
const label = id => roman[part(id)-1] + "." + base(id).split(".")[1] + (suffixes[id] || "");
const title = id => routes.get(id)?.title || statements.get(base(id)).english;
let current = "1.14";
let formal = true;
let proofMode = false;
const storageKey = "ethica.foundations.v1";
const offline = location.protocol === "file:";
const primaryOnly = () => proofMode && byId("primaryOnly").checked;

function restore() {
  if (!offline) return;
  try {
    const state = JSON.parse(localStorage.getItem(storageKey));
    if (state && routes.has(state.id)) {
      current = state.id;
      formal = state.formal === true;
      proofMode = formal && state.proofMode === true;
      byId("primaryOnly").checked = state.primaryOnly === true;
      const valid = new Set(readings.flatMap(row => row.assumptions));
      for (const name of state.disabled) if (valid.has(name)) disabled.add(name);
    }
  } catch {}
  const requested = location.hash.slice(1);
  if (routes.has(requested)) current = formal && !primaryOnly() ? requested : base(requested);
}

function make(tag, text, className) {
  const element = document.createElement(tag);
  if (text) element.textContent = text;
  if (className) element.className = className;
  return element;
}

function button(text, action, selected) {
  const element = make("button", text);
  element.onclick = action;
  if (selected !== undefined) element.setAttribute("aria-pressed", selected);
  return element;
}

// A use of a conditional theorem can itself supply its argument.
// Compute the free premises per route so a discharge on one branch
// never cancels an independent requirement on a sibling branch.
const requirements = new Map();
for (const row of readings) {
  const claims = new Set(row.assumptions);
  for (const dep of row.inputs) for (const name of requirements.get(dep)) claims.add(name);
  for (const name of Object.keys(row.supplied || {})) claims.delete(name);
  requirements.set(row.id, claims);
}

function missingPremises() {
  return new Map(readings.map(row => [row.id,
    new Set([...requirements.get(row.id)].filter(name => disabled.has(name)))]));
}

function visit(id, mode = formal, proofs = proofMode) {
  formal = mode && routes.has(id);
  proofMode = formal && proofs;
  current = formal && !primaryOnly() ? id : base(id);
  if (offline && location.hash) {
    try { history.replaceState(null, "", "#" + current); } catch {}
  }
  byId("search").value = "";
  render();
}

function choices() {
  const query = byId("search").value.trim().toLowerCase();
  const searchable = query && formal && !primaryOnly() ? readings : texts;
  const exact = searchable.find(row => query === row.id || query === label(row.id).toLowerCase());
  const rows = exact ? [exact] : searchable.filter(row => {
    if (!query) return part(row.id) === part(current);
    const fields = [row.id, label(row.id), title(row.id)];
    const statement = statements.get(row.id);
    if (statement) fields.push(statement.english, statement.latin);
    return fields
      .some(field => field.toLowerCase().includes(query));
  });
  const select = byId("choose");
  select.replaceChildren();
  if (query) select.add(new Option(rows.length + " matches · select to open", ""));
  for (const row of rows) select.add(new Option(label(row.id) + "  " + title(row.id), row.id));
  if (!query) select.value = base(current);
  return rows;
}

function drawLines() {
  const network = byId("network");
  const svg = network.querySelector("svg");
  const center = network.querySelector(".focus");
  if (!center) return;
  svg.replaceChildren();
  const bounds = network.getBoundingClientRect();
  const focus = center.getBoundingClientRect();
  for (const peer of network.querySelectorAll("button.node")) {
    const rect = peer.getBoundingClientRect();
    const [left, right] = rect.left < focus.left ? [rect, focus] : [focus, rect];
    const start = left.right - bounds.left;
    const end = right.left - bounds.left;
    const middle = (start + end) / 2;
    const first = left.top + left.height / 2 - bounds.top;
    const last = right.top + right.height / 2 - bounds.top;
    const path = document.createElementNS(svg.namespaceURI, "path");
    path.setAttribute("d", "M" + start + " " + first + " C" + middle + " " + first +
      " " + middle + " " + last + " " + end + " " + last);
    const blocked = peer.classList.contains("off") || center.classList.contains("off");
    path.setAttribute("stroke", blocked ? "var(--warn)" : "var(--green)");
    path.setAttribute("stroke-opacity", "0.6");
    if (blocked) path.setAttribute("stroke-dasharray", "3 3");
    path.setAttribute("fill", "none");
    svg.append(path);
  }
}

function connectionMap(source, inputs, missing) {
  if (!byId("overview").open) return;
  const outward = new Map([...source.keys()].map(id => [id, []]));
  for (const row of source.values()) {
    for (const id of inputs(row)) outward.get(id).push(row.id);
  }
  function reachable(next) {
    const seen = new Set([current]);
    for (const id of seen) for (const neighbor of next(id)) seen.add(neighbor);
    seen.delete(current);
    return seen;
  }
  const before = reachable(id => inputs(source.get(id)));
  const after = reachable(id => outward.get(id));
  const map = byId("map");
  const key = make("div", "", "row");
  key.append(make("span", "↑ " + before.size + " upstream", "before"),
    make("span", "↓ " + after.size + " downstream", "after"));
  if (formal && !proofMode && disabled.size) key.append(make("span", "× interrupted", "off"));
  map.replaceChildren(key);
  for (const [index, book] of titles.entries()) {
    const grid = make("div", "", "grid");
    map.append(make("h4", roman[index] + " · " + book), grid);
    for (const id of source.keys()) {
      if (part(id) !== index + 1) continue;
      const interrupted = formal && !proofMode && missing.get(id).size;
      const relation = before.has(id) ? "before" : after.has(id) ? "after" : "";
      const prefix = interrupted ? "×" : relation === "before" ? "↑" : relation ? "↓" : "";
      const cell = button(prefix + id.split(".")[1], () => visit(id), id === current);
      cell.title = label(id) + " · " + title(id);
      cell.setAttribute("aria-label", prefix + " " + cell.title);
      cell.className = interrupted ? "off" : relation;
      grid.append(cell);
    }
  }
}

function graph(missing) {
  const network = byId("network");
  network.replaceChildren(document.createElementNS("http://www.w3.org/2000/svg", "svg"));
  const source = formal && !primaryOnly() ? routes : statements;
  const inputs = row => primaryOnly() ? row.audit.inputs :
    proofMode ? proofInputs.get(row.id) : formal ? row.inputs : row.cites;
  connectionMap(source, inputs, missing);
  const downstream = [...source.values()].filter(row => inputs(row).includes(current));
  const groups = [inputs(source.get(current)), [current], downstream.map(row => row.id)];
  const headings = proofMode ? ["Calls", "Proofs", "Called by"] :
    formal ? ["Uses", "Reading", "Used by"] : ["Cites", "Claim", "Cited by"];
  groups.forEach((ids, index) => {
    const column = make("div", "", "column");
    const nodes = make("div", "", "nodes");
    column.append(make("span", headings[index]), nodes);
    if (!ids.length) nodes.append(make("div", "None indexed", "empty"));
    for (const id of ids) {
      const focus = id === current;
      const node = focus ? make("div", "", "node focus") : button("", () => visit(id));
      node.classList.add("node");
      const blocked = formal && !proofMode && missing.get(id).size > 0;
      if (blocked) node.classList.add("off");
      node.append(make("strong", label(id) + (blocked ? " ×" : "")), make("span", title(id)));
      if (primaryOnly()) {
        const a = statements.get(id).audit;
        node.append(make("small", a.status + " · " + a.layer + " · " + a.hypotheses + " hypotheses"));
      }
      node.title = statements.get(base(id)).english;
      nodes.append(node);
    }
    network.append(column);
  });
  drawLines();
}

function analysis(missing) {
  const panel = byId("analysis");
  panel.replaceChildren();
  const variants = readings.filter(row => base(row.id) === base(current));
  if (!formal || (variants.length > 1 && !primaryOnly())) {
    const links = make("div", "", "row");
    for (const row of variants) links.append(button(label(row.id) + " · " + row.title,
      () => visit(row.id, true), formal && current === row.id));
    panel.append(links);
  }
  if (!formal) return;
  const row = routes.get(current);
  const gaps = missing.get(current);
  const audit = statements.get(base(current)).audit;
  panel.append(make("h3", row.title), make("p", primaryOnly() ? audit.note : row.note));
  const details = make("details");
  details.append(make("summary", "Lean statements and logical axioms"));
  for (const name of primaryOnly() ? [audit.primary] : row.results.filter(n => proofMode || n !== audit.primary)) {
    const used = calls[name];
    const references = used.length ? "\n\nCalls in this edition\n" + used.join("\n") : "";
    details.append(make("pre", signatures[name] + references));
  }
  if (proofMode) {
    details.open = true;
    panel.append(details);
    return;
  }
  const all = requirements.get(current);
  for (const [claim, lemma] of Object.entries(routes.get(current).supplied || {})) {
    panel.append(make("p", "Supplied here by " + lemma + " — " + claim + "."));
  }
  const status = make("p", gaps.size ? gaps.size + (gaps.size === 1 ? " premise is off." : " premises are off.") :
    all.size ? "All listed premises for this route are enabled." : "No adjustable premises for this reading.", gaps.size ? "off" : "");
  status.setAttribute("role", "status");
  panel.append(status);
  for (const name of all) {
    const control = make("input");
    control.type = "checkbox";
    control.checked = !disabled.has(name);
    control.onchange = () => {
      if (control.checked) disabled.delete(name);
      else disabled.add(name);
      render();
      panel.querySelectorAll("input")[Array.from(all).indexOf(name)].focus({preventScroll:true});
    };
    const line = make("label");
    line.append(control, document.createTextNode(name));
    panel.append(line);
  }
  const affected = readings.filter(item => missing.get(item.id).size);
  if (affected.length) {
    const links = make("div", "", "row");
    links.append(make("span", "Interrupted routes"));
    for (const item of affected) links.append(button(label(item.id), () => visit(item.id)));
    panel.append(links);
  }
  panel.append(details);
}

// An isolated comparison for the primary arguments. Premise switches in
// the reading graph remain independent of the selected experiment.
const experiment = byId("experiment");
for (const trial of trials) experiment.add(new Option(trial.title, trial.key));
function compareRoutes() {
  const panel = byId("commitments");
  panel.hidden = part(current) > 2;
  if (panel.hidden || !panel.open) return;
  const trial = trials.find(t => t.key === experiment.value);
  const count = Object.keys(trial.affected).length;
  const primary = texts.filter(row => part(row.id) <= 2);
  byId("experimentNote").textContent = trial.note;
  byId("experimentCount").textContent =
    count + " interrupted · " + (primary.length - count) + " remaining";
  const selected = base(current);
  const map = byId("experimentMap");
  map.replaceChildren();
  for (const row of primary) {
    const id = row.id;
    const reasons = trial.affected[id];
    const node = button(label(id) + (reasons ? " ×" : ""), () => {
      visit(id, true, false);
      byId("audit").open = true;
      map.querySelector('[aria-pressed="true"]').focus({preventScroll:true});
    }, id === selected);
    if (reasons) node.classList.add("off");
    node.title = reasons ? reasons.join(" · ") : "Outside this test";
    map.append(node);
  }
  const why = trial.affected[selected];
  byId("experimentWhy").textContent = label(selected) + " · " +
    (why ? why.join(" · ") : "No dependency detected in this test.");
}
// Evidence follows the scoped I–II routes, independent of graph switches.
function showReview() {
  const panel = byId("review");
  panel.hidden = part(current) > 2;
  if (panel.hidden || !panel.open) return;
  const group = byId("reviewGroup").value;
  const local = byId("reviewLocal").checked;
  const target = base(current);
  const list = byId("reviewList");
  const previous = list.value;
  const matches = reviews.filter(item =>
    (!group || item.role === group || item.kind === group) &&
    (!local || item.targets.includes(target)));
  list.replaceChildren(...matches.map(item => new Option(item.id + " · " + item.claim, item.id)));
  if (matches.some(item => String(item.id) === previous)) list.value = previous;
  list.disabled = !matches.length;
  byId("reviewCount").textContent = matches.length + (local ? " on the route to " + label(target) : " in Parts I–II");
  showEvidence();
}

function showEvidence() {
  const box = byId("evidence");
  const item = reviews.find(r => r.id === Number(byId("reviewList").value));
  box.replaceChildren();
  if (!item) return;
  box.append(make("h3", item.claim), make("strong", [item.role, item.kind].filter(Boolean).join(" · ")),
    make("p", item.scope));
  if (item.note) box.append(make("p", item.note));
  const uses = make("div", "", "row");
  uses.append(make("span", "Introduced at"));
  for (const id of item.owners) uses.append(button(label(id), () => visit(id, true, false)));
  box.append(uses);
  if (item.proofs.length) {
    const statements = make("details");
    statements.append(make("summary", "Evidence in Lean · " + item.proofs.length));
    for (const name of item.proofs) statements.append(make("pre", signatures[name]));
    box.append(statements);
  }
}
byId("review").ontoggle = showReview;
byId("reviewGroup").onchange = showReview;
byId("reviewLocal").onchange = showReview;
byId("reviewList").onchange = showEvidence;

experiment.onchange = compareRoutes;
byId("commitments").ontoggle = compareRoutes;

function render() {
  if (offline) {
    try {
      localStorage.setItem(storageKey, JSON.stringify({id:current, formal, proofMode,
        primaryOnly:byId("primaryOnly").checked, disabled:[...disabled]}));
    } catch {}
  }
  const row = statements.get(base(current));
  const index = texts.indexOf(row);
  const missing = missingPremises();
  byId("books").replaceChildren(...titles.map((title, i) => {
    const tab = button(roman[i], () => visit((i + 1) + ".1"), i + 1 === part(current));
    tab.append(make("small", " · " + title));
    return tab;
  }));
  choices();
  byId("prev").disabled = index === 0;
  byId("next").disabled = index === texts.length - 1;
  byId("prev").onclick = () => visit(texts[index - 1].id);
  byId("next").onclick = () => visit(texts[index + 1].id);
  byId("place").textContent = "Part " + roman[part(current)-1] + " · Proposition " + row.id.split(".")[1];
  byId("statement").textContent = row.english;
  byId("latin").textContent = row.latin;
  byId("proof").textContent = row.proof;
  const audit = row.audit;
  const selected = formal && !primaryOnly() ? routes.get(current) : row;
  const layer = selected.id === row.id ? audit.layer : selected.layer;
  const cost = audit.hypotheses + " explicit hypotheses · " + audit.explicit + " explicit arguments";
  const layerBox = byId("modelLayer");
  layerBox.dataset.layer = layer;
  layerBox.replaceChildren(make("strong", "Model Layer · " + layer),
    make("span", selected.id === row.id ? cost : "Alternative reading · counts below apply to " + label(row.id)));
  const status = {derived:"Derived from stated foundations", conditional:"Conditional on extra premises",
    partial:"Partial result", open:"Open"};
  byId("audit").querySelector("summary").textContent =
    current === row.id ? "Proof audit · " + status[audit.status]
      : "Proof audit · Primary reading of " + label(row.id);
  const report = byId("audit").querySelector("div");
  report.replaceChildren(make("strong", label(row.id) + " · " + audit.layer),
    make("p", cost + ". Records count once. Their fields can impose additional conditions."),
    make("p", audit.note));
  if (audit.groundSources.length > 1) {
    const detail = "Check whether the premises identify these frames or compare separate experiments.";
    report.append(make("p", "Ground occurs at " + audit.groundSources.join(", ") +
      ". These frame expressions differ before applying equality premises. " + detail, "groundReview"));
  }
  if (audit.reports.length) {
    const links = make("div", "", "row");
    links.append(make("span", "Report lemmas used by the target proof"));
    for (const id of audit.reports) {
      const link = button(label(id), () => {
        byId("primaryOnly").checked = false;
        visit(id, true, true);
      });
      link.title = routes.get(id).reportLemma;
      links.append(link);
    }
    report.append(links);
  }
  if (audit.primary) report.append(make("pre", signatures[audit.primary]));
  for (const name of audit.tests) report.append(make("pre", signatures[name]));
  byId("textMode").setAttribute("aria-pressed", !formal);
  byId("leanMode").setAttribute("aria-pressed", formal && !proofMode);
  byId("proofMode").setAttribute("aria-pressed", proofMode);
  byId("reset").disabled = !disabled.size;
  byId("focusFilter").hidden = !proofMode;
  byId("legend").textContent = primaryOnly()
    ? "References among the 85 target theorems, following project helpers until the next target. Each label describes how much of the proposition the theorem covers."
    : proofMode
    ? "Direct references between indexed Lean proofs, grouped by reading. Shared definitions and references within a reading are omitted from the graph."
    : formal
    ? "Uncheck a premise to trace its effect on the proposed arguments. This does not rerun Lean or disprove any claim."
    : "References detected in the first Latin proof. Notes and corollaries link to their parent proposition. Some allusions may be missed.";
  graph(missing);
  analysis(missing);
  compareRoutes();
  showReview();
}

byId("count").textContent = texts.length + " propositions · " + readings.length + " readings";
byId("choose").onchange = event => { if (event.target.value) visit(event.target.value); };
byId("search").oninput = choices;
byId("search").onkeydown = event => {
  if (event.key === "Enter") {
    const first = choices()[0];
    if (first) visit(first.id);
  }
};
byId("reset").onclick = () => { disabled.clear(); render(); };
byId("textMode").onclick = () => visit(base(current), false);
byId("leanMode").onclick = () => visit(current, true, false);
byId("proofMode").onclick = () => visit(current, true, true);
byId("primaryOnly").onchange = () => visit(current);
byId("overview").ontoggle = () => graph(missingPremises());
new ResizeObserver(drawLines).observe(byId("network"));
restore();
render();
