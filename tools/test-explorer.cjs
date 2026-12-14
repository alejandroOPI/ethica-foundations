const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const {resolve} = require("node:path");
const {chromium} = require("playwright");

async function check(page) {
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const url = pathToFileURL(resolve(__dirname, "../Ethica.html")).href;
  const search = async query => {
    await page.fill("#search", query);
    await page.press("#search", "Enter");
  };
  await page.goto(url);
  assert.match(await page.textContent("#modelLayer"), /Unified Core.*explicit hypotheses/);
  const layers = await page.evaluate(() => Object.fromEntries(readings.map(r => [label(r.id),r.layer])));
  assert.ok(Object.values(layers).every(layer =>
    ["Unified Core","Epistemic/Signal Model","Local Analogy"].includes(layer)));
  assert.equal(Object.keys(layers).length, 504);
  assert.equal(await page.locator("#books button").count(), 2);
  assert.equal(await page.evaluate(() => texts.length), 85);
  assert.equal(await page.evaluate(() => texts.filter(t => t.audit.groundSources.length > 1).length), 0);
  assert.equal(layers["I.14"], "Unified Core");
  assert.equal(layers["II.34"], "Epistemic/Signal Model");
  await page.click("#audit summary");
  assert.match(await page.textContent("#audit"), /Ethica.Proofs.I.p14/);
  await page.click("#audit summary");
  await page.click("#review > summary");
  await page.waitForSelector("#reviewList option", {state:"attached"});
  assert.equal(await page.locator("#reviewList option").count(), 23);
  await page.selectOption("#reviewList", "243");
  assert.match(await page.textContent("#evidence"), /ExtraContact.boundary/);
  await page.selectOption("#reviewGroup", "Commitment");
  assert.equal(await page.locator("#reviewList option").count(), 257);
  await page.check("#reviewLocal");
  assert.equal(await page.locator("#reviewList option[value='129']").count(), 0);
  assert.equal(await page.locator("#reviewList option[value='7']").count(), 1);
  await page.uncheck("#reviewLocal");
  await page.selectOption("#reviewGroup", "");
  assert.equal(await page.locator("#reviewList option").count(), 326);
  await page.click("#review > summary");
  await page.click("#commitments summary");
  await page.waitForSelector("#experimentMap button");
  assert.equal(await page.locator("#experimentMap button").count(), 85);
  assert.equal(await page.locator("#experimentMap button.off").count(), 66);
  assert.equal(await page.locator("#experimentMap button.off[aria-pressed=true]").count(), 0);
  const checked = await page.evaluate(() => trials.every(trial => {
    if (["ground", "ideas", "naming", "growth"].includes(trial.key)) return true;
    return texts.filter(row => part(row.id) <= 2).every(row =>
      JSON.stringify(trial.affected[row.id] || []) ===
      JSON.stringify(trial.claims.filter(claim => requirements.get(row.id).has(claim))));
  }));
  assert.ok(checked);
  await page.selectOption("#experiment", "ideas");
  await page.getByRole("button", {name:"II.49 ×", exact:true}).click();
  assert.match(await page.textContent("#experimentWhy"), /Ideas parameter/);
  await page.selectOption("#experiment", "naming");
  assert.deepEqual(await page.evaluate(() => texts.filter(t => t.audit.extendedName).map(t => t.id)),
    ["2.13","2.14","2.15","2.19","2.28","2.29","2.38"]);
  await page.selectOption("#experiment", "growth");
  assert.deepEqual(await page.locator("#experimentMap button.off").allTextContents(),
    ["I.16 ×","II.3 ×","II.4 ×","II.5 ×","II.8 ×"]);
  await page.selectOption("#experiment", "order");
  assert.equal(await page.locator("#experimentMap button.off").count(), 1);
  assert.match(await page.textContent("#experimentMap button.off"), /I\.33/);
  await page.selectOption("#experiment", "reason");
  assert.equal(await page.locator("#experimentMap button.off").count(), 73);
  assert.equal(await page.evaluate(() => disabled.size), 0);
  await page.click("#commitments summary");
  await page.click("#audit summary");
  await search("I.14");
  await page.getByText("Sharing one attribute forces agreement on all attributes", {exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.click("#overview summary");
  await page.waitForSelector(".grid button");
  assert.equal(await page.locator(".grid button").count(), 504);
  assert.ok(await page.locator(".grid button.off").count() > 0);
  await page.click("#overview summary");
  await search("I.7");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await page.reload();
  assert.equal(await page.textContent("#place"), "Part I · Proposition 7");
  await search("I.14");
  assert.equal(await page.locator(".focus.off").count(), 1);
  await page.getByRole("button", {name:"I.14 (independence) · Can any premise be dropped?", exact:true}).click();
  assert.equal(await page.locator(".focus.off").count(), 0);
  const [independenceTerm,rows] = await page.evaluate(() => {
    const ns = "Ethica.Proofs.I.GroundAudit.";
    return [signatures[ns+"independent"],calls[ns+"independent"].map(name=>name.slice(ns.length))];
  });
  for (const key of ["Field","Row","Sole","Necessary"]) assert.ok(independenceTerm.includes(key),key);
  for (const key of ["vacant","changingOnly","same","shared","twins","finite","separate","extra","fails"])
    assert.ok(rows.includes(key),key);
  await search("I.14");
  await page.click("#reset");
  assert.equal(await page.locator(".focus.off").count(), 0);
  await search("I.2");
  assert.match(await page.textContent("#audit summary"), /Derived from stated foundations/);
  await search("II.49");
  assert.match(await page.textContent("#audit"), /TextualLimits.imaginative/);
  await page.click("#proofMode");
  await page.check("#primaryOnly");
  assert.match(await page.textContent("#place"), /Part II · Proposition 49/);
  await page.setViewportSize({width:360,height:800});
  const failures = await page.evaluate(() => {
    const issues = [];
    for (const [mode, proofs, rows, filter] of [[false,false,texts], [true,false,readings],
        [true,true,readings], [true,true,texts,true]]) {
      document.querySelector("#primaryOnly").checked = Boolean(filter);
      for (const row of rows) {
        visit(row.id, mode, proofs);
        if (document.body.scrollWidth > innerWidth ||
            document.querySelectorAll("path").length !== document.querySelectorAll("button.node").length ||
            document.querySelector(".focus strong").textContent !== label(row.id)) {
          issues.push(row.id);
        }
      }
    }
    return issues;
  });
  assert.deepEqual(failures, []);
  assert.deepEqual(errors, []);
  console.log("Explorer passed search, persistence, premise changes, and all three graph views.");
}

(async () => {
  const channel = process.env.CHROME_CHANNEL;
  // On macOS Chrome's crash handler can keep Playwright's stderr pipe
  // open after the temporary browser has closed, stalling the clean build.
  const args = process.platform === "darwin" && channel === "chrome"
    ? ["--disable-crashpad-for-testing"] : [];
  const browser = await chromium.launch({channel, args});
  try {
    const page = await browser.newPage({viewport:{width:728,height:900}});
    page.setDefaultTimeout(5000);
    await check(page);
  } finally {
    await browser.close();
  }
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
