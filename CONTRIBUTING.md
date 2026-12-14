# Contributing to Ethica Foundations

We welcome new Lean arguments, counterexamples, textual corrections and improvements to the tools. For a question about the interpretation, [open an issue](https://github.com/alejandroOPI/ethica-foundations/issues) with the proposition number, the relevant words in the text and the Lean declaration. A small example where two readings disagree helps.

## Start with a theorem

Fork the repository, clone your fork and create a branch from `main`. Install [Elan](https://github.com/leanprover/elan) and use the version in [lean-toolchain](lean-toolchain). Run these commands from the repository root.

```sh
lake build Ethica
lake env lean -DwarningAsError=true examples/Extension.lean
```

Try changing [the example](examples/Extension.lean) in your branch. For instance, can you prove that every substance is present in every state? Look at the uniqueness clause of `Sole` and the conclusion of [groundCost](Ethica/Proofs/Reasons.lean).

- For a new library result, place the proof near its dependencies under `Ethica/Proofs/`. Make sure [Ethica.lean](Ethica.lean) imports it directly or transitively. Use a separate namespace for experiments.
- Name the added assumptions. Explain what the conclusion means in the model, and where the interpretation of the Latin enters. When a premise changes the verdict, include a counterexample if possible.
- Preserve the published statements when adding a competing reading. Keep conditional results marked as such. Avoid proof holes, custom axioms and `native_decide`.

## Check a change

Use Python 3.9 or later. For changes to the edition, edit the inputs in [edition](edition/), then regenerate and check the outputs.

```sh
python3 tools/test_premises.py
python3 tools/build.py
python3 tools/replicate.py
```

Review the diff and include any regenerated [ledger](PROOFS.md), [inventory](writing/parts-i-ii.md) and [explorer](Ethica.html) in the same pull request. The replication tests preserve the index’s 107 statements and its classification counts. Explain any proposed change to those baselines.

For a clean check, stage the files you intend to commit. With Node.js and Playwright available, run the following from the checkout. This tests the Git index, so unstaged changes are excluded.

```sh
npm install --no-save --no-package-lock playwright@1.66.0
npx playwright install chromium
python3 tools/check_clean.py
```

## Submit a pull request

Describe the claim or bug, link the relevant proposition or example, and list the checks you ran. Flag any change in assumptions or model layer. Please submit only material you have the right to share under the [license for that material](README.md#reuse-and-attribution), and preserve third-party notices.
