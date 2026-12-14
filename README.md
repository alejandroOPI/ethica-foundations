# What fixes a judgment?

*Parallelism, identity and the limits of observation in Spinoza’s Ethics I–II*

**Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon** · Lean edition 1.1 · 13 December 2026

[Download the release](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.1) · [Lean statement index](writing/Foundations.lean)

Can a complete record of bodily acts and judgments establish that the mind and the body are one individual? In one countable model, two causal laws yield the same answers in every recorded exercise. One forces identity even when each individual can rename its questions. The other permits a distinct mind. The difference emerges on inputs outside the record.

## Where to start

- **§§1–6** trace the assumptions about substance, existence, causation, the composition of a mind and the identity of a volition.
- **§§7–13** give the construction. Compare [the identity theorem](Ethica/Proofs/RenamedQuestions.lean) with [the replay counterexample](Ethica/Proofs/ObservedIdentity.lean).
- **§§14–16** examine what holds [in a single model](Ethica/Proofs/CommonHistory.lean) and what the argument leaves open.

The [joint example](writing/joint-model.md), [assumption guide](writing/assumptions.md) and [proposition ledger](PROOFS.md) distinguish the claims about Spinoza’s Latin from the formal results. Download [Ethica.html](https://github.com/alejandroOPI/ethica-foundations/releases/download/foundations-v1.1/Ethica.html) and open the saved file in a browser to explore the text, dependencies and choices of premises offline.

## Reproduce the results

Use Python 3.9 or later and [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.36.0 toolchain. The verification runs locally with no external Lean packages.

```sh
git clone --branch foundations-v1.1 --depth 1 https://github.com/alejandroOPI/ethica-foundations.git
cd ethica-foundations
python3 tools/build.py
python3 tools/replicate.py
lake env lean -DwarningAsError=true writing/Foundations.lean
```

The build regenerates the ledger, explorer and [premise inventory](writing/parts-i-ii.md). The replication script checks 85 primary routes and 326 premise records and validates the index against Lean. The last command prints the 105 statements in index order. The audit accepts only propositional extensionality, classical choice and quotient soundness as logical dependencies.

This snapshot includes the transitive imports of the two-part edition. Some shared definitions and proof dependencies live in modules named for later parts. The scope of the edition is I.1–36 and II.1–49. The ledger grades seven primary arguments as derived and 78 as conditional. Lean checks the implications under their stated hypotheses. Judgments about the text and the adequacy of the models remain open to criticism.

To test a clean checkout, install Node.js, Playwright and Chromium and run `python3 tools/check_clean.py` on the staged files.

## Model layers

**Unified Core** uses the shared ontology directly. **Epistemic/Signal Model** studies evidence, distinctions and access to information. **Local Analogy** denotes a standalone proxy where indicated. [Explicit hypothesis counts](writing/assumptions.md) describe the outer theorem signature. A record can contain many conditions.

## Citation and provenance

Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon. 2026. *What fixes a judgment? Parallelism, identity and the limits of observation in Spinoza’s Ethics I–II*. [Lean edition 1.1](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.1).

Alejandro Maza directed the project. GPT-6.3 Astra and Claude Fable 5.2 are AI systems. Astra produced the reconstruction, the proofs and the manuscript. Fable carried out an independent check of the 85 primary Lean targets against the Latin. Version 1.1 corrects the author credit of version 1.0 and changes nothing else. This edition has not undergone journal peer review.

The Latin and R. H. M. Elwes’s public-domain English translation come from [Yuki Nakamura’s text collection](https://github.com/Nakammura/spinoza-ethica-lean/tree/6d4c0461265e50a3bbedb640fe60d9ad292b50a7/texts). The [importer](tools/sources.py) pins the revision. The included [Part I definitions](Ethica/PartI/Nakamura/Definitions.lean) retain their [original MIT license](Ethica/PartI/Nakamura/LICENSE).
