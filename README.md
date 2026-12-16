# What Does It Take to Believe in Spinoza’s God?

*Formalizing the Ethics and reconstructing its hidden assumptions*

**Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon** · Lean edition 1.4 · 14 December 2026

[Download the release](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.4) · [Lean statement index](writing/Foundations.lean)

Can you believe that two substances identical in every respect are one and still doubt Spinoza’s fifth proposition? Yes. Give one substance attributes *c* and *d*, another *d* and *f*. They differ. Both have *d*. [Leibniz raised this difficulty](https://monadica.org/t/3648-ad-ethicam-b-d-sp-leibniz-s) in his notes on the *Ethics*.

We came to this question after giving [all 259 numbered propositions](https://github.com/alejandroOPI/ethica-five-parts) a formal reading in Lean. We went back through the 85 propositions of Parts I–II and asked what we had contributed to the argument. For each disputed step we tried to build a world in which the other assumptions hold and the conclusion fails.

## I.5 · Keep two of the three

[![Propositio V and its demonstration, page 4 of Spinoza’s Ethics, 1677](edition/facsimiles/ethica-i-5.svg)](https://diglib.hab.de/drucke/ac-343/00052.jpg)

> *In rerum naturâ non possunt dari duæ, aut plures substantiæ ejusdem naturæ, sive attributi.*
>
> There cannot exist in the universe two or more substances having the same nature or attribute.

**Try it with numbers.** Suppose each substance has every attribute except the one bearing its own number. Substances 0 and 1 both have attribute 2. Only the second has attribute 0. The [Lean example](examples/LatinExamples.lean) checks those four facts and uses the shared 2 to refute the rule in this model.

Spinoza’s I.5 rules out distinct substances sharing even one attribute. Assume every substance has an attribute. [We proved](Ethica/Proofs/Principles.lean) that I.5 is equivalent in this setting to three commitments together. Each pair leaves a different possibility open.

| Set aside just this commitment | What the other two allow |
| --- | --- |
| One shared attribute fixes the whole attribute list. | Two substances share *d* while differing over *c* and *f*. This is [Leibniz’s objection](https://monadica.org/t/3648-ad-ethicam-b-d-sp-leibniz-s). |
| The attribute list fixes the modifications. | Twins have exactly the same attributes but different modifications. |
| Attributes and modifications together distinguish substances. | Two substances agree on both lists and still count as two. |

[Run all three counterexamples](examples/TwoOfThree.lean) after building the project.

```sh
lake env lean -DwarningAsError=true examples/TwoOfThree.lean
```

## I.14 · What would I have to rule out?

[![Propositio XIV and its demonstration, page 12 of Spinoza’s Ethics, 1677](edition/facsimiles/ethica-i-14.svg)](https://diglib.hab.de/drucke/ac-343/00060.jpg)

> *Præter Deum nulla dari, neque concipi potest substantia.*
>
> Besides God no substance can be granted or conceived.

**Reverse the rule.** Give each substance only the attribute with its own number. Every attribute now has a bearer. No two substances share an attribute, so I.5 holds. Yet no substance has both 0 and 1. How could any one substance have them all?

Look for *per Prop. 5.* in the demonstration. Spinoza uses I.5 to exclude a second substance once he has invoked God’s existence by I.11. The [second example](examples/LatinExamples.lean) shows why I.5 alone leaves the question open.

```sh
lake env lean -DwarningAsError=true examples/LatinExamples.lean
```

*Scans from Spinoza’s [Opera posthuma](https://diglib.hab.de/drucke/ac-343/start.htm) (1677), Herzog August Bibliothek, Wolfenbüttel, Ac. 343, pp. 4 and 12. Select either image for the full page. The transcriptions of the propositions use s for long ſ and join words across lines. English translation by R. H. M. Elwes (1883).*

The [eight countermodels for I.14](writing/assumptions.md#eight-independent-premises-of-i14) separate those questions. One has a unique candidate for divine substance, with every attribute, absent in every state. Another has a bearer present in just one of two states. In each example seven commitments survive. The eighth tells me exactly where I need an argument.

The [Part I certificate in the five-part edition](https://github.com/alejandroOPI/ethica-five-parts/blob/five-parts-v1.3/writing/part-i-consistency.md) shows that one model realizes all 36 primary readings of Part I. In that model even a necessary substance and a common production order leave room for different dates of action.

We ask how far the same reasoning takes us in Part II. Does one substance imply that a particular body and its idea are one thing? [Two laws agree on every recorded answer](Ethica/Proofs/ObservedIdentity.lean) and differ over which identifications they allow. The [common construction](Ethica/Proofs/CommonHistory.lean) brings selected results together. Joint satisfiability of all 85 readings remains open.

The [joint example](writing/joint-model.md), [assumption guide](writing/assumptions.md) and [proposition ledger](PROOFS.md) distinguish the claims about Spinoza’s Latin from the formal results. Download [Ethica.html](https://github.com/alejandroOPI/ethica-foundations/releases/download/foundations-v1.4/Ethica.html) and open the saved file in a browser to explore the text, dependencies and choices of premises offline.

## Build on the Lean library

You can import the proofs into another Lean project. Use [this toolchain](lean-toolchain) and add the following dependency to your `lakefile.toml`.

```toml
[[require]]
name = "ethica"
git = "https://github.com/alejandroOPI/ethica-foundations.git"
rev = "foundations-v1.4"
```

Save [Extension.lean](examples/Extension.lean) in your project root and run

```sh
lake update
lake build Ethica
lake env lean -DwarningAsError=true Extension.lean
```

The example imports `Ethica` and applies `groundCost` to find a substance present in every state. It explicitly assumes `Ground`, which already entails the reconstruction of I.14. To contribute an alternative proof or counterexample, see [Contributing](CONTRIBUTING.md).

## Reproduce the results

Use Python 3.9 or later and [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.36.0 toolchain. The verification runs locally with no external Lean packages.

```sh
git clone --depth 1 https://github.com/alejandroOPI/ethica-foundations.git
cd ethica-foundations
python3 tools/build.py
python3 tools/replicate.py
lake env lean -DwarningAsError=true writing/Foundations.lean
```

The build regenerates the ledger, explorer and [premise inventory](writing/parts-i-ii.md). The replication script checks 85 primary routes and 326 premise records and validates the index against Lean. The last command prints the 107 statements in index order. The audit accepts only propositional extensionality, classical choice and quotient soundness as logical dependencies.

This snapshot includes the transitive imports of the two-part edition. Some shared definitions and proof dependencies live in modules named for later parts. The scope of the edition is I.1–36 and II.1–49. The ledger grades seven primary arguments as derived and 78 as conditional. Lean checks the implications under their stated hypotheses. Judgments about the text and the adequacy of the models remain open to criticism.

To test a clean checkout, install Node.js, Playwright and Chromium and run `python3 tools/check_clean.py` on the staged files.

## Model layers

**Unified Core** uses the shared ontology directly. **Epistemic/Signal Model** studies evidence, distinctions and access to information. **Local Analogy** denotes a standalone proxy where indicated. [Explicit hypothesis counts](writing/assumptions.md) describe the outer theorem signature. A record can contain many conditions.

## Citation and provenance

Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon. 2026. *What Does It Take to Believe in Spinoza’s God? Formalizing the Ethics and reconstructing its hidden assumptions*. [Lean edition 1.4](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.4).

Alejandro Maza directed the project. GPT-6.3 Astra produced the reconstruction, proofs and manuscript. Gemini 4 Neon conducted the first audit of Parts I–II. Claude Fable 5.2 subsequently compared all 85 primary Lean targets with the Latin. Astra, Neon and Fable are AI systems. This edition has not undergone journal peer review.

The Latin and R. H. M. Elwes’s public-domain English translation come from [Yuki Nakamura’s text collection](https://github.com/Nakammura/spinoza-ethica-lean/tree/6d4c0461265e50a3bbedb640fe60d9ad292b50a7/texts). The [importer](tools/sources.py) pins the revision. The included [Part I definitions](Ethica/PartI/Nakamura/Definitions.lean) retain their [original MIT license](Ethica/PartI/Nakamura/LICENSE).

## Reuse and attribution

These terms cover this repository and the same project materials distributed in [v1.0](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.0), [v1.1](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.1), [v1.2](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.2), [v1.3](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.3) and [v1.4](https://github.com/alejandroOPI/ethica-foundations/releases/tag/foundations-v1.4), including their source archives.

- **Code and proofs** are under the [MIT License](LICENSE). This includes Lean sources, code examples, scripts, build configuration, templates, JavaScript and CSS. You can copy, change and redistribute the software, including commercially. Keep the applicable copyright and permission notices with copies or substantial portions.
- **The paper, original documentation and editorial content** are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([full terms](LICENSE-DOCS)). This includes the manuscript, PDF, explanatory prose, original annotations and curated data. Credit Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon, link to the source and license, retain applicable notices and indicate changes. For example, “Adapted from [What Does It Take to Believe in Spinoza’s God?](https://github.com/alejandroOPI/ethica-foundations) by Alejandro Maza, GPT-6.3 Astra, Claude Fable 5.2 and Neon, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Examples shortened.”
- **Mixed files** such as `Ethica.html` and the statement index retain the terms for each component. The code and Lean statements use MIT, and original editorial prose uses CC BY 4.0.
- **Third-party materials** retain their own terms. Preserve [Yuki Nakamura’s MIT notice](Ethica/PartI/Nakamura/LICENSE) with the included definitions. The public-domain Latin and Elwes translation remain public domain. The project licenses do not cover third-party quotations or embedded fonts.
