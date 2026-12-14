# What the signature counts measure

[The ledger](../PROOFS.md) reports two counts computed by [Lean](../tools/SignatureAudit.lean). Explicit arguments include data and hypotheses. Explicit hypotheses are the subset with proposition-valued types. We count the outer dependent function type, including explicit section parameters and any final universal quantifiers or implications at that level. Hidden parameters and fields inside a structure do not contribute separately. The second number measures the size of the interface, never the number of independent philosophical commitments.

## Eight independent premises of I.14

Hold A1, A4 and at least one state fixed. [`groundCost`](../Ethica/Proofs/Reasons.lean) identifies `Ground` under these conditions with the conclusion of I.14 as formalized here. There is one divine substance, no second substance, and that bearer is present in every state. [`GroundAudit.independent`](../Ethica/Proofs/GroundAudit.lean) proves that for each row **exactly the named premise fails**. All seven others hold, and the conclusion fails. Select **I.14 (independence)** in the explorer to inspect the witnesses.

| Omitted field | Lean witness | What the countermodel permits |
| --- | --- | --- |
| `existing` | `vacant` | The unique substance is absent at every state. |
| `reasons` | `changingOnly` | The unique substance occurs at one of two states. |
| `distinction` | `same` | Two substances have all attributes and no modifications to distinguish them. |
| `unity` | `shared` | Substance n lacks just attribute n. Any pair of attributes has a bearer, yet none bears all. |
| `fixed` | `twins` | Two substances have all attributes and different modifications. |
| `abundant` | `finite` | The sole substance has the sole available attribute. It cannot have infinitely many. |
| `joint` | `separate` | Substance n bears only attribute n. Different attributes never occur together. |
| `endowed` | `extra` | A second substance has no attributes. It shares none with the universal bearer. |

[The models of overlap and isolation](../Ethica/Proofs/Independence.lean) separate having all pairs from agreement on the full attribute profile. [The twins](../Ethica/Proofs/Coverage.lean) and [the indistinguishable pair](../Ethica/Proofs/Principles.lean) separate modifications from the tests that identify substances. The vacant frame and the changing frame separate an existential starting point from reasons for necessary presence. The last two constructions needed to complete the table vary the size of the attribute domain and allow an empty profile respectively.

The domains vary between witnesses. In the finite row, numerical uniqueness and necessity both hold. The failure lies in the infinity required by the definition of a divine substance. The table tests the original premises before any laws of production are imposed. Adding those laws changes which combinations are possible.

## Least sufficient subsets

[MinimalGround.basis](../Ethica/Proofs/MinimalGround.lean) quantifies over every subset of the eight fields. A subset entails the conclusion across the given class of frames exactly when it contains the indicated row. This tests the cost of borrowing later assumptions. It does not license their use in the original demonstration.

| Fixed background beyond A1, forward A4 and a state | Fields still required |
| --- | --- |
| None | All eight |
| A production account in the sense of `Production` | `existing`, `reasons`, `abundant`, `joint` |
| Production and a history | `existing`, `reasons` |

[The independent derivation](../Ethica/Proofs/CommitmentBasis.lean) reconstructs sufficiency from I.7 and I.14. All fourteen omission witnesses satisfy biconditional A4. On that reading the equivalences still hold without separately postulating a state. The last row already supplies a divine individual. An empty record of acts suffices for `unitHistory`. If each world must actually contain a source, `occupied` recovers the entire conclusion from that stronger demand, production and forward A4.

For the separate [proof-body audit](parts-i-ii.md#proof-bodies-and-assumption-counts), a proof of a negation may introduce the proposition to be refuted. A partial application may leave an argument to its caller. Counting outer proof abstractions in the body therefore answers a different question from counting explicit hypotheses in the statement. Neither test opens the premises of every subsidiary structure.

## Separating the three questions in I.14

Fix A1, at least one state, an infinite supply of attributes, and an attribute for every substance. [AttributeCuts.split](../Ethica/Proofs/AttributeCuts.lean) proves an equivalence. The sole necessary divine substance of I.14 exists exactly when these three conditions hold together.

1. **Identity.** Two substances sharing an attribute coincide (I.5). The I.4 route still needs discernibility, unity and fixed modifications. A retrospective alternative in `discern` uses only expressions of substances. Every substance expresses at least one realized attribute, and each bearer of such an attribute causes the substance that expresses it. D3 and forward A4 then force that bearer to be the substance itself. This discharges discernibility on substances and fixed modifications. Unity remains, and using efficacy here anticipates later causal doctrine.
2. **Coverage.** For every division of the attributes into two inhabited classes, some substance bears attributes on both sides. Apply this to the attributes a given substance bears and those it lacks. Unity forces the crossing bearer to have the same profile, a contradiction. Before unity this test is weaker than joint possession of every pair, as the existing hub example shows.
3. **Occurrence.** In each state some thing occurs together with its bearer. A1 gives a substance there. Uniqueness identifies the witnesses across states. This step replaces the I.7 argument with a new modal premise. Given one existing thing, A1, A4 and a sole divine substance, `reasonsIff` shows exactly why that substitution provides no independent explanation of necessity.

The [twins](../Ethica/Proofs/Coverage.lean) meet coverage and occurrence while remaining distinct. The [islands and changing bearer](../Ethica/Proofs/Independence.lean) respectively lose coverage and occurrence alone. The equivalence isolates the three obligations even when no direction of A4 is available. The indexed demonstration retains its original premises.

## Scope of the guard

[Lean checks](../tools/SignatureAudit.lean) every primary theorem after elaboration. It rejects direct Ground arguments for different frames, including implicit arguments and reducible aliases. A negative test checks rejection of an implicit second frame behind an abbreviation.

The [record review](../PROOFS.md#ground-inside-records) also inspects the immediate fields of each record parameter. It groups the frame expressions by definitional equality and reports one source per group. Its test combines a direct argument, a record over the same frame and an implicit record over a second frame. The explorer test checks the inventory across all 85 targets. Changes to the inventory require review.

## From production to perception

[One source, a changing answer](joint-model.md) follows the II.35 subject through the I.25 obstruction, the I.28 series and I.33, then compares the two readings of the idea.

## Who supplies the witness for I.7?

Fix a substance and at least one state. Under A4 and the two clauses of substance reasons, [the occurrence test](../Ethica/Proofs/ExistenceAudit.lean) equates occurring somewhere, having an inner reason and being present everywhere. A vacant frame has a divine bearer and satisfies the reason laws. It lacks the occurrence needed to conclude necessary presence. Switching off that occurrence therefore interrupts I.7, I.8 and the argument about an existing whole in I.12.

In I.11, A1 and an existing thing with its bearer supply the occurrence of the particular substance used in the proof. The weaker crossing condition then suffices to extend that bearer's profile. For I.16, I.19 and II.48, the realized bearer is available through the foundations of `Ground`. In II.10 a candidate substance would be present whenever the human is, by the very constitution under examination. This last use of I.7 requires no prior claim of monism.

In the explorer a supplied premise drops out of the controls at its point of use. It can still be required through another branch. The classification of the general premise is independent of this accounting. A vacant frame remains a counterexample to unconditional I.7.
