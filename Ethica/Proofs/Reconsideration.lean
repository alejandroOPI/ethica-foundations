import Ethica.Proofs.Clarity
import Ethica.Proofs.Freedom

namespace Ethica.Proofs.V

open PartII

variable {X S O V : Type} (u : IV.Episode X S V)

/-- A supplement must distinguish whatever the present report
still confuses about the former power. -/
def repairs (supplement : S → O) :=
  ∀ s t, u.prior.signal s = u.prior.signal t → u.prior.reality s ≠ u.prior.reality t →
    supplement s ≠ supplement t

/-- The occurrence and the represented effect are recoverable even
when IV.64 applies. Exactly the lost distinctions remain to be made. -/
theorem repairIff (supplement : S → O) :
    Determines (fun s => (II.Reflection u.exp s, supplement s)) u.full ↔
      repairs u supplement := by
  constructor
  · intro knows s t same diff eq
    rw [u.report] at same
    exact diff (congrArg (fun x => x.2.2) (knows s t (Prod.ext same eq)))
  · intro fix s t same
    have reflected : II.Reflection u.exp s = II.Reflection u.exp t := congrArg Prod.fst same
    have report := (II.reflectionIff u.exp s t).mp reflected
    have old : u.prior.signal s = u.prior.signal t := by rw [u.report]; exact reflected
    have former : u.prior.reality s = u.prior.reality t :=
      Classical.byContradiction fun ne => fix s t old ne (congrArg Prod.snd same)
    exact Prod.ext (III.reflectedEvent u.exp _ s t reflected)
      (Prod.ext (u.represented _ _ report) former)

/-- A later judgment about the same power. The conclusion concerns
its present status. It does not undo the loss in the original event. -/
theorem afterLoss (evil : u.verdict false) (loss : u.loses) (supplement : S → O)
    (later : II.Judgment S ((u.scene.a.Entity → Prop) × O) V)
    (evidence : later.signal = fun s => (II.Reflection u.exp s, supplement s))
    (content : later.reality = u.prior.reality) :
    III.Passive u.prior ∧
    (III.Active later ↔ repairs u supplement) ∧
    (III.Active later → ¬ III.Passive later ∧ ¬ Determines u.prior.signal supplement) := by
  have passive := (IV.p64 u evil loss).2.2
  have iff : III.Active later ↔ repairs u supplement := by
    constructor
    · intro active s t same diff eq
      rw [u.report] at same
      apply diff
      rw [← content]
      exact (III.reportIff _).1.mp active s t (by rw [evidence]; exact Prod.ext same eq)
    · intro repair
      have full := (repairIff u supplement).mpr repair
      apply (clearReport later u.full Eq ?_ (fun a _ h => (h a).mp rfl) ?_).1
      · rwa [evidence]
      · intro k s t same
        exact congrArg (Eq k) (by rw [content]; exact congrArg (fun x => x.2.2) same)
  refine ⟨passive,iff,fun active => ⟨fun pass => (III.reportIff _).2.mp pass ((III.reportIff _).1.mp active),?_⟩⟩
  obtain ⟨s,t,same,diff⟩ := passive
  exact fun known => iff.mp active s t same diff (known s t same)

variable {R K : Type} (content : S → V) (test : K → V → Prop)

/-- The corollary of V.3 compares what can be settled about this
affect. Extra information on other topics need not help. -/
def settled (view : S → O) (k : K) :=
  Determines view (fun s => test k (content s))

def suffers (view : S → O) (k : K) :=
  III.Passive (appraisalOf view (fun s => test k (content s)))

theorem unsettled (view : S → O) (k : K) :
    suffers content test view k ↔ ¬ settled content test view k :=
  (III.reportIff (appraisalOf view (fun s => test k (content s)))).2

theorem moreKnown (before : S → O) (after : S → R) :
    IV.extendsPower (settled content test before) (settled content test after) ↔
      IV.extendsPower (suffers content test after) (suffers content test before) := by
  simp only [IV.extendsPower, unsettled, Classical.not_not]
  constructor
  · rintro ⟨keep,k,yes,no⟩
    exact ⟨fun q lack old => lack (keep q old),k,no,yes⟩
  · rintro ⟨fewer,k,no,yes⟩
    exact ⟨fun q old => Classical.byContradiction fun lack => fewer q lack old,k,yes,no⟩

/-- A newly settled question separates a pair that the earlier
report confused. The converse can fail even for a finer report. -/
theorem distinction (before : S → O) (after : S → R)
    (more : IV.extendsPower (settled content test before) (settled content test after)) :
    ∃ s t, before s = before t ∧ content s ≠ content t ∧ after s ≠ after t := by
  obtain ⟨_,k,now,old⟩ := more
  obtain ⟨s,t,same,diff⟩ := (unsettled content test before k).mpr old
  exact ⟨s,t,same,fun eq => diff (congrArg (test k) eq),fun eq => diff (now s t eq)⟩

end Ethica.Proofs.V
