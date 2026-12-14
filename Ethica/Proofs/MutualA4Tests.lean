import Ethica.Proofs.MutualA4
import Ethica.Proofs.PerceptualRangeTests
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.II.A4Tests
open I PartII PerceptualRangeTests AnswerOrder

/-- A path with two steps from 1 to 3, but no direct edge. -/
theorem strict :
    Ground Witness.frame ∧ FiniteAnalysis Witness.frame (fun _ => True) ∧
    Witness.frame.needs 3 1 ∧ ¬ MutualA4 Witness.frame := by
  refine ⟨Witness.ground,fullAnalysis.mpr III.EndeavourTests.back,.inr (by decide),fun law => ?_⟩
  have bad := (law 1 3).mpr (.inr (by decide))
  simp [Witness.frame] at bad

/-- The existing II.13 clock satisfies the biconditional. The
represented body cannot cause substance, but its idea causes the
idea of substance. This tests the all-object quantifier of II.7. -/
theorem extra :
    Ground frame ∧ MutualA4 frame ∧
    (∀ x, ¬ Substance frame (ideas.idea x)) ∧
    ModeIdentity.Parallel (ModeIdentity.named ideas) ∧
    ¬ Path frame.cause 3 0 ∧ frame.cause (ideas.idea 3) (ideas.idea 0) ∧
    ¬ ∃ m : Mechanism frame Unit Unit Prop, Effective m ∧ SameTests ideas.idea m := by
  have law : MutualA4 frame := fun _ _ => Iff.rfl
  have modal (x) : ¬ Substance frame (ideas.idea x) := by
    intro sub
    have eq : x+20 = 0 := Witness.only sub
    omega
  have no : ¬ Path frame.cause 3 0 := by
    intro path
    exact (stays ground.cognition path
      (fun sub => (by decide : (3 : Nat) ≠ 0) (Witness.only sub))) Witness.sub
  have edge : frame.cause (ideas.idea 3) (ideas.idea 0) := .inr (by decide)
  refine ⟨ground,law,modal,(law.contents _).2.1,no,edge,?_⟩
  rintro ⟨m,effective,tests⟩
  exact no (.edge (((p7 ground ideas modal m effective tests).1 3 0).mpr edge))

end Ethica.Proofs.II.A4Tests
