import Ethica.Proofs.KnowingParts
import Ethica.Proofs.AnswerPartsTests

namespace Ethica.Proofs.II.KnowingPartsTests
open I ConstitutiveActs ConstituentBody AnswerParts KnowingParts PerceptualRangeTests
open AnswerPartsTests (family top children)
open ConstituentBodyTests (partner)

def bg (j : Bool) := (· = partner (family 5 13 j))

/-- Both variants of II.15, including the one in which the body
fails the converse comparison, with the same two living dates.
The occurrence of the first act distinguishes the absent date. -/
theorem both (b : Bool) :
    clock.occurs now 23 ∧ clock.occurs nextState 23 ∧ ¬ clock.occurs none 23 ∧
    ¬ clock.occurs none 35 ∧ ¬ clock.occurs none 38 ∧
    ∀ j, (¬ Relative (AnswerPartsTests.mech b) (ideas.idea (family 5 13 j))
        (supplied ideas (· = 23) (bg j) (fun _ => False))) ∧
      ∀ k, Profiles.Settled (fun w => clock.occurs w 23)
        (fun w => clock.occurs w (ideas.idea (family 15 18 k))) now := by
  refine ⟨?_,?_,?_,?_,?_,incomplete ground book minimal (AnswerPartsTests.reads b)
    (AnswerPartsTests.exercises b) life typed eligible rfl (AnswerPartsTests.sensation b)
    (AnswerPartsTests.kinds b) free (top b) (children := fun _ => family 15 18)
    (subBg := bg) (children b)⟩
  all_goals simp [Clock.occurs,q,present,now,nextState]

/-- At either piece it takes both additional inputs. Any selection
of other rows, including all the other constitutive acts, falls short. -/
theorem exactRows (j : Bool) (extra : Nat → Prop) :
    Relative (AnswerPartsTests.mech false) (ideas.idea (family 5 13 j))
        (supplied ideas (· = 23) (bg j) extra) ↔ extra 35 ∧ extra 38 := by
  have only := (II.p13 ground book minimal (AnswerPartsTests.reads false)
    (AnswerPartsTests.exercises false) life typed eligible rfl (AnswerPartsTests.sensation false)
    (AnswerPartsTests.kinds false) free).1
  apply (repair (AnswerPartsTests.exercises false) life.thinks only (top false)
    (children := fun _ => family 15 18) (subBg := bg) (children false) j
    (AnswerPartsTests.copies _ (by cases j <;> decide)) extra).trans
  exact ⟨fun all => ⟨all true (by decide),all false (by decide)⟩,
    fun yes k _ => by cases k; exact yes.2; exact yes.1⟩

end Ethica.Proofs.II.KnowingPartsTests
