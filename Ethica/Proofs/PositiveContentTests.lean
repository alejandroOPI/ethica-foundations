import Ethica.Proofs.ParallelTests
import Ethica.Proofs.PositiveContent
import Ethica.Proofs.EncounterJudgmentTests
import Ethica.Proofs.ReferralTests

namespace Ethica.Proofs.II.PositiveContentTests

open I Referral FullAccount EncounterJudgment

section
open PartKnowledgeTests ResponseProfileTests EncounterJudgmentTests

def answer (v : W) := external.profile v true = 20

/-- II.28 supplies the mistaken extension of the sensation at 3.
The very idea seen by the mind remains true of that event when
the prediction of 20 is abandoned. -/
theorem sameImage :
    (d.during 0).sees 33 ∧ Agreement ideas 33 3 ∧
    ¬ ForcesError ideas (fun y u => y = ideas.idea u) (Agreement ideas) 33 3 ∧
    book.mistaken (alone false) prompt false answer (true,true) ∧
    ¬ feature book (alone false) (true,true) answer ∧
    book.missing (alone false) answer (true,true) ∧
    ¬ book.assents (together false true) prompt false answer (true,true) := by
  have fit := coded book (alone false) (true,true) (analysis _) (fun _ => rfl)
  obtain ⟨⟨_,_,_,_,agree,_,_,cannot⟩,_,gap⟩ :=
    byPromptedJudgment book (alone false) (true,true) ground fit prompt false answer
      ⟨(· = false),fun _ eq => eq,rfl⟩ rfl
      (fun sub => (by decide : 33 ≠ 0) (onlyRoot sub))
  obtain ⟨_,_,_,mistake,_,correction⟩ := unchanged
  exact ⟨correctedTest.1,agree,cannot,mistake,(gap mistake).1,(gap mistake).2,correction⟩

end

section
open PrivationTests Tests

/-- Use only the second route through Fit. A positive entry can be
read by its causal past even if no coding equation is supplied. -/
theorem byCauses : Fit sun unaided false := by
  refine ⟨ReferralTests.analysis,?_⟩
  intro stock _ k _
  have agrees : Agreement sight (sun.idea false k) (sun.about false k) :=
    agreementIff.mpr ((faithfulBook _).matchPast false k)
  obtain ⟨all,least⟩ := (minimalIff (soundWorld higher) ReferralTests.analysis trivial).mpr agrees
  exact .inr ⟨all,least,fun _ => False,fun _ bad => bad.elim,fun _ bad => bad.elim,
    (emptyPanel _).mpr fun x eq => noTwins _ _ (fun z => (congrFun eq z).to_iff)⟩

theorem sunImage :
    sound sun unaided false ∧ ¬ feature sun unaided false close ∧
    ¬ decisive sun unaided false close := by
  have ok := consulted sun unaided false (soundWorld _) byCauses
  exact ⟨ok,fun hit => error.1.2 ((featureIff sun unaided false ok close).mp hit),
    ((mistakeAt sun unaided false ok image false close).mp error).2.2⟩

end
section
open ParallelTests

/-- Inclusion in God and every forward path can hold even with a
specific extra requirement that breaks agreement at idea 1. -/
theorem deferred :
    Ground (lanes true) ∧
    (∀ x, Referral.Covers (ideas true) ((ideas true).idea x) x) ∧
    ¬ Agreement (ideas true) ((ideas true).idea 1) 1 ∧
    ¬ (∀ y, (ideas true).aspect y = (ideas true).thought →
        Agreement (ideas true) y ((ideas true).object y)) ∧
    Agreement (ideas true) 11 2 := by
  obtain ⟨h,_,_,_,extra,absent,_,gap⟩ := endless
  exact ⟨h,fun _ _ => p7Forward h.cognition _,
    fun same => absent ((agreementIff.mp same _).mp extra),
    fun all => gap ((FullAccount.cost h _).mp all),
    agreementIff.mpr restrictedTruth.2.1.2⟩

end
end Ethica.Proofs.II.PositiveContentTests
