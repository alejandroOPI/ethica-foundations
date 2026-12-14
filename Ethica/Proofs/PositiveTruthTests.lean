import Ethica.Proofs.MutualA4
import Ethica.Proofs.PositiveTruth
import Ethica.Proofs.ParallelTests
import Ethica.Proofs.ReferralTests

namespace Ethica.Proofs.II.PositiveTruthTests
open I PartII Referral Tests PrivationTests

/-- The addition of a conceptual requirement to 1 leaves the
retention step intact. Even a different name for 1 cannot repair
the excessive conceptual past. -/
theorem extra :
    let i := ParallelTests.ideas true
    Ground (ParallelTests.lanes true) ∧
    Positive i 8 1 ∧ Exhibits i (i.idea 1) 8 ∧
    (∀ y, i.object y = 1 → ¬ Agreement i y 1) ∧
    ForcesError i (fun a b => a = i.idea b) (Agreement i) 8 1 := by
  intro i
  obtain ⟨h,_,_,_,path,no,_⟩ := ParallelTests.endless
  have pos : Positive i 8 1 :=
    ⟨rfl,fun s => (by decide : (8 : Nat) ≠ 0) (sole _ s),.inl rfl⟩
  have bad (y) (eq : i.object y = 1) : ¬ Agreement i y 1 := by
    intro ok
    have same : Agreement i (i.idea 1) 1 :=
      (sameContent ((i.faithful 1).trans eq.symm)).trans ok
    exact no ((agreementIff.mp same 2).mp path)
  exact ⟨h,pos,retainedAt h.cognition pos,bad,(forceIff h pos).mpr (bad _ (i.faithful 1))⟩

/-- Withhold a verdict at 2 but retain it at 1, an effect of 2.
Agreement is necessary and does not suffice for this verdict. -/
def verdict (y x : Nat) := Agreement sight y x ∧ x ≠ 2

/-- Even with biconditional A4 and I.A6, the failure of every
account of 2 need not make any feature intrinsically erroneous. -/
theorem scope :
    Ground (world higher) ∧ MutualA4 (world higher) ∧ DistinctPasts (world higher) ∧
    A6 sight verdict ∧ (∀ x, ∃ z, Positive sight z x) ∧
    (∀ z, sight.aspect z = sight.thought → ¬ Substance (world higher) z →
      ∃ x, Positive sight z x ∧ Exhibits sight (sight.idea x) z ∧
        verdict (sight.idea x) x ∧ ¬ ForcesError sight ReferralTests.names verdict z x) ∧
    Positive sight 9 2 ∧ ForcesError sight ReferralTests.names verdict 9 2 ∧
    ¬ verdict (sight.idea 2) 2 := by
  have h := soundWorld higher
  have law : MutualA4 (world higher) := fun _ _ => Iff.rfl
  have pos : Positive sight 9 2 :=
    ⟨rfl,fun s => (by decide : (9 : Nat) ≠ 0) (sole _ s),.inl rfl⟩
  have no : ¬ verdict (sight.idea 2) 2 := fun yes => yes.2 rfl
  have covered (x : Nat) : ∃ z, Positive sight z x := by
    refine ⟨_,sight.thinking x,?_,.inl (sight.faithful x)⟩
    intro sub
    have eq : 3*x+3 = 0 := sole _ sub
    omega
  refine ⟨h,law,noTwins,fun _ _ hit => hit.1,covered,?_,pos,(forceIff h pos).mpr no,no⟩
  intro z thought mode
  obtain ⟨x,feature,ne⟩ : ∃ x, Positive sight z x ∧ x ≠ 2 := by
    by_cases eq : sight.object z = 2
    · exact ⟨1,⟨thought,mode,.inr (past.mpr (.inr ⟨by decide,by omega⟩))⟩,by decide⟩
    exact ⟨_,⟨thought,mode,.inl rfl⟩,eq⟩
  have yes : verdict (sight.idea x) x :=
    ⟨agreementIff.mpr fun u => ((contentIff h.cognition sight).mpr law.paths u x).symm,ne⟩
  exact ⟨x,feature,retainedAt h.cognition feature,yes,fun bad => (forceIff h feature).mp bad yes⟩

end Ethica.Proofs.II.PositiveTruthTests
