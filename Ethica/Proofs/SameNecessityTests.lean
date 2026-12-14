import Ethica.Proofs.SameNecessity
import Ethica.Proofs.ParticipationTests

namespace Ethica.Proofs.II.SameNecessityTests

open I I.Unobserved III.DeterminationTests ParticipationTests SameNecessity

theorem twoAccounts :
    PartII.Determines (together mind scope 2 claim casesOf rules listed) claim.reality ∧
    ¬ Adequate claim ∧
    AnotherIdea mind scope casesOf rules listed 2 false true ∧
    ¬ SameInputs casesOf rules false true 9 ∧
    ∃ g, Root frame g ∧ ∃ left right, left ≠ right ∧
      DeterminesAction casesOf false g 9 left ∧ DeterminesAction casesOf true g 9 right := by
  have op := operation production edges noneSeen causal rooted
  have diff : claim.reality false ≠ claim.reality true :=
    fun eq => Bool.false_ne_true ((Iff.of_eq eq).mpr rfl)
  obtain ⟨v,_,ne,rest⟩ := (privateGap (laws links) op access false).mp
    (Profiles.unsettled.mpr ⟨true,rfl,diff⟩)
  cases v
  · exact (ne rfl).elim
  · exact ⟨byPrior (laws links) op access,unclear,rest⟩

/-- The target act changes but one of its consequences remains
fixed. No additional information is required to read that consequence. -/
def constant : Judgment Bool Unit Prop where
  signal := claim.signal
  reality _ := True
  interpret _ := True
  supported w := ⟨w,rfl,rfl⟩

theorem fixedContent :
    ¬ SameInputs casesOf rules false true 9 ∧ Adequate constant ∧
    ¬ Profiles.Settled claim.signal claim.reality false := by
  have op := operation production edges noneSeen causal rooted
  have expressed : ExpressedAt casesOf ((ideas links).idea 2) constant.reality :=
    ⟨fun _ => True,fun _ _ _ => rfl⟩
  exact ⟨twoAccounts.2.2.2.1,
    fun w => (contentIff (laws links) op expressed w).mpr (fun _ _ _ => rfl),
    (privateGap (laws links) op access false).mpr
      ⟨true,rfl,fun eq => Bool.false_ne_true ((Iff.of_eq eq).mpr rfl),twoAccounts.2.2⟩⟩

/-- The particular idea at 9 is true in the sense of II.32, and
has the same explanation under thought in both histories. The
private report misses a difference recorded by an earlier idea. -/
theorem explanation :
    Referral.Agreement (ideas links) 9 2 ∧
    (∀ role, (explanations links).via role 9 ↔ role = .inl 0) ∧
    PartII.Determines (together mind scope 2 claim casesOf rules listed) claim.reality ∧
    AnotherIdea mind scope casesOf rules listed 2 false true ∧
    ¬ SameInputs casesOf rules false true 9 := by
  have op := operation production edges noneSeen causal rooted
  have analysis : FiniteAnalysis frame (fun _ => True) :=
    analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)
  obtain ⟨⟨_,_,all⟩,joint,loss⟩ :=
    byTotalOperation (laws links) op (passage links) (explanations links)
      (fun z => ⟨singular links z,(ideas links).thinking z⟩) analysis access
  have gap := (privateGap (laws links) op access false).mpr
    ⟨true,rfl,fun eq => Bool.false_ne_true ((Iff.of_eq eq).mpr rfl),twoAccounts.2.2⟩
  obtain ⟨v,_,diff,other⟩ := loss _ gap
  cases v
  · exact (diff rfl).elim
  · exact ⟨(all 2).2.1,(all 2).2.2.2.1,joint,other⟩

end Ethica.Proofs.II.SameNecessityTests
