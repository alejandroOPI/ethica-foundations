import Ethica.Proofs.TraceBoundary
import Ethica.Proofs.LastingImageTests

namespace Ethica.Proofs.II.TraceBoundaryTests
open I PartII AnswerOrder PerceptualRangeTests LastingImageTests TraceBoundary
theorem example11 :
    M now 31 ∧ ¬ clock.occurs now 10 ∧ IncludesNature frame 11 10 ∧
    FiniteAnalysis frame (· = 11) ∧ ¬ Effective mech ∧
    frame.cause 10 11 ∧ (∀ j k, ¬ mech.uses (10,j) (11,k)) := by
  have analysis : FiniteAnalysis frame (· = 11) :=
    CausalReading.onTargets (fun _ _ need => .edge need) _
  have link : frame.cause 10 11 := .inr (by decide)
  have content := natureOfCause ground.cognition link
  have here : clock.occurs now 11 := by simp [ConstitutiveActs.Clock.occurs,q,present,now]
  have away := replacement.2.1
  exact ⟨replacement.2.2.2.2.1,away,content,analysis,
    incompatible (e := 11) exercises away replacement.2.2.2.2.1 analysis content,link,unused exercises away here⟩

/-- The permissive causal relation also connects 9 to 11. The
indirect route carries content. Conceptual inclusion alone would
give every individual the same claim to recognition here. -/
theorem indiscriminate :
    M now 31 ∧ Path (IdeaOrder frame ideas) 30 31 ∧
    (∀ c, Content frame 10 c → Content frame 11 c) ∧
    (∀ x, IncludesNature frame 11 x) ∧
    frame.cause 9 11 ∧ (∀ j k, ¬ mech.uses (9,j) (11,k)) := by
  have here : clock.occurs now 11 := by simp [ConstitutiveActs.Clock.occurs,q,present,now]
  have newHit := (LastingImage.recurrence ground.cognition exercises tracking original
    example11.2.1 here ⟨rfl,.inr rfl⟩ rfl (σ := exchange) rfl involution rfl repeated).2.2.1
  have edge : frame.cause 9 11 := .inr (by decide)
  have past := transmitted ground.cognition tracking original
    (JointContact.received.mpr ⟨_,newHit⟩) (.edge edge)
  have gone := (JointContact.cannotReplay exercises original example11.2.1).1
  exact ⟨past.1,past.2.1,past.2.2,fun _ => natureOfNeed (.inr (by decide)),edge,
    unused exercises gone here⟩

end Ethica.Proofs.II.TraceBoundaryTests
