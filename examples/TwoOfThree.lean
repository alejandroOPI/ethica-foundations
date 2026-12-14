import Ethica.Proofs.GroundAudit

/- What does it take to believe in Spinoza’s God?
   Run lake env lean examples/TwoOfThree.lean from the project root.
   D distinguishes substances by attributes and modifications together.
   U takes overlap to full attribute agreement.
   F takes full attribute agreement to agreement in modifications. -/

namespace TwoOfThree
open Ethica.Proofs.I
open Ethica.Proofs.I.GroundAudit

variable {X A W : Type} (f : Frame X A W)
abbrev D := DiscernibleOn f (Substance f)
abbrev U := AttributeUnity f
abbrev F := FixedModes f

theorem allThree (endowed : Endowed f) :
    NoSharing f ↔ D f ∧ U f ∧ F f :=
  substanceSharingCost f endowed

-- Start with Leibniz’s objection. Agreement on one attribute can stop there.
-- Each Row keeps all seven other conditions from the I.14 audit.
theorem overlap :
    let t := Models.overlapping
    Endowed t ∧ D t ∧ F t ∧ ¬ U t ∧ ¬ NoSharing t := by
  have h := shared.2.2.2
  have e : Endowed Models.overlapping := (h .endowed).mpr (by decide)
  have no : ¬ U Models.overlapping := fun u => (h .unity).mp u rfl
  exact ⟨e, (h .distinction).mpr (by decide), (h .fixed).mpr (by decide),
    no, fun p => no ((allThree _ e).mp p).2.1⟩

-- Same attributes, different modifications.
theorem differentModes :
    let t := Twins.frame
    Endowed t ∧ D t ∧ U t ∧ ¬ F t ∧ ¬ NoSharing t := by
  have h := twins.2.2.2
  have e : Endowed Twins.frame := (h .endowed).mpr (by decide)
  have no : ¬ F Twins.frame := fun m => (h .fixed).mp m rfl
  exact ⟨e, (h .distinction).mpr (by decide), (h .unity).mpr (by decide),
    no, fun p => no ((allThree _ e).mp p).2.2⟩

-- Same attributes and modifications, two numerically distinct bearers.
theorem indistinguishable :
    let t := Models.indiscernibles
    Endowed t ∧ U t ∧ F t ∧ ¬ D t ∧ ¬ NoSharing t := by
  have h := same.2.2.2
  have e : Endowed Models.indiscernibles := (h .endowed).mpr (by decide)
  have no : ¬ D Models.indiscernibles := fun d => (h .distinction).mp d rfl
  exact ⟨e, (h .unity).mpr (by decide), (h .fixed).mpr (by decide),
    no, fun p => no ((allThree _ e).mp p).1⟩

#print axioms allThree
#print axioms overlap
#print axioms differentModes
#print axioms indistinguishable
end TwoOfThree
