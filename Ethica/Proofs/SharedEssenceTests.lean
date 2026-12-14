import Ethica.Proofs.SharedEssence
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.SharedEssenceTests

open I PartII HumanEssence CommonFeatures SharedEssence

section Model

open Witness
open SecondOrderTests (ideas)

/-- Read the reference to Lemma II as ranging over bodies. In
the II.20 example these are the two nonzero residues modulo 3. -/
def bodies (x : Nat) := ideas.aspect x = ideas.extension

def part (x y : Nat) := bodies x ∧ (y = x+3 ∨ y = x+6)

theorem positive {x} (body : bodies x) : x ≠ 0 :=
  fun eq => by subst x; exact (by decide : (0 : Nat) ≠ 1) body

theorem proper (x y : Nat) (hit : part x y) :
    bodies y ∧ x < y ∧ Path frame.cause y x := by
  obtain ⟨ext,step⟩ := hit
  refine ⟨?_,by omega,III.EndeavourTests.back _ _ (Or.inr (positive ext))⟩
  change (if x % 3 = 0 then 0 else 1) = 1 at ext
  change (if y % 3 = 0 then 0 else 1) = 1
  split at ext <;> split <;> omega

theorem requiresEach {x y : Nat} (left : bodies x) (_right : bodies y) :
    Involves frame x y ∧ ∀ w, frame.holds w x → frame.holds w y :=
  ⟨.via (Or.inr (positive left)) (.self _),fun _ here =>
    Or.inr (here.resolve_left (positive left))⟩

theorem sharedByAll {a} (body : bodies a) : shared frame bodies a :=
  fun _ ext => requiresEach ext body

theorem reciprocal {x y} (left : bodies x) (right : bodies y) :
    Reciprocal frame x y :=
  ⟨fun w => ⟨(requiresEach left right).2 w,(requiresEach right left).2 w⟩,
    (requiresEach right left).1,(requiresEach left right).1⟩

/-- The common feature is present exactly with each bearer. This
also holds for its parts, even in the state where all are absent. -/
theorem equally (x) (ext : bodies x) (w : Bool) :
    (frame.holds w x ↔ frame.holds w 1) ∧
    ∀ y, part x y → (frame.holds w y ↔ frame.holds w 1) :=
  ⟨(reciprocal ext (show bodies 1 from rfl)).1 w,
    fun y hit => (reciprocal (proper x y hit).1 (show bodies 1 from rfl)).1 w⟩

theorem common : Common frame part (fun _ => bodies) frame.holds where
  across := fun w _ _ _ left _ right => propext ((reciprocal left right).1 w)
  within := fun w x y _ ext hit => propext ((reciprocal (proper x y hit).1 ext).1 w)

/-- The common mode 1 and the bearers 4 and 5 are distinct, live
and capable of absence. The part relation descends without cycles.
Conceptual requirements do cycle. Even full II.7 admits the model. -/
theorem inseparable :
    Ground frame ∧ FiniteAnalysis frame (fun _ => True) ∧
    Common frame part (fun _ => bodies) frame.holds ∧
    (∀ x, bodies x → ∃ u v, u ≠ v ∧ part x u ∧ part x v) ∧
    (∀ x, bodies x → ¬ Substance frame x ∧ frame.holds true x ∧ ¬ frame.holds false x) ∧
    bodies 4 ∧ bodies 5 ∧ (4 : Nat) ≠ 5 ∧
    shared frame bodies 1 ∧ (1 : Nat) ≠ 4 ∧ (1 : Nat) ≠ 5 ∧
    Reciprocal frame 1 4 ∧ Reciprocal frame 1 5 ∧ ¬ separates frame bodies 4 := by
  have first : bodies 1 := rfl
  have second : bodies 4 := rfl
  have third : bodies 5 := rfl
  refine ⟨ground,fullAnalysis.mpr III.EndeavourTests.back,common,
    fun x ext => ⟨x+3,x+6,by omega,⟨ext,Or.inl rfl⟩,⟨ext,Or.inr rfl⟩⟩,
    ?_,second,third,by decide,sharedByAll first,by decide,by decide,
    reciprocal first second,reciprocal first third,?_⟩
  · intro x ext
    exact ⟨fun s => positive ext (only s),Or.inr rfl,
      fun yes => Bool.false_ne_true (yes.resolve_left (positive ext))⟩
  · intro apart
    exact familyIff.mpr apart 1 (sharedByAll first) (reciprocal first second)

/-- This is not an assembly satisfying II.15's strict priority.
Its failure is exactly where the additional hypothesis matters. -/
theorem noAssembly {J : Type} {r : CausalAccount frame} {x : Nat} {pieces : J → Nat}
    (ext : bodies x) (parts : ∀ j, part x (pieces j)) :
    ¬ Nonempty (IdeaParts.Assembly r x pieces) := by
  rintro ⟨build⟩
  obtain ⟨j,_⟩ := build.many
  have share := (requiresEach (proper x _ (parts j)).1 (show bodies 1 from rfl)).1
  exact notEssence build j share (reciprocal (show bodies 1 from rfl) ext)

end Model
end Ethica.Proofs.II.SharedEssenceTests
