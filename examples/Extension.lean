import Ethica

open Ethica.Proofs.I

namespace Extension

/-- Under the shared assumptions of the I.14 reconstruction, some single
    substance is present in every state, and there is at least one state. -/
theorem commonWitness {X A W : Type} (f : Frame X A W) (h : Ground f) :
    Nonempty W ∧ ∃ g, Substance f g ∧ ∀ w, f.holds w g := by
  obtain ⟨states, _, _, g, sole, necessary⟩ := (groundCost f).mp h
  exact ⟨states, g, sole.1.1, necessary⟩

end Extension
