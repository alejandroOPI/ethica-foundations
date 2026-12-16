import Ethica.Proofs.GroundAudit

/- The two illustrations in the README use the same two frames as the I.14
   independence proofs. Numbers label substances and attributes separately. -/

namespace LatinExamples
open Ethica.Proofs.I Ethica.Proofs.I.Models

-- I.5. Each substance lacks just the attribute with its own number.
theorem overlap : overlapping.has 0 2 ∧ overlapping.has 1 2 ∧
    ¬ overlapping.has 0 0 ∧ overlapping.has 1 0 := by
  change (0 : Nat) ≠ 2 ∧ (1 : Nat) ≠ 2 ∧ ¬ ((0 : Nat) ≠ 0) ∧ (1 : Nat) ≠ 0
  decide

theorem sharingFails : ¬ NoSharing overlapping := by
  intro unique
  exact Nat.zero_ne_one (unique 0 1 (sub _ _ _) (sub _ _ _) ⟨2, overlap.1, overlap.2.1⟩)

-- I.14. Every attribute has a bearer, and I.5 holds. No bearer has them all.
theorem separate : NoSharing islands ∧
    (∀ a, ∃ s, Substance islands s ∧ islands.has s a) ∧
    ¬ (∃ g, Divine islands g) := by
  refine ⟨?_, fun a => ⟨a, sub _ _ _, rfl⟩, ?_⟩
  · rintro x y _ _ ⟨a, hx, hy⟩
    exact Eq.trans hx (Eq.symm hy)
  · rintro ⟨g, god⟩
    exact Nat.zero_ne_one (Eq.trans (Eq.symm (god.2.1 0)) (god.2.1 1))

#print axioms sharingFails
#print axioms separate
end LatinExamples
