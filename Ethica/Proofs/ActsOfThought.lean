import Ethica.Proofs.HumanEssence
import Ethica.PartII.Embodiment

namespace Ethica.Proofs.II

open I

variable {X A W H Act : Type} {f : Frame X A W} {i : Ideas f}

/-- Constitutive acts of one individual. No first act is supplied. -/
structure Activity (i : Ideas f) where
  act : X → Prop
  before : X → X → Prop
  asymmetric : ∀ y z, before y z → ¬ before z y
  thinking : ∃ y, act y
  now : W
  actual : ∀ y, act y → f.holds now y
  fidelity : ∀ x, f.holds now (i.idea x) → f.holds now x

def First (a : Activity i) (y : X) :=
  a.act y ∧ ∀ z, a.act z → y = z ∨ a.before y z

def A3 (a : Activity i) :=
  ∀ y, a.act y → i.idea (i.object y) ≠ y →
    ∃ x, a.act (i.idea x) ∧ a.before (i.idea x) y

def Focus (a : Activity i) (x : X) := ∀ z, a.act (i.idea z) → z = x

theorem firstIdea (a : Activity i) (a3 : A3 a) {x : X} (focus : Focus a x) :
    ∀ y, First a y ↔ y = i.idea x := by
  have prior (z) (act : a.act z) :
      a.act (i.idea x) ∧ (i.idea x = z ∨ a.before (i.idea x) z) := by
    by_cases canon : i.idea (i.object z) = z
    · have base : a.act (i.idea (i.object z)) := canon.symm ▸ act
      rw [focus _ base] at canon
      exact ⟨canon.symm ▸ act, Or.inl canon⟩
    · obtain ⟨u, member, earlier⟩ := a3 z act canon
      have same := focus _ member
      subst u
      exact ⟨member, Or.inr earlier⟩
  obtain ⟨z, act⟩ := a.thinking
  have base := (prior z act).1
  intro y
  constructor
  · intro first
    rcases first.2 _ base with same | before
    · exact same
    · exact ((prior y first.1).2.resolve_right (a.asymmetric _ _ before)).symm
  · rintro rfl
    exact ⟨base, fun u live => (prior u live).2⟩

end Ethica.Proofs.II
