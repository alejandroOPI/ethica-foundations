import Ethica.Proofs.MutualA4
import Ethica.Proofs.ConstitutiveActs

namespace Ethica.Proofs.II.SharedCommitments
open I ModeIdentity ConstitutiveActs
variable {X A W : Type} {f : Frame X A W}

/-- One decoder works at every order. This includes the named case
via named. No assumption on the attribute relation is used. -/
theorem decoding (r : Reading f) (n : Nat) (x : X) :
    Nat.repeat r.object n (Nat.repeat r.idea n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have commute (z : X) : Nat.repeat r.object n (r.object z) = r.object (Nat.repeat r.object n z) := by
      clear ih
      induction n generalizing z with
      | zero => rfl
      | succ n recIH => simp only [Nat.repeat, recIH]
    rw [Nat.repeat, Nat.repeat, ← commute, r.faithful, ih]

/-- The strict priority test is vacuous for the identity map.
To use II.A3 nontrivially one must distinguish nonidea acts. -/
theorem priority (r : Reading f) (m : W → X → Prop) (part : X → Prop)
    (same : ∀ x, r.idea x = x) :
    ∀ z, part z → r.idea (r.object z) ≠ z →
      ∃ x, part (r.idea x) ∧ Prior m (r.idea x) z := by
  intro z _ no
  apply False.elim ∘ no
  exact (same _).trans (by simpa only [same] using r.faithful z)

/-- Compare finite analyses for two populations using a single draft. -/
theorem combined (left right : X → Prop) (law : MutualA4 f) :
    FiniteAnalysis f (fun x => left x ∨ right x) :=
  narrowAnalysis (fullAnalysis.mpr law.paths) (fun _ _ => trivial)

theorem noIdentity (i : Ideas f) (ext : ∃ x, i.aspect x = i.extension) :
    ¬ ∀ x, i.idea x = x := by
  obtain ⟨x,h⟩ := ext
  exact fun same => ModeIdentity.distinctNames i h (same x)

end Ethica.Proofs.II.SharedCommitments
