import Ethica.Proofs.Coactivation
import Ethica.Proofs.Body

namespace Ethica.Proofs.II.CoactivationTests

open Coactivation

/-- One encounter with 0 and 1. At the later date only 0 returns.
The old definition registers the pair before we ask how deeply
either of the marks was cut. -/
def once (t x : Nat) := (t = 0 ∧ (x = 0 ∨ x = 1)) ∨ (t = 1 ∧ x = 0)

theorem oneEncounter :
    (∀ t, once t 1 ↔ t = 0) ∧ once 1 0 ∧
    Recalled once (fun _ _ => False) 1 1 ∧
    (∀ n, (imprint once n).imaged 1 0 1 ↔ 2 ≤ n) := by
  refine ⟨by simp [once],Or.inr ⟨rfl,rfl⟩,
    ⟨0,.contact (Or.inr ⟨rfl,rfl⟩),Or.inr
      ⟨Or.inl ⟨rfl,Or.inl rfl⟩,Or.inl ⟨rfl,Or.inr rfl⟩⟩⟩,fun n => ?_⟩
  rw [imprintIff]
  exact ⟨And.left,fun enough =>
    ⟨enough,0,by decide,Or.inl ⟨rfl,Or.inl rfl⟩,Or.inl ⟨rfl,Or.inr rfl⟩⟩⟩

/-- Two companions leave separate marks with the same cue. At 2
the cue alone is presented. -/
def history (t x : Nat) := (t ≤ 2 ∧ x = 0) ∨ (t < 2 ∧ x = t+1)

abbrev full := imprint history 2

theorem shared :
    history 2 0 ∧ (∀ x, history 2 x → x = 0) ∧
    full.responds 2 0 0 ∧ full.responds 2 0 1 ∧
    (∀ x, full.imaged 2 0 x ↔ x ≤ 2) ∧
    ¬ (∃ s, history s 1 ∧ history s 2) ∧
    ¬ (∀ s, full.responds 2 0 s → ∀ x, history 0 x →
      ∀ k, full.code x k → full.retained s k 2) := by
  have both (s : Nat) (h : s < 2) : full.responds 2 0 s := by
    rintro k (rfl : 0 = k)
    exact (full.retainedIff s 0 2).mpr
      ⟨h,⟨0,Or.inl ⟨by omega,rfl⟩,rfl⟩,Nat.le_refl _,fun _ _ _ => id⟩
  refine ⟨Or.inl ⟨by decide,rfl⟩,?_,both 0 (by decide),both 1 (by decide),?_,?_,?_⟩
  · unfold history; omega
  · intro x
    rw [imprintIff]
    constructor
    · rintro ⟨_,s,_,_,hit⟩
      unfold history at hit
      omega
    · intro small
      refine ⟨Nat.le_refl _,x-1,by omega,Or.inl ⟨by omega,rfl⟩,?_⟩
      unfold history
      omega
  · rintro ⟨s,a,b⟩
    unfold history at a b
    omega
  · intro every
    have retained := every 1 (both 1 (by decide)) 1 (Or.inr ⟨by decide,rfl⟩) 1 rfl
    obtain ⟨_,⟨x,hit,(eq : x = 1)⟩,_⟩ := (full.retainedIff _ _ _).mp retained
    change history 1 x at hit
    unfold history at hit
    omega

/-- Both marks are cut at t=0. An injury during the second interval
removes only mark 1 from that impression. -/
def worn : Archive Nat Nat := { full with
  erased t u k := t = 0 ∧ u = 2 ∧ k = 1 }

theorem partialReplay :
    worn.imaged 1 0 1 ∧ worn.responds 2 0 0 ∧ worn.imaged 2 0 0 ∧
    worn.imaged 2 0 2 ∧ ¬ worn.imaged 2 0 1 ∧
    Recalled history (fun _ _ => False) 2 1 := by
  have cut (t k) (_ : worn.pattern t k) : worn.depth k ≤ worn.impacts t k := Nat.le_refl _
  have first := replay worn (t := 0) (now := 1) (cue := 0) (by decide)
    (Or.inl ⟨by decide,rfl⟩) (cut 0) (by
      rintro k _ u _ le ⟨_,eq,_⟩
      omega)
  have second := replay worn (t := 1) (now := 2) (cue := 0) (by decide)
    (Or.inl ⟨by decide,rfl⟩) (cut 1) (fun _ _ _ _ _ h => Nat.one_ne_zero h.1)
  refine ⟨first 1 (Or.inr ⟨by decide,rfl⟩),?_,second 0 (Or.inl ⟨by decide,rfl⟩),
    second 2 (Or.inr ⟨by decide,rfl⟩),?_,⟨0,.contact (Or.inl ⟨by decide,rfl⟩),
      Or.inl (Or.inr ⟨Or.inl ⟨by decide,rfl⟩,Or.inr ⟨by decide,rfl⟩⟩)⟩⟩
  · rintro k (rfl : 0 = k)
    exact (worn.retainedIff _ _ _).mpr ⟨by decide,⟨0,Or.inl ⟨by decide,rfl⟩,rfl⟩,
      Nat.le_refl _,fun _ _ _ h => Nat.zero_ne_one h.2.2⟩
  · intro seen
    obtain ⟨s,_,ret⟩ := seen 1 rfl
    obtain ⟨_,⟨x,hit,(eq : x = 1)⟩,_,keep⟩ := (worn.retainedIff s 1 2).mp ret
    change history s x at hit
    unfold history at hit
    exact keep 2 (by omega) (Nat.le_refl _) ⟨by omega,rfl,rfl⟩

/-- A distinct object 3 requires both marks 1 and 2. The marks are
supplied by different encounters. All three codes are distinct. -/
def blend : Archive Nat Nat := { full with
  code x k := (x ≠ 3 ∧ x = k) ∨ (x = 3 ∧ (k = 1 ∨ k = 2))
  nonempty := by
    intro x
    by_cases h : x = 3
    · exact ⟨1,Or.inr ⟨h,Or.inl rfl⟩⟩
    · exact ⟨x,Or.inl ⟨h,rfl⟩⟩ }

theorem novelImage :
    (∀ t, ¬ history t 3) ∧ blend.imaged 2 0 3 ∧
    ¬ ∃ s, blend.responds 2 0 s ∧ ∀ k, blend.code 3 k → blend.retained s k 2 := by
  have read (s) (lt : s < 2) : blend.imaged 2 0 (s+1) :=
    replay blend lt (Or.inl ⟨by omega,rfl⟩) (fun _ _ => Nat.le_refl _)
      (fun _ _ _ _ _ => id) _ (Or.inr ⟨lt,rfl⟩)
  refine ⟨by unfold history; omega,?_,?_⟩
  · rintro k (⟨bad,_⟩|⟨_,rfl|rfl⟩)
    · exact (bad rfl).elim
    · exact read 0 (by decide) 1 (Or.inl ⟨by decide,rfl⟩)
    · exact read 1 (by decide) 2 (Or.inl ⟨by decide,rfl⟩)
  · rintro ⟨s,_,both⟩
    obtain ⟨_,⟨x,hx,ax⟩,_⟩ := (blend.retainedIff s 1 2).mp (both 1 (Or.inr ⟨rfl,Or.inl rfl⟩))
    obtain ⟨_,⟨y,hy,ay⟩,_⟩ := (blend.retainedIff s 2 2).mp (both 2 (Or.inr ⟨rfl,Or.inr rfl⟩))
    simp only [blend,full,imprint,history] at hx hy ax ay
    omega

end Ethica.Proofs.II.CoactivationTests
