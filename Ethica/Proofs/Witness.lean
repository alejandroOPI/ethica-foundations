import Ethica.Proofs.Power

namespace Ethica.Proofs.I.Witness

def frame : Frame Nat Nat Bool where
  inside x s := x = s ∨ s = 0
  needs x y := y = 0 ∨ x ≠ 0
  cause y x := y = 0 ∨ (x ≠ 0 ∧ (y = x+1 ∨ x = y+1 ∨ (x % 3 = 0 ∧ y = x+3)))
  common _ _ := True
  holds w x := x = 0 ∨ w = true
  has x a := x = 0 ∨ x = a+1
  limitedBy _ _ := False

theorem sub : Substance frame 0 :=
  ⟨Or.inl rfl, fun _ h => h.resolve_right (fun ne => ne rfl)⟩

theorem only {x} (s : Substance frame x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

/-- The labels alone distinguish all objects of these example frames.
The histories, causes and states can differ. -/
theorem labelTests {W : Type} {f : Frame Nat Nat W} (labels : f.has = frame.has) :
    Discernible f := by
  apply (discernibilityCost _).mpr
  rintro x y ne ⟨same,_⟩
  rw [labels] at same
  cases x with
  | zero =>
    have h := (same y).mp (.inl rfl)
    exact h.elim (Ne.symm ne) (Nat.ne_of_lt (Nat.lt_succ_self y))
  | succ a =>
    cases y with
    | zero =>
      have h := (same (a+1)).mpr (.inl rfl)
      exact h.elim (Nat.succ_ne_zero _) (Nat.ne_of_lt (Nat.lt_succ_self _))
    | succ b => exact ((same a).mp (.inr rfl)).elim (Nat.succ_ne_zero _) (Ne.symm ne)

theorem separate : Discernible frame := labelTests rfl

theorem ground : Ground frame := by
  constructor
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ sub)
    · exact Or.inr ⟨0, sub, eq, Or.inr rfl, Or.inl rfl⟩
  · intro y x h
    exact h.imp_right And.left
  · exact ⟨true,1,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  · exact ⟨(sourceAccount frame 0 (fun w _ => w = true)
      (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  · exact separate.substances
  · intro x y sx sy _
    rw [only sx, only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx, only sy]
    exact fun _ => Iff.rfl
  · exact ⟨id, fun _ _ same => same⟩
  · exact fun _ _ => ⟨0, sub, Or.inl rfl, Or.inl rfl⟩
  · exact fun _ s => ⟨0, Or.inl (only s)⟩

def production : Production frame where
  express x a := x = 0 ∨ x = a+1
  articulate x _ _ _ := by
    cases x with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ n => exact ⟨n, Or.inr rfl⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

theorem privateEffects : Distinctive production.express :=
  fun a => ⟨a+1, Or.inr rfl,
    fun _ h => Nat.succ.inj (h.resolve_left (Nat.succ_ne_zero _))⟩

theorem divine : Divine frame 0 := by
  obtain ⟨g, r⟩ := root ground
  exact only r.1.1.1 ▸ r.1.1

def order : Order frame Bool Nat where
  initial := false
  source _ := 0
  divine _ := divine
  law _ x := x+1
  acts _ x a := a = x+1
  enabled _ _ := True
  rule _ _ _ := ⟨fun h => ⟨trivial, h⟩, And.right⟩
  event _ a := a

def scope : Scope frame Bool where
  present x _ t := x ≤ 1 ∨ t = true
  direct _ x := x = 1
  via y x := 2 ≤ x ∧ y = x+1

theorem calendar : DatedLaws scope where
  absolute _ _ _ _ direct _ _ _ _ := Or.inl (Nat.le_of_eq direct)
  transmits y x via _ _ h := by
    rcases h with small | yes
    · change y ≤ 1 at small
      have next : y = x+1 := via.2
      exact Or.inl (by omega)
    · exact Or.inr yes

theorem origin : Origin scope := by
  intro x mode
  by_cases eq : x = 1
  · exact Or.inl ⟨0, eq⟩
  · have ne : x ≠ 0 := fun h => mode (h.symm ▸ sub)
    exact Or.inr ⟨x+1, Nat.succ_ne_self x, fun s => Nat.succ_ne_zero _ (only s), by
      exact ⟨⟨by omega,rfl⟩,Or.inr ⟨ne,Or.inl rfl⟩⟩⟩

theorem consistent :
    Ground frame ∧ Realizes production order ∧ Origin scope ∧ RequiresSource scope ∧
    (∀ w x a, order.acts w x a → frame.cause x (order.event x a)) ∧
    Unbounded scope 1 ∧
    ∃ seq : Nat → Nat, (∀ i j, seq i = seq j → i = j) ∧
      ∀ i, ModeWithGap scope (seq i) ∧ scope.via (seq (i+1)) (seq i) ∧
        frame.cause (seq (i+1)) (seq i) := by
  refine ⟨ground, fun _ _ _ => trivial, origin, ?_, ?_, fun _ _ => Or.inl (Nat.le_refl _),
    fun i => i+2, fun i j => Nat.add_right_cancel, ?_⟩
  · intro x y via _ _ h
    exact Or.inr (h.resolve_left (Nat.not_le_of_gt via.1))
  · intro w x a h
    change a = x+1 at h
    subst a
    exact Or.inr ⟨Nat.succ_ne_zero _, Or.inr (Or.inl rfl)⟩
  · intro i
    refine ⟨⟨fun s => Nat.succ_ne_zero _ (only s), ?_⟩, ⟨by change 2 ≤ i+2; omega, rfl⟩,
      Or.inr ⟨Nat.succ_ne_zero _, Or.inl rfl⟩⟩
    intro all
    have small : i+2 ≤ 1 := (all false false).resolve_right (by decide)
    omega

end Ethica.Proofs.I.Witness
