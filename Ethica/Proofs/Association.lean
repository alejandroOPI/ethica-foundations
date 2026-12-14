import Ethica.Proofs.Conatus

namespace Ethica.Proofs.III

open PartIII Affect

variable {X F A : Type}

/-- Replay a history up to time n, then present the features of an
image in isolation. No new affect is supplied by the probe. -/
def probe (history : Nat → F ⊕ A → Prop) (n : Nat) (features : F → Prop)
    (t : Nat) (item : F ⊕ A) :=
  if t < n then history t item else Sum.elim features (fun _ => False) item

def stirred (history : Nat → F ⊕ A → Prop) (n : Nat) (features : F → Prop) (a : A) :=
  II.Recalled (probe history n features) (fun _ _ => True) n (.inr a)

theorem storedBefore {stimulus : Nat → X → Prop} {x y : X} {n : Nat}
    (stored : II.Stored stimulus x y n) : ∃ t, t < n ∧ stimulus t x ∧ stimulus t y := by
  induction n with
  | zero => exact False.elim stored
  | succ k ih =>
    rcases stored with prior | pair
    · obtain ⟨t, before, together⟩ := ih prior
      exact ⟨t, Nat.lt_succ_of_lt before, together⟩
    · exact ⟨k, Nat.lt_succ_self _, pair⟩

theorem fresh {stimulus : Nat → X → Prop} {x : X} {n : Nat}
    (trace : II.Trace stimulus (fun _ _ => True) n x) : stimulus n x := by
  cases trace with
  | contact yes => exact yes
  | retained _ clear => exact (clear trivial).elim

/-- This is a test of incidental causation by the whole image. A
redundant feature need not be individually necessary for recall. -/
theorem featureHistory (history : Nat → F ⊕ A → Prop) (n : Nat) (features : F → Prop) (a : A) :
    (stirred history n features a ↔
      ∃ f t, features f ∧ t < n ∧ history t (.inl f) ∧ history t (.inr a)) ∧
    ¬ stirred history n (fun _ => False) a ∧
    ¬ probe history n features n (.inr a) := by
  have criterion (view : F → Prop) : stirred history n view a ↔
      ∃ f t, view f ∧ t < n ∧ history t (.inl f) ∧ history t (.inr a) := by
    constructor
    · rintro ⟨cue, active, learned⟩
      have present := fresh active
      obtain ⟨t, prior, pair⟩ := storedBefore learned
      simp only [probe, prior, ite_true] at pair
      cases cue with
      | inl f => exact ⟨f, t, by simpa [probe] using present, prior, pair⟩
      | inr b => simp [probe] at present
    · rintro ⟨f, t, seen, prior, pair⟩
      have together : probe history n view t (.inl f) ∧ probe history n view t (.inr a) := by
        simpa only [probe, prior, ite_true] using pair
      exact (pairedMemory prior together).1 (.contact (by simpa [probe] using seen))
  refine ⟨criterion _, fun hit => ?_, by simp [probe]⟩
  obtain ⟨_, _, absurd, _⟩ := (criterion _).mp hit
  exact absurd

theorem arbitraryCue (f : F) (a : A) :
    ∃ history : Nat → F ⊕ A → Prop, stirred history 1 (fun g => g = f) a ∧
      ¬ stirred history 1 (fun _ => False) a ∧
      ¬ probe history 1 (fun g => g = f) 1 (.inr a) := by
  let history : Nat → F ⊕ A → Prop := fun t z => t = 0 ∧ (z = .inl f ∨ z = .inr a)
  have test := featureHistory history 1 (fun g => g = f) a
  exact ⟨history, test.1.mpr ⟨f, 0, rfl, by decide, ⟨rfl, Or.inl rfl⟩, rfl, Or.inr rfl⟩,
    test.2⟩

/-- Features belong to an image as perceived. Attribution of an
external cause is independent of which feelings are aroused. -/
structure Encounter (X F : Type) where
  seen : Nat → X → Prop
  feature : X → F → Prop
  felt : Nat → Affect → Prop
  credits : Nat → X → Affect → Prop

namespace Encounter

variable (e : Encounter X F)

def history (t : Nat) : F ⊕ Affect → Prop
  | .inl f => ∃ x, e.seen t x ∧ e.feature x f
  | .inr a => e.felt t a

def evokes (n : Nat) (x : X) (a : Affect) := stirred e.history n (e.feature x) a

def assigns (n : Nat) := ∀ x a, e.evokes n x a → e.credits n x a

def response (n : Nat) (x : X) (a : Affect) :=
  (e.seen n x ∧ e.felt n a) ∨ e.evokes n x a

def love (n : Nat) (x : X) :=
  ∃ a, e.response n x a ∧ e.credits n x a ∧ 0 < a.joy

def hate (n : Nat) (x : X) :=
  ∃ a, e.response n x a ∧ e.credits n x a ∧ 0 < a.pain

def attachment (n : Nat) (x : X) (a : Affect) :=
  (0 < a.joy → e.love n x) ∧ (0 < a.pain → e.hate n x)

theorem evokesIff (n : Nat) (y : X) (a : Affect) :
    e.evokes n y a ↔ ∃ x f t, t < n ∧ e.seen t x ∧ e.felt t a ∧
      e.feature x f ∧ e.feature y f := by
  rw [evokes, (featureHistory e.history n _ _).1]
  constructor
  · rintro ⟨f, t, matchY, before, ⟨x, seen, matchX⟩, felt⟩
    exact ⟨x, f, t, before, seen, felt, matchX, matchY⟩
  · rintro ⟨x, f, t, before, seen, felt, matchX, matchY⟩
    exact ⟨f, t, matchY, before, ⟨x, seen, matchX⟩, felt⟩

end Encounter

theorem featureAttachment (e : Encounter X F) {x y : X} {f : F} {t n : Nat} {a : Affect}
    (earlier : t < n) (original : e.seen t x) (experienced : e.felt t a)
    (similar : e.feature x f ∧ e.feature y f) (attribution : e.evokes n y a → e.credits n y a) :
    e.evokes n y a ∧ e.attachment n y a := by
  have hit := (e.evokesIff n y a).mpr
    ⟨x, f, t, earlier, original, experienced, similar⟩
  exact ⟨hit, fun joy => ⟨a, Or.inr hit, attribution hit, joy⟩,
    fun pain => ⟨a, Or.inr hit, attribution hit, pain⟩⟩

/-- The category itself is an object of imagination. Its feature
can also be present in the images of individual members. -/
theorem recognizedGroup (e : Encounter X F) {stranger category : X} {group : F}
    {t n : Nat} {a : Affect} (earlier : t < n) (encountered : e.seen t stranger)
    (feeling : e.felt t a) (cause : e.credits t stranger a)
    (classified : e.feature stranger group) (represented : e.feature category group)
    (attribution : ∀ y, e.feature y group → e.evokes n y a → e.credits n y a) :
    e.attachment t stranger a ∧
    e.attachment n category a ∧ ∀ y, e.feature y group → e.attachment n y a := by
  have all (y) (member : e.feature y group) :=
    (featureAttachment e earlier encountered feeling ⟨classified, member⟩ (attribution y member)).2
  have immediate : e.response t stranger a := Or.inl ⟨encountered, feeling⟩
  exact ⟨⟨fun joy => ⟨a, immediate, cause, joy⟩, fun pain => ⟨a, immediate, cause, pain⟩⟩,
    all _ represented, all⟩

end Ethica.Proofs.III
