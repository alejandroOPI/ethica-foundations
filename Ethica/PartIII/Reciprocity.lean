import Ethica.PartIII.Affects

namespace Ethica.PartIII

open Affect
variable {Person Object : Type}

def reciprocal [DecidableEq Person] (person : Person) (response : Affect) :=
  attributed person person (imitate true ⟨0, 0⟩ response)

theorem e3p40 [DecidableEq Person] (person : Person) {strength : Nat} (felt : 0 < strength) :
    avoids (reciprocal person (negative strength)) := by
  unfold reciprocal
  rw [e3p30]
  exact felt

theorem e3p41 [DecidableEq Person] (person : Person) {strength : Nat} (felt : 0 < strength) :
    seeks (reciprocal person (positive strength)) := by
  unfold reciprocal
  rw [e3p30]
  exact felt

def disappointment (expected received : Nat) := negative (expected - received)

theorem e3p42 (expected : Nat) (hope : 0 < expected) : avoids (disappointment expected 0) :=
  Nat.sub_pos_of_lt hope

theorem e3p43 (hostility answer : Nat) (felt : 0 < answer) :
    hostility < ((negative hostility).add (negative answer)).pain ∧
    (hostility < answer → seeks ((negative hostility).add (positive answer))) := by
  simp [negative, positive, add, seeks, felt]

theorem e3p44 (hostility love : Nat) (prior : 0 < hostility) (overcome : hostility < love) :
    seeks ((negative hostility).add (positive love)) ∧
    ((negative hostility).add (positive love)).joy = love ∧
    love < ((positive love).add (positive hostility)).joy := by
  simp [seeks, negative, positive, add, prior, overcome]

theorem e3p45 [DecidableEq Person] (attacker : Person) (harm : Nat) (nonzero : 0 < harm) :
    avoids (attributed attacker attacker (toward true (negative harm))) := by
  rw [e3p22]
  exact nonzero

theorem e3p46 (group : Person → Object) (reaction : Object → Affect)
    (first second : Person) (shared : group first = group second) :
    reaction (group first) = reaction (group second) :=
  congrArg reaction shared

theorem e3p47 {harm : Nat} (felt : 0 < harm) :
    mixed ((toward false (negative harm)).add (imitate true ⟨0, 0⟩ (negative harm))) := by
  rw [e3p27]
  exact ⟨by simpa [toward, negative, add, reverse] using felt, by simpa [negative, add, toward, reverse] using felt⟩

def credit (weight strength : Nat) := weight * strength

theorem e3p48 (less more strength : Nat) (positiveEffect : 0 < strength) (lower : less < more) :
    credit 0 strength = 0 ∧ credit less strength < credit more strength :=
  ⟨Nat.zero_mul _, Nat.mul_lt_mul_of_pos_right lower positiveEffect⟩

theorem e3p49 (strength : Nat) (felt : 0 < strength) (constrained free : Nat)
    (sole : constrained < free) : credit constrained strength < credit free strength :=
  (e3p48 constrained free strength felt sole).2

theorem e3p50 (thing : Object) (anticipated : Affect) :
    ∃ cue : Object → Unit → Prop, ∃ response : Unit → Affect → Prop,
      Association cue response thing anticipated :=
  e3p15 thing anticipated

def responseAt (person time object : Bool) : Bool := (person != time) == object

theorem e3p51 (object : Bool) :
    responseAt false false object ≠ responseAt true false object ∧
    responseAt false false object ≠ responseAt false true object := by
  cases object <;> decide

theorem e3p52 (baseline novelty : Nat) (distinct : 0 < novelty) :
    baseline < baseline + novelty :=
  Nat.lt_add_of_pos_right distinct

theorem e3p53 (power less more : Nat) (capable : 0 < power) (clearer : less < more)
    (noticed : 0 < less) :
    0 < credit less power ∧ credit less power < credit more power :=
  ⟨Nat.mul_pos noticed capable, (e3p48 less more power capable clearer).2⟩

theorem e3p54 (selected : Object → Prop) (gain : Object → Int)
    (reject : ∀ thing, gain thing ≤ 0 → ¬ selected thing) :
    ∀ thing, selected thing → 0 < gain thing := by
  intro thing chosen
  exact Int.lt_of_not_ge (fun weak => reject thing weak chosen)

theorem e3p55 (capacity desired : Nat) (shortfall : capacity < desired) :
    avoids (disappointment desired capacity) :=
  Nat.sub_pos_of_lt shortfall

theorem e3p56 (kind : Object → Affect) (recover : Affect → Object)
    (identifiable : ∀ object, recover (kind object) = object)
    (first second : Object) (same : kind first = kind second) : first = second := by
  rw [← identifiable first, ← identifiable second, same]

theorem e3p57 (essence : Person → Object) (response : Object → Affect)
    (first second : Person) (different : response (essence first) ≠ response (essence second)) :
    essence first ≠ essence second :=
  fun same => different (congrArg response same)

inductive Family where
  | joy
  | desire
  | pain

theorem e3p58 (active : Object → Prop) (kind : Object → Family)
    (clear : Object → Prop) (adequacy : ∀ object, clear object → active object)
    (joyful : ∃ object, clear object ∧ kind object = .joy)
    (desiring : ∃ object, clear object ∧ kind object = .desire) :
    (∃ object, active object ∧ kind object = .joy) ∧
    (∃ object, active object ∧ kind object = .desire) := by
  obtain ⟨first, known, joy⟩ := joyful
  obtain ⟨second, understood, desire⟩ := desiring
  exact ⟨⟨first, adequacy first known, joy⟩, ⟨second, adequacy second understood, desire⟩⟩

theorem e3p59 (active : Object → Prop) (kind : Object → Family) (gain : Object → Int)
    (capacity : ∀ object, active object → 0 ≤ gain object)
    (loss : ∀ object, kind object = .pain → gain object < 0)
    (object : Object) (action : active object) :
    kind object = .joy ∨ kind object = .desire := by
  cases same : kind object with
  | joy => exact Or.inl rfl
  | desire => exact Or.inr rfl
  | pain => exact (Int.not_lt_of_ge (capacity object action) (loss object same)).elim

end Ethica.PartIII
