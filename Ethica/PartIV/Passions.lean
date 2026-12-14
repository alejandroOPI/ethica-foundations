import Ethica.PartIII.Reciprocity

namespace Ethica.PartIV

variable {Thing : Type}

theorem e4p1 (world : PartIII.World Thing) (positive divine accurate : Thing → Prop)
    (included : ∀ idea, positive idea → divine idea)
    (truth : ∀ idea, divine idea → accurate idea)
    (external : PartIII.E3P4 world)
    (reflexive : ∀ idea, world.internalTo idea idea)
    (asTrue : ∀ cause target, accurate cause → world.canDestroy cause target →
      accurate target → world.canDestroy target target) :
    ∀ cause target, accurate cause → positive target → ¬ world.canDestroy cause target := by
  intro cause target correct content destroys
  apply PartII.e2p33 positive divine accurate included truth
  exact ⟨target, content, fun valid =>
    external target target (asTrue cause target correct destroys valid) (reflexive target)⟩

theorem e4p2 (complete passive : Prop) (needs : Thing → Prop)
    (partialCause : passive → ¬ complete)
    (independence : (¬ ∃ other, needs other) → complete) :
    passive → ¬ ¬ ∃ other, needs other :=
  fun passion isolated => partialCause passion (independence isolated)

def Unbounded (power : Thing → Nat) := ∀ bound, ∃ thing, bound < power thing

theorem e4p3 (power : Thing → Nat) (seed : Thing)
    (stronger : ∀ thing, ∃ other, power thing < power other) : Unbounded power := by
  intro bound
  induction bound with
  | zero =>
    obtain ⟨other, greater⟩ := stronger seed
    exact ⟨other, Nat.lt_of_le_of_lt (Nat.zero_le _) greater⟩
  | succ bound ih =>
    obtain ⟨thing, beyond⟩ := ih
    obtain ⟨other, greater⟩ := stronger thing
    exact ⟨other, Nat.lt_of_le_of_lt beyond greater⟩

theorem e4p4 (power : Thing → Nat) (ours : Nat) (exposed : Thing → Prop)
    (unlimited : Unbounded power) (contact : ∀ other, ours < power other → exposed other) :
    ∃ other, exposed other := by
  obtain ⟨other, greater⟩ := unlimited ours
  exact ⟨other, contact other greater⟩

def pressure (ours outside : Nat) := outside - ours

theorem e4p5 (ours : Nat) :
    ∃ first second, pressure ours first ≠ pressure ours second := by
  exact ⟨ours, ours + 1, by unfold pressure; omega⟩

theorem e4p6 (power : Thing → Nat) (ours : Nat) (unlimited : Unbounded power) :
    ∃ other, ours < pressure ours (power other) := by
  obtain ⟨other, stronger⟩ := unlimited (ours + ours)
  exact ⟨other, by unfold pressure; omega⟩

structure Impulse where
  direction : Bool
  force : Nat

def balance (impulse : Impulse) : Int :=
  if impulse.direction then impulse.force else -(impulse.force : Int)

def Overcomes (reaction original : Impulse) : Prop :=
  if original.direction then balance original + balance reaction < 0
  else 0 < balance original + balance reaction

theorem e4p7 (reaction original : Impulse) :
    Overcomes reaction original ↔
      reaction.direction ≠ original.direction ∧ original.force < reaction.force := by
  obtain ⟨first, _⟩ := reaction
  obtain ⟨second, _⟩ := original
  cases first <;> cases second <;> simp [Overcomes, balance] <;> omega

theorem equal_cancellation (force : Nat) :
    balance ⟨true, force⟩ + balance ⟨false, force⟩ = 0 ∧
      ¬ Overcomes ⟨false, force⟩ ⟨true, force⟩ := by
  simp [balance, e4p7]
  omega

def judgment (aware : Bool) (impulse : Impulse) : Option Bool :=
  if aware then some impulse.direction else none

theorem e4p8 (aware : Bool) (impulse : Impulse) (good : Bool) :
    judgment aware impulse = some good ↔ aware = true ∧ impulse.direction = good := by
  cases aware <;> simp [judgment]

def intensity (base salience : Nat) := base * salience

theorem ranked {base lower higher : Nat} (positive : 0 < base) (rank : lower < higher) :
    intensity base lower < intensity base higher :=
  Nat.mul_lt_mul_of_pos_left rank positive

theorem e4p9 {base : Nat} (positive : 0 < base) (absent : Nat) :
    intensity base absent < intensity base (absent + 1) :=
  ranked positive (Nat.lt_succ_self _)

theorem e4p10 {base near far : Nat} (positive : 0 < base)
    (horizon : Nat) (earlier : near < far) (withinRange : far ≤ horizon) :
    intensity base (horizon - far) < intensity base (horizon - near) :=
  ranked positive (by omega)

theorem e4p11_to_13 {base : Nat} (positive : 0 < base)
    (contingent possible necessary past : Nat)
    (possibility : contingent < possible) (necessity : possible < necessary)
    (memory : contingent < past) :
    intensity base possible < intensity base necessary ∧
    intensity base contingent < intensity base possible ∧
    intensity base contingent < intensity base past :=
  ⟨ranked positive necessity, ranked positive possibility, ranked positive memory⟩

theorem e4p14 (knowledge original : Impulse) (pure : knowledge.force = 0) :
    ¬ Overcomes knowledge original := by
  rw [e4p7, pure]
  exact fun result => Nat.not_lt_zero _ result.2

theorem e4p15 (power : Thing → Nat) (unlimited : Unbounded power) (original : Impulse) :
    ∃ other, Overcomes ⟨!original.direction, power other⟩ original := by
  obtain ⟨other, greater⟩ := unlimited original.force
  refine ⟨other, (e4p7 _ _).mpr ⟨?_, greater⟩⟩
  change (!original.direction) ≠ original.direction
  cases original.direction <;> decide

theorem more_vulnerable (weaker stronger : Nat) (lower : weaker < stronger) :
    (∀ rival, Overcomes rival ⟨true, stronger⟩ → Overcomes rival ⟨true, weaker⟩) ∧
    ∃ rival, Overcomes rival ⟨true, weaker⟩ ∧ ¬ Overcomes rival ⟨true, stronger⟩ := by
  constructor
  · intro rival wins
    obtain ⟨opposed, greater⟩ := (e4p7 _ _).mp wins
    exact (e4p7 _ _).mpr ⟨opposed, Nat.lt_trans lower greater⟩
  · exact ⟨⟨false, stronger⟩, (e4p7 _ _).mpr ⟨Bool.false_ne_true, lower⟩,
      fun wins => Nat.lt_irrefl stronger ((e4p7 _ _).mp wins).2⟩

theorem e4p18 (baseline amount : Nat) (felt : 0 < amount) :
    baseline - amount < baseline + amount := by omega

theorem e4p19 (impulse : Impulse) (aware good : Bool)
    (known : judgment aware impulse = some good) (felt : 0 < impulse.force) :
    (good = true → 0 < balance impulse) ∧ (good = false → balance impulse < 0) := by
  have same := ((e4p8 _ _ _).mp known).2
  cases good <;> simp [balance, same] <;> omega

end Ethica.PartIV
