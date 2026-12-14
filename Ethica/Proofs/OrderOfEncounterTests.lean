import Ethica.Proofs.OrderOfEncounter
import Ethica.Proofs.IdeaPartTests

namespace Ethica.Proofs.II.EncounterOrderTests

open Profiles EncounterOrder IdeaPartTests

/-- Two dispositions of each of two participants. -/
abbrev ProbeKey := Bool × Bool
abbrev Table := ProbeKey → Nat

def own (c : Bool) : ProbeKey := (false,c)
def other (c : Bool) : ProbeKey := (true,c)

private theorem edit (w : Table) (k : ProbeKey) : editable id w k := by
  refine ⟨fun l => if l = k then w l + 1 else w l,?_,?_⟩
  · simp
  · intro l ne
    simp [ne]

/-- First test the body. Which response of the other individual
is elicited next depends on what just happened. -/
def branch : Round (id : Table → Table) Bool where
  before j k := j = false ∧ k = true
  founded := by
    constructor
    intro j
    constructor
    rintro i ⟨rfl,_⟩
    exact ⟨_,fun _ bad => (Bool.false_ne_true bad.2).elim⟩
  query w j := if j then other (decide (w (own false) = 0)) else own false
  step := by
    intro s t j prev
    cases j
    · rfl
    · have eq : s (own false) = t (own false) := (prev false ⟨rfl,rfl⟩).2
      simp [eq]

def start (k : ProbeKey) : Nat := if k = other true then 1 else 0

def reflection (w : Table) (j : Bool) := ideas.idea (branch.record w j).2

def responses (j : Bool) (w : Table) := (branch.record w j).2

/-- Opposing responses 0 and 1. A difference involving 2 need
not be an opposition. -/
def opposed (a b : Nat) := a + b = 1

/-- One mind can compare the two responses accurately while still
lacking the complete profile of either participant or of itself. -/
theorem compareWhilePartial :
    (¬ Settled reflection (fun w c => ideas.idea (profile id own w c)) start) ∧
    (¬ Settled branch.record (profile id own) start) ∧
    (¬ Settled branch.record (profile id other) start) ∧
    Settled branch.record (fun v => relations opposed (fun j => responses j v)) start ∧
    (∀ v, branch.record start = branch.record v →
      responses false v ≠ responses true v ∧ opposed (responses false v) (responses true v)) := by
  have body : ¬ branch.asked start (own true) := by
    rintro ⟨j,eq⟩
    cases j <;> revert eq <;> decide
  have external : ¬ branch.asked start (other false) := by
    rintro ⟨j,eq⟩
    cases j <;> revert eq <;> decide
  obtain ⟨mind,left,right⟩ := corollary branch ideas own other branch.record reflection start
    (fun _ same => same) (fun _ same => funext fun j =>
      congrArg ideas.idea (congrArg Prod.snd (congrFun same j)))
    ⟨true,body,edit _ _⟩ ⟨false,external,edit _ _⟩
  have clear := comparison branch.record responses opposed start
    (fun j _ same => congrArg Prod.snd (congrFun same j))
  refine ⟨mind,left,right,clear,?_⟩
  intro v eq
  have both := congrFun (congrFun (clear v eq) false) true
  have test : relations opposed (fun j => responses j start) false true =
      (False,True,True) := by
    change ((0 : Nat) = 1, (0 : Nat) ≠ 1, (0 : Nat) + 1 = 1) = _
    simp
  have facts := congrArg Prod.snd (both.symm.trans test)
  exact ⟨Eq.mpr (congrArg Prod.fst facts) trivial,Eq.mpr (congrArg Prod.snd facts) trivial⟩

/-- No branching or comparison strategy here. Two contacts just
happen to elicit complementary responses of the same individual. -/
def both : Round (id : Table → Table) Bool where
  before _ _ := False
  founded := ⟨fun j => ⟨j,fun _ bad => bad.elim⟩⟩
  query _ j := own j
  step _ _ _ _ := rfl

/-- Failure separately at *every* world and *every* encounter
does not give failure for the whole sequence, even at one world. -/
theorem complementary (w : Table) :
    (∀ j, ¬ Settled (fun v => both.record v j) (profile id own) w) ∧
    Settled both.record (profile id own) w ∧
    Settled both.record (fun v c => ideas.idea (profile id own v c)) w := by
  have known := (coverage both own w (fun _ _ => edit _ _)).mpr (fun c => ⟨c,rfl⟩)
  refine ⟨?_,known,fun v eq => funext fun c => congrArg ideas.idea (congrFun (known v eq) c)⟩
  intro j
  obtain ⟨v,diff,same⟩ := edit w (own (!j))
  have eq : both.record w j = both.record v j :=
    Prod.ext rfl (same (own j) (by cases j <;> decide))
  exact fun settles => diff (congrFun (settles v eq) (!j))

/-- Two responses constrained always to coincide. The second probe
is never tried. No independent edit of it is admissible. -/
def linked : Round (fun n : Nat => fun _ : Bool => n) Unit where
  before _ _ := False
  founded := ⟨fun j => ⟨j,fun _ bad => bad.elim⟩⟩
  query _ _ := false
  step _ _ _ _ := rfl

theorem correlated (n : Nat) :
    ¬ linked.asked n true ∧
    (¬ editable (fun m : Nat => fun _ : Bool => m) n true) ∧
    Settled linked.record (profile (fun m : Nat => fun _ : Bool => m) id) n := by
  refine ⟨fun ⟨_,eq⟩ => Bool.false_ne_true eq,
    fun ⟨_,diff,same⟩ => diff (same false Bool.false_ne_true),?_⟩
  exact fun _ eq => funext fun _ => congrArg Prod.snd (congrFun eq ())

/-- Read only the difference of two rotation counts in quarter turns.
Changing the common origin preserves every comparison, including
whether the two pointers face opposite directions. -/
def distance (v : Bool → Int) := v true - v false

def opposite (a b : Int) := (a - b) % 4 = 2

theorem relative (w : Bool → Int) :
    (∀ j, ¬ Settled distance (fun v => v j) w) ∧
    Settled distance (fun v => relations opposite v) w := by
  constructor
  · intro j known
    have eq := known (fun k => w k + 1) (by dsimp only [distance]; omega)
    change w j = w j + 1 at eq
    omega
  · apply (comparisonIff distance (fun j v => v j) opposite w).mpr
    intro v same
    unfold distance at same
    refine ⟨fun x => x + (v false - w false),?_,?_,?_⟩
    · intro j
      cases j <;> dsimp only <;> omega
    · intro j k eq
      dsimp only at eq ⊢
      omega
    · intro j k
      dsimp only [opposite]
      omega

end Ethica.Proofs.II.EncounterOrderTests
