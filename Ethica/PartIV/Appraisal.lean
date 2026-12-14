import Ethica.PartIV.Virtue

namespace Ethica.PartIV

open PartIII Affect

def worth (feeling : Affect) : Int := (feeling.joy : Int) - feeling.pain

theorem e4p41 (amount : Nat) (positiveAmount : 0 < amount) :
    0 < worth (positive amount) ∧ worth (negative amount) < 0 := by
  simp [worth, positive, negative]
  omega

def whole (first second : Nat) := min first second

theorem e4p42 (first second gain : Nat) (rise : 0 < gain) :
    whole first second < whole (first + gain) (second + gain) ∧
    whole (first - gain) (second - gain) ≤ whole first second := by
  unfold whole
  omega

theorem e4p43 (baseline excess : Nat) (alive : 0 < baseline) (stimulus : 0 < excess) :
    baseline < baseline + excess ∧
    whole (baseline + excess) (baseline - excess) < whole baseline baseline ∧
    whole (baseline + excess) (baseline - excess) < whole (baseline + excess - 1) baseline := by
  unfold whole
  omega

theorem e4p44 (limit : Nat) :
    ∃ love : Affect, limit < love.joy ∧ limit < love.desire :=
  ⟨positive (limit+1), Nat.lt_succ_self _, Nat.lt_succ_self _⟩

theorem e4p45 (injury privateGain : Nat) (dominates : privateGain < injury) :
    worth ⟨privateGain, injury⟩ < 0 := by
  simp [worth]
  omega

theorem e4p46 (hostility kindness : Nat) (felt : 0 < kindness) :
    worth ((negative hostility).add (negative kindness)) <
      worth ((negative hostility).add (positive kindness)) := by
  simp [worth, add, negative, positive]
  omega

theorem e4p47 (hope fear : Nat) (uncertain : 0 < fear) :
    worth ⟨hope, fear⟩ < worth (positive hope) := by
  simp [worth, positive]
  omega

def error (reported actual : Nat) := (reported - actual) + (actual - reported)

theorem e4p48 (reported actual : Nat) :
    0 < error reported actual ↔ reported ≠ actual := by
  unfold error
  omega

theorem e4p49 (actual excess : Nat) (praise : 0 < excess) :
    actual < actual + excess ∧ error (actual + excess) actual = excess := by
  unfold error
  omega

theorem e4p50 (help sadness : Nat) (painful : 0 < sadness) :
    worth ⟨help, sadness⟩ < worth (positive help) :=
  e4p47 help sadness painful

theorem e4p51 :
    ∃ creditGiven actual : Nat, 0 < creditGiven ∧ error creditGiven actual = 0 :=
  ⟨1, 1, by decide, rfl⟩

def approval (reported actual : Nat) := actual - error reported actual

theorem e4p52 (actual : Nat) : Best (fun reported => approval reported actual) actual := by
  intro reported
  change approval reported actual ≤ approval actual actual
  unfold approval error
  omega

theorem e4p53 (reported actual : Nat) (low : reported < actual) :
    error reported actual ≠ 0 :=
  Nat.ne_of_gt ((e4p48 reported actual).mpr (Nat.ne_of_lt low))

theorem e4p54 (mistake regret : Nat) (first : 0 < mistake) (second : 0 < regret) :
    mistake < mistake + regret ∧ regret < mistake + regret := by omega

theorem e4p55 (reported actual bound : Nat)
    (extreme : actual + bound < reported ∨ reported + bound < actual) :
    bound < error reported actual := by
  unfold error
  omega

theorem e4p56 (reported actual bound resources : Nat)
    (extreme : actual + bound < reported ∨ reported + bound < actual)
    (small : bound < resources) :
    resources - error reported actual < resources - bound := by
  have := e4p55 reported actual bound extreme
  omega

theorem e4p57 (selfImage actual : Nat) (pride : actual < selfImage) :
    error selfImage selfImage < error actual selfImage := by
  unfold error
  omega

theorem e4p58 (benefit : Nat) (real : 0 < benefit) :
    0 < approval benefit benefit := by
  simpa [approval, error] using real

theorem e4p59 {Action : Type} (cost : Action → Nat) (passion reason : Nat)
    (stronger : passion ≤ reason) :
    ∀ action, cost action ≤ passion → cost action ≤ reason :=
  fun _ available => Nat.le_trans available stronger

theorem e4p59_counterexample :
    ∃ action : Bool → Bool → Prop, ∃ outcome,
      action false outcome ∧ ¬ action true outcome :=
  ⟨fun rational achieved => rational = achieved, false, rfl, by decide⟩

theorem e4p60_counterexample :
    ∃ first second : Nat, whole first second < whole (first + 1) second :=
  ⟨1, 2, by decide⟩

theorem e4p61 (desired resources : Nat) : capacity desired resources ≤ resources :=
  Nat.min_le_right _ _

end Ethica.PartIV
