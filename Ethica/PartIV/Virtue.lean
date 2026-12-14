import Ethica.PartIV.Passions

namespace Ethica.PartIV

variable {Person Act Good : Type}

def capacity (effort ability : Nat) := min effort ability

theorem e4p20 (less more ability : Nat) (rise : less < more) :
    capacity less ability ≤ capacity more ability ∧
    (ability ≤ less → capacity less ability = capacity more ability) := by
  unfold capacity
  omega

theorem e4p21 (desires : Prop → Prop) (blessed living : Prop)
    (requiresLife : blessed → living)
    (means : ∀ endGoal condition, desires endGoal → (endGoal → condition) → desires condition) :
    desires blessed → desires living :=
  fun wish => means blessed living wish requiresLife

theorem e4p22 (virtue : Good → Prop) (requiresGood : Good → Good → Prop) (survival : Good)
    (root : ∀ good, virtue good → requiresGood good survival)
    (asymmetric : ∀ first second, requiresGood first second → ¬ requiresGood second first) :
    ¬ ∃ good, virtue good ∧ requiresGood survival good := by
  rintro ⟨good, worthy, prior⟩
  exact asymmetric good survival (root good worthy) prior

theorem e4p23 (virtuous active understands : Act → Prop)
    (owned : ∀ act, virtuous act → active act)
    (clear : ∀ act, active act → understands act) :
    ∀ act, ¬ understands act → ¬ virtuous act :=
  fun act unclear good => unclear (clear act (owned act good))

theorem e4p24 (active rational preserves : Act → Prop)
    (agreement : ∀ act, active act ↔ rational act) (act : Act) :
    (active act ∧ preserves act) ↔ (rational act ∧ preserves act) :=
  and_congr (agreement act) Iff.rfl

theorem e4p25 (meansTo : Good → Good → Prop) (survival : Good)
    (prior : ∀ endGoal, meansTo survival endGoal → meansTo endGoal survival)
    (asymmetric : ∀ first second, meansTo first second → ¬ meansTo second first) :
    ¬ ∃ endGoal, meansTo survival endGoal := by
  rintro ⟨goal, motive⟩
  exact asymmetric survival goal motive (prior goal motive)

theorem e4p26 (useful preserves understands : Act → Prop)
    (purpose : ∀ act, useful act → preserves act)
    (intellectual : ∀ act, preserves act → understands act) :
    ∀ act, useful act → understands act :=
  fun act good => intellectual act (purpose act good)

theorem e4p27 (certainGood certainBad : Act → Prop) (change : Act → Int)
    (helps : ∀ act, certainGood act → 0 < change act)
    (hinders : ∀ act, certainBad act → change act < 0) :
    ∀ act, change act = 0 → ¬ (certainGood act ∨ certainBad act) := by
  intro act neutral judgment
  rcases judgment with good | bad
  · have := helps act good
    omega
  · have := hinders act bad
    omega

def Best (worth : Good → Nat) (goal : Good) := ∀ other, worth other ≤ worth goal

theorem e4p28 (understanding virtue : Good → Nat) (divine : Good)
    (comprehensive : Best understanding divine)
    (order : ∀ first second, understanding first ≤ understanding second → virtue first ≤ virtue second) :
    Best virtue divine :=
  fun other => order other divine (comprehensive other)

theorem e4p29 (common influences changes : Act → Prop)
    (causal : ∀ act, changes act → influences act)
    (shared : ∀ act, influences act → ¬ ¬ common act) :
    ∀ act, ¬ common act → ¬ changes act :=
  fun act apart shift => shared act (causal act shift) apart

theorem e4p30 (shared opposed : Nat) (loss : (shared : Int) - opposed < 0) :
    0 < opposed ∧ shared < opposed := by omega

theorem e4p31 (shared : Nat) (benefit : 0 < shared) : 0 < (shared : Int) - 0 := by omega

def Agree (choose : Person → Good → Bool) (first second : Person) :=
  ∀ good, choose first good = choose second good

theorem e4p32_counterexample :
    ∃ passive : Bool → Prop, ∃ choose : Bool → Bool → Bool,
      passive true ∧ passive false ∧ Agree choose true false :=
  ⟨fun _ => True, fun _ good => good, trivial, trivial, fun _ => rfl⟩

theorem e4p33 (object : Bool) :
    PartIII.responseAt false false object ≠ PartIII.responseAt true false object ∧
    PartIII.responseAt false false object ≠ PartIII.responseAt false true object :=
  PartIII.e3p51 object

theorem e4p34 (choose : Person → Good → Bool) {first second : Person} {good : Good}
    (wants : choose first good = true) (rejects : choose second good = false) :
    ¬ Agree choose first second :=
  fun agreement => Bool.false_ne_true (rejects.symm.trans ((agreement good).symm.trans wants))

theorem e4p35 (choose : Person → Good → Bool) (standard : Good → Bool)
    (rational : Person → Prop)
    (shared : ∀ person, rational person → ∀ good, choose person good = standard good)
    {first second : Person} (left : rational first) (right : rational second) :
    Agree choose first second :=
  fun good => (shared first left good).trans (shared second right good).symm

theorem e4p36 (worth : Person → Good → Nat) (common : Good → Nat) (goal : Good)
    (highest : Best common goal) (align : ∀ person good, worth person good = common good) :
    ∀ person, Best (worth person) goal := by
  intro person other
  rw [align person other, align person goal]
  exact highest other

theorem e4p37 (knowledge concern : Nat → Nat) (gain : Nat) (positive : 0 < gain)
    (rule : ∀ level, concern level = gain * knowledge level)
    {first second : Nat} (more : knowledge first < knowledge second) : concern first < concern second := by
  rw [rule, rule]
  exact Nat.mul_lt_mul_of_pos_left more positive

theorem e4p38 {before after : Nat} (opportunity : before < after)
    (value : Nat → Nat) (increasing : ∀ level, value level < value (level+1)) :
    value before < value after := by
  induction after with
  | zero => omega
  | succ later ih =>
    by_cases equal : before = later
    · subst before
      exact increasing later
    · exact Nat.lt_trans (ih (by omega)) (increasing later)

theorem e4p39 (motion rest factor : Nat) :
    (motion * factor) * rest = motion * (rest * factor) := by
  rw [Nat.mul_assoc, Nat.mul_comm factor rest]

theorem e4p40 (joint solitary cost : Nat) (gain : solitary + cost < joint) :
    solitary < joint - cost := by omega

end Ethica.PartIV
