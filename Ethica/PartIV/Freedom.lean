import Ethica.PartIV.Appraisal

namespace Ethica.PartIV

variable {Act Person : Type}

theorem e4p62 (value : Act → Int) (choice : Nat → Act → Int)
    (neutral : ∀ time act, choice time act = value act) (first last : Nat) (act : Act) :
    choice first act = choice last act :=
  (neutral first act).trans (neutral last act).symm

theorem e4p63 (fear rational : Act → Prop) (loss : Act → Int)
    (fromFear : ∀ act, fear act → loss act < 0)
    (active : ∀ act, rational act → 0 ≤ loss act) :
    ∀ act, fear act → ¬ rational act :=
  fun act afraid reason => Int.not_lt_of_ge (active act reason) (fromFear act afraid)

theorem e4p64 (knowledgeOfEvil adequate active : Act → Prop)
    (clear : ∀ act, adequate act → active act)
    (pain : ∀ act, knowledgeOfEvil act → ¬ active act) :
    ∀ act, knowledgeOfEvil act → ¬ adequate act :=
  fun act knows complete => pain act knows (clear act complete)

theorem e4p65 {small large : Int} (order : small < large) :
    max small large = large ∧ max (-small) (-large) = -small := by omega

theorem e4p66 (first last : Nat) (choice : Nat → Act → Int)
    (neutral : ∀ earlier later act, choice earlier act = choice later act)
    {less greater : Act} (rank : choice first less < choice first greater) :
    choice first less < choice last greater := by
  rw [← neutral first last]
  exact rank

theorem e4p67_counterexample :
    ∃ fearful : Bool → Prop, ∃ attention : Bool → Nat,
      (∀ subject, ¬ fearful subject) ∧ attention true > attention false :=
  ⟨fun _ => False, fun death => if death then 2 else 1, fun _ h => h, by decide⟩

theorem e4p68 (good evil clear : Act → Prop)
    (adequate : ∀ act, clear act)
    (inadequate : ∀ act, evil act → ¬ clear act)
    (contrast : ∀ act, good act → ∃ alternative, evil alternative) :
    ∀ act, ¬ good act ∧ ¬ evil act := by
  have noEvil := fun act harm => inadequate act harm (adequate act)
  intro act
  refine ⟨?_, noEvil act⟩
  intro benefit
  obtain ⟨alternative, harm⟩ := contrast act benefit
  exact noEvil alternative harm

theorem e4p69 (danger courage : Impulse) :
    Overcomes courage danger ↔
    Overcomes ⟨!courage.direction, courage.force⟩ ⟨!danger.direction, danger.force⟩ := by
  rw [e4p7, e4p7]
  simp

theorem e4p70 (benefit debt : Nat) (burden : benefit < debt) :
    (benefit : Int) - debt < 0 := by omega

theorem e4p71 (free : Person → Prop) (grateful : Person → Person → Prop)
    (autonomous : ∀ giver receiver, grateful giver receiver → free giver)
    {first second : Person} (reciprocal : grateful first second ∧ grateful second first) :
    free first ∧ free second :=
  ⟨autonomous _ _ reciprocal.1, autonomous _ _ reciprocal.2⟩

theorem e4p72 (fraud universalFraud trust : Prop)
    (universalize : fraud → universalFraud)
    (collapse : universalFraud → ¬ trust) (required : trust) : ¬ fraud :=
  fun deception => collapse (universalize deception) required

theorem e4p73 (solitary cooperation constraint : Nat) (advantage : constraint < cooperation) :
    solitary < solitary + cooperation - constraint :=
  e4p40 _ _ _ (by omega)

end Ethica.PartIV
