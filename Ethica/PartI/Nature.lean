import Ethica.PartI.Monism

namespace Ethica.PartI

variable {Thing Feature World : Type}

def InfinitelyMany (predicate : Thing → Prop) : Prop :=
  ∃ sequence : Nat → Thing, (∀ index, predicate (sequence index)) ∧
    ∀ left right, sequence left = sequence right → left = right

theorem e1p16 (expresses : Feature → Prop) (follows : Thing → Prop)
    (effect : Feature → Thing) (many : InfinitelyMany expresses)
    (productive : ∀ feature, expresses feature → follows (effect feature))
    (distinct : ∀ first second, expresses first → expresses second →
      effect first = effect second → first = second) : InfinitelyMany follows := by
  obtain ⟨sequence, included, injective⟩ := many
  refine ⟨fun index => effect (sequence index), fun index => productive _ (included index), ?_⟩
  exact fun left right equal =>
    injective left right (distinct _ _ (included left) (included right) equal)

theorem convergent_effects :
    InfinitelyMany (fun _ : Nat => True) ∧
    (∀ feature : Nat, ∃ effect : Unit, effect = (fun _ : Nat => ()) feature) ∧
    ¬ InfinitelyMany (fun _ : Unit => True) := by
  refine ⟨⟨id, fun _ => trivial, fun _ _ same => same⟩, fun _ => ⟨(), rfl⟩, ?_⟩
  rintro ⟨_, _, injective⟩
  exact Nat.zero_ne_one (injective 0 1 rfl)

theorem e1p17 (inside constrains : Thing → Prop)
    (allInside : ∀ thing, inside thing)
    (external : ∀ thing, constrains thing → ¬ inside thing) :
    ¬ ∃ thing, constrains thing := by
  rintro ⟨thing, constraint⟩
  exact external thing constraint (allInside thing)

theorem e1p18 (inside causes : Thing → Prop)
    (allInside : ∀ thing, inside thing) (source : ∀ thing, causes thing) :
    (∀ effect, causes effect ∧ inside effect) ∧ ¬ ∃ effect, causes effect ∧ ¬ inside effect := by
  refine ⟨fun effect => ⟨source effect, allInside effect⟩, ?_⟩
  rintro ⟨effect, _, outside⟩
  exact outside (allInside effect)

open Ethica.Pars1 EthicaWorld

section Eternity

variable [EthicaWorld Thing]

theorem e1p19 {god : Thing} (divine : IsGod god) (essential : E1P7 Thing)
    (timeless : ∀ subject : Thing, causaSui subject → eternal subject)
    (expression : ∀ feature, Attribute feature god → eternal god → eternal feature) :
    eternal god ∧ ∀ feature, Attribute feature god → eternal feature := by
  have forever := timeless god (essential god divine.1)
  exact ⟨forever, fun feature belongs => expression feature belongs forever⟩

theorem e1p20 {god : Thing} (expressesExistence : Thing → Prop)
    (timeless : ∀ feature, Attribute feature god → eternal feature)
    (express : ∀ feature, Attribute feature god → eternal feature → expressesExistence feature)
    (exhaustive : ∀ feature, expressesExistence feature → Attribute feature god) :
    ∀ feature, Attribute feature god ↔ expressesExistence feature :=
  fun feature => ⟨fun belongs => express feature belongs (timeless feature belongs),
    exhaustive feature⟩

end Eternity

def Everywhere (present : World → Nat → Thing → Prop) (thing : Thing) : Prop :=
  ∀ world time, present world time thing

def Preserves (present : World → Nat → Thing → Prop) (source target : Thing) : Prop :=
  ∀ world time, present world time source → present world time target

theorem e1p21 (present : World → Nat → Thing → Prop) {source effect : Thing}
    (unrestricted : Everywhere present source) (law : Preserves present source effect) :
    Everywhere present effect :=
  fun world time => law world time (unrestricted world time)

theorem e1p22 (present : World → Nat → Thing → Prop) {source middle effect : Thing}
    (unrestricted : Everywhere present source)
    (first : Preserves present source middle) (second : Preserves present middle effect) :
    Everywhere present effect :=
  e1p21 present (e1p21 present unrestricted first) second

theorem e1p23 (present : World → Nat → Thing → Prop) (immediate : Thing → Prop)
    (produces : Thing → Thing → Prop) (effect : Thing)
    (necessary : Everywhere present effect)
    (origin : immediate effect ∨ ∃ source, produces source effect)
    (depends : ∀ source, produces source effect → Preserves present effect source) :
    immediate effect ∨ ∃ source, produces source effect ∧ Everywhere present source := by
  rcases origin with direct | ⟨source, cause⟩
  · exact Or.inl direct
  · exact Or.inr ⟨source, cause, e1p21 present necessary (depends source cause)⟩

theorem e1p24 [EthicaWorld Thing] (causes : Thing → Thing → Prop)
    {god effect : Thing} (produced : causes god effect) (distinct : god ≠ effect)
    (exclusive : causaSui effect → E1P6Cor causes effect) : ¬ causaSui effect :=
  fun essential => distinct (exclusive essential god produced)

theorem e1p25 (needs causesEssence : Thing → Prop)
    (dependence : ∀ thing, needs thing)
    (sufficient : ∀ thing, ¬ causesEssence thing → ¬ needs thing) :
    ∀ thing, ¬ ¬ causesEssence thing :=
  fun thing denied => sufficient thing denied (dependence thing)

theorem a4_converse_fails :
    ∃ needs causesEssence : Unit → Prop,
      (∀ thing, causesEssence thing → needs thing) ∧
      (∀ thing, needs thing) ∧ ¬ (∀ thing, causesEssence thing) :=
  ⟨fun _ => True, fun _ => False, fun _ _ => trivial, fun _ => trivial, fun all => all ()⟩

theorem e1p26 (determines : Thing → Thing → Prop) (grounded : Thing → Prop)
    (positive : ∀ source effect, determines source effect → grounded effect)
    (subject : Thing) :
    ((∃ source, determines source subject) → grounded subject) ∧
    (¬ grounded subject → ¬ determines subject subject) := by
  constructor
  · rintro ⟨source, act⟩
    exact positive source subject act
  · exact fun absent self => absent (positive subject subject self)

theorem e1p27 (fixed acts cancels : Prop) (necessitation : fixed → acts)
    (cancellation : cancels → ¬ acts) (given : fixed) : ¬ cancels :=
  fun cancel => cancellation cancel (necessitation given)

def Chain (produces : Thing → Thing → Prop) (finite : Thing → Prop) : Nat → Thing → Prop
  | 0, thing => finite thing
  | depth + 1, thing => finite thing ∧ ∃ source, source ≠ thing ∧
      produces source thing ∧ Chain produces finite depth source

theorem e1p28 (produces : Thing → Thing → Prop) (finite : Thing → Prop)
    (origin : ∀ thing, finite thing → ∃ source, source ≠ thing ∧ produces source thing)
    (closed : ∀ source thing, ¬ finite source → produces source thing → ¬ finite thing)
    [DecidablePred finite] (depth : Nat) : ∀ thing, finite thing → Chain produces finite depth thing := by
  induction depth with
  | zero => exact fun _ given => given
  | succ depth ih =>
    intro thing given
    obtain ⟨source, different, cause⟩ := origin thing given
    by_cases bounded : finite source
    · exact ⟨given, source, different, cause, ih source bounded⟩
    · exact (closed source thing bounded cause given).elim

theorem alternating_chain (depth : Nat) :
    Chain (fun first second : Bool => first ≠ second) (fun _ => True) depth true := by
  apply e1p28
  · intro thing _
    exact ⟨!thing, by cases thing <;> decide, by cases thing <;> decide⟩
  · exact fun _ _ impossible _ => impossible
  · trivial

end Ethica.PartI
