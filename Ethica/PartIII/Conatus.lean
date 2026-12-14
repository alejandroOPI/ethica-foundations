namespace Ethica.PartIII

structure World (Thing : Type) where
  internalTo : Thing → Thing → Prop
  canDestroy : Thing → Thing → Prop
  expressesPower : Thing → Prop
  resists : Thing → Thing → Prop

variable {Thing : Type} (world : World Thing)

def E3P4 : Prop :=
  ∀ cause thing, world.canDestroy cause thing → ¬ world.internalTo cause thing

def Compatible (first second : Thing) : Prop :=
  ∃ subject, world.internalTo first subject ∧ world.internalTo second subject

def E3P5 : Prop :=
  ∀ cause thing, world.canDestroy cause thing → ¬ Compatible world cause thing

def DestructionLifts : Prop :=
  ∀ cause thing subject, world.internalTo thing subject →
    world.canDestroy cause thing → world.canDestroy cause subject

theorem e3p5_of_lifting (external : E3P4 world) (lift : DestructionLifts world) :
    E3P5 world := by
  intro cause thing destroys compatible
  obtain ⟨subject, causeIn, thingIn⟩ := compatible
  exact external cause subject (lift cause thing subject thingIn destroys) causeIn

def StructuralOpposition : Prop :=
  ∀ thing, world.expressesPower thing ∧
    ∀ cause, world.canDestroy cause thing → ¬ Compatible world cause thing

def ActiveStriving : Prop :=
  ∀ thing, world.expressesPower thing ∧
    ∀ cause, world.canDestroy cause thing → world.resists thing cause

theorem structural_reading (power : ∀ thing, world.expressesPower thing)
    (contrary : E3P5 world) : StructuralOpposition world :=
  fun thing => ⟨power thing, fun cause => contrary cause thing⟩

def OppositionImpliesResistance : Prop :=
  ∀ thing cause, world.expressesPower thing → world.canDestroy cause thing →
    ¬ Compatible world cause thing → world.resists thing cause

theorem active_reading (opposition : StructuralOpposition world)
    (bridge : OppositionImpliesResistance world) : ActiveStriving world := by
  intro thing
  obtain ⟨power, incompatible⟩ := opposition thing
  exact ⟨power, fun cause threat => bridge thing cause power threat (incompatible cause threat)⟩

namespace Example

inductive Entity where
  | flame
  | water

open Entity

def scene (responds : Prop) : World Entity where
  internalTo := Eq
  canDestroy := fun cause thing => cause = water ∧ thing = flame
  expressesPower := fun _ => True
  resists := fun thing cause => thing = flame ∧ cause = water ∧ responds

theorem external (responds : Prop) : E3P4 (scene responds) := by
  intro cause thing threat
  change cause = water ∧ thing = flame at threat
  obtain ⟨rfl, rfl⟩ := threat
  change water ≠ flame
  intro equal
  cases equal

theorem lifts (responds : Prop) : DestructionLifts (scene responds) := by
  intro cause thing subject inside threat
  change thing = subject at inside
  exact inside ▸ threat

theorem structural (responds : Prop) : StructuralOpposition (scene responds) :=
  structural_reading _ (fun _ => trivial) (e3p5_of_lifting _ (external responds) (lifts responds))

theorem counterexample :
    E3P4 (scene False) ∧ E3P5 (scene False) ∧
    StructuralOpposition (scene False) ∧ ¬ ActiveStriving (scene False) := by
  refine ⟨external False, e3p5_of_lifting _ (external False) (lifts False), structural False, ?_⟩
  intro active
  exact ((active flame).2 water ⟨rfl, rfl⟩).2.2

theorem responding_scene : ActiveStriving (scene True) := by
  apply active_reading _ (structural True)
  intro thing cause _ threat _
  exact ⟨threat.2, threat.1, trivial⟩

end Example

namespace Parts

inductive Entity where
  | flame
  | water
  | vessel

open Entity

def scene : World Entity where
  internalTo := fun part whole => part = whole ∨ whole = vessel
  canDestroy := fun cause thing => cause = water ∧ thing = flame
  expressesPower := fun _ => True
  resists := fun _ _ => False

theorem counterexample : E3P4 scene ∧ ¬ E3P5 scene := by
  constructor
  · intro cause thing threat
    change cause = water ∧ thing = flame at threat
    obtain ⟨rfl, rfl⟩ := threat
    change ¬ (water = flame ∨ flame = vessel)
    intro inside
    cases inside with
    | inl equal => cases equal
    | inr equal => cases equal
  · intro contrary
    exact contrary water flame ⟨rfl, rfl⟩ ⟨vessel, Or.inr rfl, Or.inr rfl⟩

end Parts
end Ethica.PartIII
