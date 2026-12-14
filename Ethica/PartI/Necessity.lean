import Ethica.PartI.Nature

namespace Ethica.PartI

variable {World Thing Action Nature : Type}

def Determinate (acts : World → Thing → Action → Prop) : Prop :=
  ∀ world thing, ∃ action, acts world thing action ∧
    ∀ other, acts world thing other → other = action

def Invariant (acts : World → Thing → Action → Prop) : Prop :=
  ∀ first second thing action, acts first thing action → acts second thing action

theorem e1p29 (acts : World → Thing → Action → Prop) (law : Nature → Thing → Action)
    (nature : World → Nature) (governed : ∀ world thing action,
      acts world thing action ↔ action = law (nature world) thing) :
    Determinate acts := by
  intro world thing
  exact ⟨law (nature world) thing, (governed world thing _).mpr rfl,
    fun other => (governed world thing other).mp⟩

theorem e1p30 (understood real divineFeature divineMode : Thing → Prop)
    (truth : ∀ thing, understood thing → real thing)
    (exhaustive : ∀ thing, real thing → divineFeature thing ∨ divineMode thing) :
    ∀ thing, understood thing → divineFeature thing ∨ divineMode thing :=
  fun thing known => exhaustive thing (truth thing known)

theorem e1p31 (intellect mode productive : Thing → Prop)
    (particular : ∀ thing, intellect thing → mode thing)
    (exclusive : ∀ thing, productive thing → ¬ mode thing) :
    ∀ thing, intellect thing → mode thing ∧ ¬ productive thing := by
  intro thing thinks
  have specific := particular thing thinks
  exact ⟨specific, fun active => exclusive thing active specific⟩

theorem e1p32 (determines : Thing → Thing → Prop) (will : Thing) (finite : Prop)
    (casesOfWill : finite ∨ ¬ finite)
    (bounded : finite → ∃ source, source ≠ will ∧ determines source will)
    (unbounded : ¬ finite → ∃ source, source ≠ will ∧ determines source will) :
    ¬ (∀ source, determines source will → source = will) := by
  intro autonomous
  obtain ⟨source, other, influences⟩ := casesOfWill.elim bounded unbounded
  exact other (autonomous source influences)

theorem e1p33 (acts : World → Thing → Action → Prop) (law : Nature → Thing → Action)
    (nature : World → Nature) (governed : ∀ world thing action,
      acts world thing action ↔ action = law (nature world) thing)
    (fixed : ∀ first second, nature first = nature second) : Invariant acts := by
  intro first second thing action actual
  apply (governed second thing action).mpr
  rw [← fixed first second]
  exact (governed first thing action).mp actual

theorem deterministic_alternatives :
    ∃ acts : Bool → Unit → Bool → Prop, Determinate acts ∧ ¬ Invariant acts := by
  let acts := fun world : Bool => fun _ : Unit => fun action : Bool => action = world
  refine ⟨acts, e1p29 acts (fun state _ => state) id (fun _ _ _ => Iff.rfl), ?_⟩
  intro fixed
  have impossible : false = true := fixed false true () false rfl
  cases impossible

theorem e1p34 (power essence follows : Thing → Prop)
    (productive : ∀ thing, power thing ↔ follows thing)
    (essential : ∀ thing, essence thing ↔ follows thing) :
    ∀ thing, power thing ↔ essence thing :=
  fun thing => (productive thing).trans (essential thing).symm

theorem e1p35 (power essence : Thing → Prop) (existsIn : World → Thing → Prop)
    (same : ∀ thing, power thing ↔ essence thing)
    (realized : ∀ thing, essence thing → ∀ world, existsIn world thing) :
    ∀ thing, power thing → ∀ world, existsIn world thing :=
  fun thing possible => realized thing ((same thing).mp possible)

theorem e1p36 (expressesEssence expressesPower : Thing → Prop) (causes : Thing → Thing → Prop)
    (modes : ∀ thing, expressesEssence thing)
    (same : ∀ thing, expressesPower thing ↔ expressesEssence thing)
    (productive : ∀ thing, expressesPower thing → ∃ effect, causes thing effect) :
    ∀ thing, ∃ effect, causes thing effect :=
  fun thing => productive thing ((same thing).mpr (modes thing))

end Ethica.PartI
