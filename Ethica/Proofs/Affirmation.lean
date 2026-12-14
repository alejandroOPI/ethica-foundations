import Ethica.Proofs.Social

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type}

/-- Two prospective continuations of an encounter. The positive one keeps
the object before the mind. The other supplies an excluding affection.
The power measures describe conditions of the same embodied subject. -/
structure Scene (X : Type) where
  a : Appraisal X
  viewer : II.Mind a.ideas
  sameBody : ∀ x, (a.observer x).body = viewer.body
  object : a.Entity
  event : a.Entity
  occurs : viewer.event viewer.body event
  causes : a.frame.cause viewer.body event ∧ a.frame.cause object event
  record : Nat → a.Entity → Prop
  time : Nat
  entry : record time event
  veto : Bool → Nat → a.Entity → Prop
  openNow : ∀ b, ¬ veto b time object
  next : ∀ b, veto b (time+1) object ↔ b = false
  option : Bool → X
  different : option true ≠ option false

namespace Scene

variable (c : Scene X)

def seen (b : Bool) (n : Nat) := II.Appears c.viewer c.record (c.veto b) n c.object

def gain := c.a.body c.a.neutral < c.a.body (c.option true)
def loss := c.a.body (c.option true) < c.a.body c.a.neutral

/-- Restoring precisely the baseline, or going beyond it, suffices.
A different option with the same score need not be pursued. -/
def restores := c.option false = c.a.neutral ∨
  c.a.body c.a.neutral < c.a.body (c.option false)

def affirms := c.a.effort (c.option true) ∧ c.seen true c.time ∧ c.seen true (c.time+1)
def denies := c.a.effort (c.option false) ∧ c.seen false c.time ∧ ¬ c.seen false (c.time+1)

theorem appearances (b : Bool) :
    c.seen b c.time ∧ (c.seen b (c.time+1) ↔ b = true) := by
  have current : c.seen b c.time :=
    (II.appearanceReport c.viewer c.a.ground (excluded := c.veto b) c.entry c.occurs c.causes 0
      (by intro j le; have := Nat.eq_zero_of_le_zero le; subst j; exact c.openNow b)).1 0
        (Nat.le_refl _)
  refine ⟨current, ?_⟩
  unfold seen
  rw [II.lastPresentation, c.next]
  cases b with
  | false => simp
  | true => exact ⟨fun _ => rfl, fun _ => ⟨by decide, Or.inr current⟩⟩

end Scene

theorem gainOption (c : Scene X) (rise : c.gain) : c.affirms :=
  ⟨pursueGain c.a rise, (c.appearances true).1, (c.appearances true).2.mpr rfl⟩

theorem reliefOption (c : Scene X) (drop : c.loss) (relief : c.restores) :
    c.denies ∧ c.a.mind (c.option true) < c.a.mind (c.option false) := by
  have step := (parallelScales c.a.toMeasures _ _).1.mp drop
  have scene := c.appearances false
  refine ⟨⟨?_, scene.1, fun h => Bool.false_ne_true (scene.2.mp h)⟩, ?_⟩
  · exact relief.elim (fun eq => eq.symm ▸ c.a.baseline) (pursueGain c.a)
  · rcases relief with eq | higher
    · rwa [eq]
    · exact Nat.lt_trans step ((parallelScales c.a.toMeasures _ _).1.mp higher)

/-- Consider each component of a mixed affect separately. This permits
opposed efforts regarding a single subject matter. -/
structure Responses (X : Type) where
  pleasant : Scene X
  painful : Scene X
  sameViewer : HEq pleasant.viewer painful.viewer
  sameObject : HEq pleasant.object painful.object
  sameTime : pleasant.time = painful.time

namespace Responses

variable (r : Responses X)

def registers (a : Affect) :=
  (0 < a.joy → r.pleasant.gain) ∧
  (0 < a.pain → r.painful.loss ∧ r.painful.restores)

def favors (a : Affect) :=
  (0 < a.joy → r.pleasant.affirms) ∧ (0 < a.pain → r.painful.denies)

def opposes (a : Affect) :=
  (0 < a.pain → r.pleasant.affirms) ∧ (0 < a.joy → r.painful.denies)

theorem direct (a : Affect) (react : r.registers a) : r.favors a :=
  ⟨fun joy => gainOption _ (react.1 joy),
    fun pain => (reliefOption _ (react.2 pain).1 (react.2 pain).2).1⟩

end Responses

variable {k : Nat}

theorem weightedAffirmation (care : 0 < k) (a : Affect) (own loved : Responses X)
    (self : own.registers a) (other : loved.registers (share k true a)) :
    own.favors a ∧ loved.favors a := by
  have order := weightedSympathy care ⟨0,0⟩ a
  have effort := loved.direct _ other
  exact ⟨own.direct _ self, fun joy => effort.1
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (order.1.mpr joy)),
    fun pain => effort.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) (order.2.mpr pain))⟩

theorem weightedDenial (care : 0 < k) (a : Affect) (hated : Responses X)
    (other : hated.registers (share k false a)) : hated.opposes a := by
  have order := weightedOpposition care ⟨0,0⟩ a
  have effort := hated.direct _ other
  exact ⟨fun pain => effort.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (order.1.mpr pain)),
    fun joy => effort.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) (order.2.mpr joy))⟩

end Ethica.Proofs.III
