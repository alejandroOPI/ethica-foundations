import Ethica.PartII.Parallelism

namespace Ethica.PartII

variable {Thing Event Idea : Type}

theorem e2p10 (substance human necessary : Thing → Prop)
    (essential : ∀ thing, substance thing → necessary thing)
    (contingent : ∀ thing, human thing → ¬ necessary thing) :
    ∀ thing, human thing → ¬ substance thing :=
  fun thing person isSubstance => contingent thing person (essential thing isSubstance)

theorem e2p11 (object : Idea → Thing) (actual finite : Thing → Prop)
    (first : Idea → Prop) (mind : Idea)
    (constitutes : first mind)
    (realized : ∀ idea, first idea → actual (object idea))
    (unlimited : ∀ idea, ¬ finite (object idea) → ¬ first idea)
    [DecidablePred finite] : ∃ thing, object mind = thing ∧ actual thing ∧ finite thing := by
  by_cases bounded : finite (object mind)
  · exact ⟨_, rfl, realized mind constitutes, bounded⟩
  · exact (unlimited mind bounded constitutes).elim

structure Perception (Thing Event Idea : Type) where
  occurs : Thing → Event → Prop
  represents : Event → Idea
  has : Idea → Prop
  object : Thing → Prop

variable (mind : Perception Thing Event Idea)

def Tracks : Prop :=
  ∀ thing, mind.object thing → ∀ event, mind.occurs thing event → mind.has (mind.represents event)

theorem e2p12 (present : Idea → Prop)
    (universal : ∀ thing event, mind.occurs thing event → present (mind.represents event))
    (localized : ∀ thing, mind.object thing → ∀ event, mind.occurs thing event →
      present (mind.represents event) → mind.has (mind.represents event)) : Tracks mind :=
  fun thing object event occurs => localized thing object event occurs (universal thing event occurs)

theorem e2p13 (body : Thing) (tracks : Tracks mind)
    (embodied : mind.object body)
    (unperceived : ∀ other, other ≠ body →
      ∃ event, mind.occurs other event ∧ ¬ mind.has (mind.represents event))
    [DecidableEq Thing] : ∀ thing, mind.object thing ↔ thing = body := by
  intro thing
  constructor
  · intro object
    by_cases equal : thing = body
    · exact equal
    · obtain ⟨event, occurs, missed⟩ := unperceived thing equal
      exact (missed (tracks thing object event occurs)).elim
  · rintro rfl
    exact embodied

theorem e2p14 (body : Thing) (object : mind.object body) (tracks : Tracks mind)
    (distinct : ∀ first second, mind.represents first = mind.represents second → first = second)
    {count : Nat} (events : Fin count → Event)
    (different : ∀ first second, events first = events second → first = second)
    (available : ∀ index, mind.occurs body (events index)) :
    ∃ ideas : Fin count → Idea, (∀ index, mind.has (ideas index)) ∧
      ∀ first second, ideas first = ideas second → first = second :=
  ⟨fun index => mind.represents (events index), fun index => tracks body object _ (available index),
    fun first second same => different first second (distinct _ _ same)⟩

theorem e2p15 (part : Thing → Prop) (ideaOf : Thing → Idea)
    (component : Idea → Prop) (composite : ∃ first second, part first ∧ part second ∧ first ≠ second)
    (preserve : ∀ thing, part thing → component (ideaOf thing))
    (faithful : ∀ first second, ideaOf first = ideaOf second → first = second) :
    ∃ first second, component first ∧ component second ∧ first ≠ second := by
  obtain ⟨first, second, left, right, distinct⟩ := composite
  exact ⟨_, _, preserve first left, preserve second right, fun same => distinct (faithful _ _ same)⟩

theorem e2p16 (causes involves : Thing → Prop) (body object : Thing)
    (joint : causes body ∧ causes object)
    (a4 : ∀ thing, causes thing → involves thing) : involves body ∧ involves object :=
  ⟨a4 body joint.1, a4 object joint.2⟩

theorem e2p17 (present excluded : Nat → Prop)
    (initial : present 0) (retain : ∀ time, present time → ¬ excluded (time+1) → present (time+1))
    (horizon : Nat) (clear : ∀ time, time ≤ horizon → ¬ excluded time) : present horizon := by
  induction horizon with
  | zero => exact initial
  | succ time ih =>
    exact retain time (ih fun prior le => clear prior (Nat.le_succ_of_le le)) (clear _ (Nat.le_refl _))

def Associated (experience : Nat → Thing → Prop) (first second : Thing) : Prop :=
  ∃ time, experience time first ∧ experience time second

theorem e2p18 (experience : Nat → Thing → Prop) (recalls : Thing → Prop)
    (reactivate : ∀ cue, recalls cue → ∀ time, experience time cue →
      ∀ other, experience time other → recalls other)
    {first second : Thing} (together : Associated experience first second)
    (cue : recalls first) : recalls second := by
  obtain ⟨time, one, two⟩ := together
  exact reactivate first cue time one second two

theorem association_alone :
    ∃ experience : Nat → Bool → Prop, ∃ recalls : Bool → Prop,
      Associated experience false true ∧ recalls false ∧ ¬ recalls true :=
  ⟨fun _ _ => True, fun cue => cue = false, ⟨0, trivial, trivial⟩, rfl, by decide⟩

def Mediated (knows : Thing → Prop) (trace : Event → Thing → Prop) (perceives : Event → Prop) : Prop :=
  ∀ thing, knows thing → ∃ event, perceives event ∧ trace event thing

theorem e2p19 (knows : Thing → Prop) (trace : Event → Thing → Prop) (body : Thing)
    (mediated : Mediated knows trace (fun event => mind.has (mind.represents event)))
    (bodily : ∀ event, trace event body → mind.occurs body event) (known : knows body) :
    ∃ event, mind.has (mind.represents event) ∧ mind.occurs body event := by
  obtain ⟨event, seen, aboutBody⟩ := mediated body known
  exact ⟨event, seen, bodily event aboutBody⟩

theorem e2p20 (ideaOf : Thing → Thing) (inGod : Thing → Prop) (body : Thing)
    (actual : inGod body) (closure : ∀ thing, inGod thing → inGod (ideaOf thing)) :
    inGod (ideaOf body) ∧ inGod (ideaOf (ideaOf body)) :=
  ⟨closure body actual, closure _ (closure body actual)⟩

theorem e2p21 (ideaOf : Thing → Thing) (united : Thing → Thing → Prop)
    (unionLaw : ∀ thing, united (ideaOf thing) thing) (body : Thing) :
    united (ideaOf body) body ∧ united (ideaOf (ideaOf body)) (ideaOf body) :=
  ⟨unionLaw body, unionLaw (ideaOf body)⟩

theorem e2p22 (tracks : Tracks mind) (reflect : Idea → Idea)
    (closure : ∀ idea, mind.has idea → mind.has (reflect idea))
    {body : Thing} (object : mind.object body) {event : Event} (occurs : mind.occurs body event) :
    mind.has (mind.represents event) ∧ mind.has (reflect (mind.represents event)) := by
  have first := tracks body object event occurs
  exact ⟨first, closure _ first⟩

theorem e2p23 (knowsSelf knowsBody : Prop) (perceived reflected : Event → Prop)
    (embodied : knowsSelf → knowsBody)
    (mediated : knowsBody → ∃ event, perceived event)
    (closure : ∀ event, perceived event → reflected event) :
    knowsSelf → ∃ event, reflected event := by
  intro known
  obtain ⟨event, seen⟩ := mediated (embodied known)
  exact ⟨event, closure event seen⟩

end Ethica.PartII
