import Ethica.Proofs.Body
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II

open I

variable {X A W S : Type} {f : Frame X A W} {i : Ideas f} {m : Mind i}

/-- Situations are tests of information, not alternative laws of nature.
The observer may carry information in addition to the reports of events. -/
structure Experience (m : Mind i) (S : Type) where
  here : S
  live : S → X → Prop
  occurs : S → X → Prop
  signal : S → X → Prop
  actual : ∀ e, occurs here e ↔ m.event m.body e
  own : ∀ e, m.event m.body e → f.cause m.body e
  source : ∀ s e x, occurs s e → f.cause x e → live s x
  report : ∀ s e, signal s (i.idea e) ↔ occurs s e

variable (d : Experience m S)

def KnowsFrom (observe : S → X → Prop) (here : S) (fact : S → Prop) :=
  PartII.Knows (fun s t => observe s = observe t) fact here

def Perceives (x : X) := KnowsFrom d.signal d.here (fun t => d.live t x)

def Supervenes := ∀ s t, d.occurs s = d.occurs t → d.signal s = d.signal t

def Removable (x : X) :=
  ∀ s, ∃ t, ¬ d.live t x ∧ ∀ e, d.occurs t e ↔ d.occurs s e ∧ ¬ f.cause x e

def Evidence (x : X) (e : X) :=
  m.event m.body e ∧ f.cause x e ∧ m.sees (i.idea e) ∧ d.signal d.here (i.idea e) ∧
    IdeaOrder f i (i.idea x) (i.idea e)

theorem mediation (h : Ground f) (locality : Supervenes d) {x : X}
    (remove : Removable d x) : Perceives d x ↔ ∃ e, Evidence d x e := by
  constructor
  · intro knows
    obtain ⟨t, absent, law⟩ := remove d.here
    have diff : d.occurs d.here ≠ d.occurs t := fun same =>
      absent (knows t (locality _ _ same))
    apply Classical.byContradiction
    intro none
    apply diff
    funext e
    apply propext
    rw [law]
    refine ⟨fun yes => ⟨yes, fun cause => ?_⟩, And.left⟩
    have event := (d.actual e).mp yes
    obtain ⟨seen, _, order⟩ := perceivedAffection m h event ⟨d.own _ event, cause⟩
    exact none ⟨e, event, cause, seen, (d.report _ _).mpr yes, order⟩
  · rintro ⟨e, _, cause, _, reported, _⟩ t same
    rw [same] at reported
    exact d.source _ _ _ ((d.report _ _).mp reported) cause

theorem mediationReport (h : Ground f) (locality : Supervenes d) (remove : Removable d m.body) :
    (Perceives d m.body ↔ ∃ e, Evidence d m.body e) ∧
    (∀ trait : S → Prop, (∀ s, trait s → d.live s m.body) →
      KnowsFrom d.signal d.here trait → ∃ e, Evidence d m.body e) ∧
    ∀ trait : S → Prop, KnowsFrom d.signal d.here trait → (∃ t, ¬ trait t) →
      ∃ e t, d.occurs d.here e ≠ d.occurs t e ∧ ¬ trait t := by
  have physical := mediation d h locality remove
  refine ⟨physical, fun _ entails known =>
    physical.mp (fun t same => entails t (known t same)), ?_⟩
  rintro trait known ⟨t, no⟩
  apply Classical.byContradiction
  intro missing
  apply no
  apply known t
  apply locality
  funext e
  exact Classical.byContradiction fun ne => missing ⟨e, t, ne, no⟩

theorem externalReport (h : Ground f) (locality : Supervenes d) {x : X}
    (remove : Removable d x) :
    (Perceives d x ↔ ∃ e, Evidence d x e) ∧
    ((∀ e, m.event m.body e → ¬ f.cause x e) ↔ ¬ Perceives d x) := by
  have result := mediation d h locality remove
  refine ⟨result, fun no known => ?_, fun unknown e event cause => ?_⟩
  · obtain ⟨e, occurs, cause, _⟩ := result.mp known
    exact no e occurs cause
  · obtain ⟨seen, _, order⟩ := perceivedAffection m h event ⟨d.own _ event, cause⟩
    exact unknown (result.mpr ⟨e, event, cause, seen,
      (d.report _ _).mpr ((d.actual e).mpr event), order⟩)

/-- A live object has a live canonical representation. Every live
canonical representation agrees with an actual object in the test. -/
structure Correspondence : Prop where
  complete : ∀ s x, d.live s x → ∃ y, d.live s y ∧ i.object y = x ∧ i.idea (i.object y) = y
  correct : ∀ s x, d.live s (i.idea x) → d.live s x

def United (idea object : X) :=
  i.object idea = object ∧ i.idea object = idea ∧ ∀ s, d.live s idea ↔ d.live s object

theorem unionOf (c : Correspondence d) (x : X) : United d (i.idea x) x := by
  refine ⟨i.faithful x, rfl, fun s => ⟨c.correct s x, ?_⟩⟩
  intro present
  obtain ⟨y, active, eq, canon⟩ := c.complete s x present
  rw [eq] at canon
  rwa [canon]

/-- II.21 argues from being the object of the idea. The same
relation applies twice, without varying the presence of either term. -/
def Represents (i : Ideas f) (idea object : X) :=
  i.object idea = object ∧ i.idea object = idea

theorem unionReport (m : Mind i) (h : Ground f) :
    Represents i m.mind m.body ∧ Represents i (i.idea m.mind) m.mind := by
  have body := (bodyReport m h).1
  refine ⟨⟨body, ?_⟩, i.faithful _, rfl⟩
  rw [← body, Mind.mind, i.faithful]

/-- Identity of the two names in this coding would force a body
under extension to have thought as its attribute. -/
theorem distinctNames (m : Mind i) (h : Ground f) : i.idea m.mind ≠ m.mind := by
  intro eq
  have body := (unionReport m h).1.2
  have same : m.mind = m.body := by
    rw [← (unionReport m h).2.1, eq, (unionReport m h).1.1]
  exact i.distinct ((i.thinking _).symm.trans
    ((congrArg i.aspect (body.trans same)).trans m.extended))

theorem unitedPresence (h : Ground f) (c : Correspondence d) :
    United d m.mind m.body ∧ United d (i.idea m.mind) m.mind := by
  have pair := unionReport m h
  exact ⟨pair.1.2 ▸ unionOf d c m.body, unionOf d c m.mind⟩

/-- II.21 scholium. Re-present the form of each idea. No fresh
observation of its external object enters the report. -/
def rePresent (i : Ideas f) (view : X → Prop) (z : X) :=
  ∃ y, view y ∧ i.idea y = z

def Reflection (s : S) := rePresent i (d.signal s)

theorem recoverForm (i : Ideas f) (view : X → Prop) (y : X) :
    rePresent i view (i.idea y) ↔ view y := by
  refine ⟨?_, fun yes => ⟨y,yes,rfl⟩⟩
  rintro ⟨z,seen,eq⟩
  have same : z = y := by simpa only [i.faithful] using congrArg i.object eq
  rwa [← same]

def repeatForm (i : Ideas f) (view : X → Prop) : Nat → X → Prop
  | 0 => view
  | n+1 => rePresent i (repeatForm i view n)

theorem sameForm (i : Ideas f) (u v : X → Prop) (n : Nat) :
    repeatForm i u n = repeatForm i v n ↔ u = v := by
  induction n with
  | zero => exact Iff.rfl
  | succ k ih =>
    refine ⟨fun same => ih.mp ?_, fun eq => by rw [eq]⟩
    funext y
    apply propext
    rw [← recoverForm i (repeatForm i u k) y, ← recoverForm i (repeatForm i v k) y]
    exact iff_of_eq (congrFun same _)

theorem reflectionIff (s t : S) : Reflection d s = Reflection d t ↔ d.signal s = d.signal t :=
  sameForm i _ _ 1

theorem reflectionReport (h : Ground f) {e : X} (event : m.event m.body e) :
    m.sees (i.idea e) ∧ d.signal d.here (i.idea e) ∧
      Reflection d d.here (i.idea (i.idea e)) := by
  have seen := (perceptionReport m h e (by rwa [(unionReport m h).1.1])).1
  have direct := (d.report _ _).mpr ((d.actual e).mpr event)
  exact ⟨seen, direct, (recoverForm i _ _).mpr direct⟩

def SelfKnowledge := KnowsFrom (Reflection d) d.here (fun s => d.live s m.mind)

theorem selfReport (h : Ground f) (c : Correspondence d) (locality : Supervenes d)
    (remove : Removable d m.body) :
    SelfKnowledge d ↔ ∃ e, Evidence d m.body e ∧ Reflection d d.here (i.idea (i.idea e)) := by
  have united := (unitedPresence d h c).1.2.2
  constructor
  · intro knows
    have body : Perceives d m.body := by
      intro t same
      exact (united t).mp (knows t ((reflectionIff d _ _).mpr same))
    obtain ⟨e, ev⟩ := (mediationReport d h locality remove).1.mp body
    exact ⟨e, ev, (reflectionReport d h ev.1).2.2⟩
  · rintro ⟨e, ev, reflected⟩ t same
    rw [same] at reflected
    have seen := (recoverForm i _ _).mp reflected
    exact (united t).mpr (d.source _ _ _ ((d.report t e).mp seen) ev.2.1)

theorem knowledgeOfSelf (h : Ground f) (c : Correspondence d) (locality : Supervenes d)
    (remove : Removable d m.body) {trait : S → Prop} (entails : ∀ s, trait s → d.live s m.mind)
    (known : KnowsFrom (Reflection d) d.here trait) :
    ∃ e, Evidence d m.body e ∧ Reflection d d.here (i.idea (i.idea e)) :=
  (selfReport d h c locality remove).mp (fun t same => entails t (known t same))

end Ethica.Proofs.II
