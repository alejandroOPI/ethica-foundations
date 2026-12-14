import Ethica.Proofs.StrivingAwareness
import Ethica.Proofs.AffirmPower

namespace Ethica.Proofs.III

open PartIII

variable {T O V U X A W H S Rule Move N : Type}

/-- The local power of discrimination is the collection of questions
settled affirmatively by the available evidence. -/
def knows (view : T → O) (s : T) (q : T → Prop) :=
  ∀ t, view s = view t → q t

def learned (old : T → V) (view : T → O) (s : T) (q : T → Prop) :=
  knows view s q ∧ ¬ knows old s q

def growth (old : T → V) (view : T → O) (s : T) :=
  (∀ q, knows old s q → knows view s q) ∧ ∃ q, learned old view s q

def moreLearned (old : T → V) (view : T → O) (fine : T → U) (s : T) :=
  (∀ q, learned old view s q → learned old fine s q) ∧
    ∃ q, learned old fine s q ∧ ¬ learned old view s q

theorem preserves {old : T → V} {view : T → O} (keeps : PartII.Determines view old)
    (s : T) (q : T → Prop) (earlier : knows old s q) : knows view s q :=
  fun t same => earlier t (keeps _ _ same)

theorem sharper {old : T → V} {view : T → O} {fine : T → U}
    (keeps : PartII.Determines view old) (extra : PartII.Determines fine view)
    {s : T} (split : ∃ t, view s = view t ∧ fine s ≠ fine t) :
    moreLearned old view fine s := by
  obtain ⟨t, same, diff⟩ := split
  refine ⟨fun q yes => ⟨preserves extra s q yes.1,yes.2⟩, fun u => fine s = fine u,
    ⟨fun _ => id,fun prior => diff (prior t (keeps _ _ same))⟩, ?_⟩
  exact fun yes => diff (yes.1 t same)

theorem growthDetermined {old : T → V} {view : T → O}
    (keeps : PartII.Determines view old) : PartII.Determines view (growth old view) := by
  intro s t same
  have prior := keeps s t same
  apply propext
  unfold growth learned knows
  rw [same, prior]

/-- A fact has an active judgment at s when it is true there, an
adequate interpretation affirms it, and the judgment withstands
every finite level of reflection. -/
def judged (view : T → O) (s : T) (fact : T → Prop) :=
  fact s ∧ ∃ j : II.Judgment T O Prop, j.signal = view ∧ j.reality = fact ∧
    Active j ∧ j.interpret (view s) ∧ ∀ n, II.Reflects j n s

theorem judgedIff (view : T → O) (s : T) (fact : T → Prop) :
    judged view s fact ↔ fact s ∧ PartII.Determines view fact := by
  constructor
  · rintro ⟨yes, j, signal, reality, active, _⟩
    refine ⟨yes, ?_⟩
    rw [← signal, ← reality]
    exact (reportIff j).1.mp active
  · rintro ⟨yes, certain⟩
    let read := fun o => ∃ t, view t = o ∧ fact t
    have correct (u) : read (view u) = fact u := by
      apply propext
      exact ⟨fun ⟨t, same, trueAt⟩ => (certain t u same) ▸ trueAt,fun h => ⟨u,rfl,h⟩⟩
    let j : II.Judgment T O Prop :=
      ⟨view, fact, read, fun t => ⟨t,rfl,correct t⟩⟩
    exact ⟨yes,j,rfl,rfl,(fromReport j).1 certain,⟨s,rfl,yes⟩,
      ((II.certaintyReport j s).mp (certain s)).1⟩

/-- Active authorship of the transition also requires that its
result still supports a judgment of the earlier evidence. This is a
stronger reading than being able to judge that a change has occurred. -/
def activeAffect (old : T → V) (view : T → O) (s : T) (fact : T → Prop) :=
  judged view s fact ∧ ∃ j : II.Judgment T O V, j.signal = view ∧ j.reality = old ∧ Active j

theorem activeAffectIff (old : T → V) (view : T → O) (s : T) (fact : T → Prop) :
    activeAffect old view s fact ↔ judged view s fact ∧ PartII.Determines view old := by
  classical
  constructor
  · rintro ⟨yes,j,signal,reality,act⟩
    refine ⟨yes,?_⟩
    rw [← signal, ← reality]
    exact (reportIff j).1.mp act
  · rintro ⟨yes,keeps⟩
    let read := fun o => if h : ∃ t, view t = o then old (Classical.choose h) else old s
    have correct (u) : read (view u) = old u := by
      have h : ∃ t, view t = view u := ⟨u,rfl⟩
      simpa only [read, dite_eq_left h] using keeps _ _ (Classical.choose_spec h)
    let j : II.Judgment T O V := ⟨view, old, read, fun t => ⟨t,rfl,correct t⟩⟩
    exact ⟨yes,j,rfl,rfl,(fromReport j).1 keeps⟩

variable {world : World X} {f : I.Frame X A W} {p : I.Production f}
  {o : I.Order f H Rule} {l : Life world S Move} {i : II.Ideas f} {m : II.Mind i}
  (e : II.Experience m T)

theorem reflectedEvent (a : X) : PartII.Determines (II.Reflection e) (fun t => e.occurs t a) := by
  intro s t eq
  change e.occurs s a = e.occurs t a
  rw [← e.report, ← e.report, (II.reflectionIff e s t).mp eq]

theorem growthIff {old : T → V} {view : T → O}
    (keeps : PartII.Determines view old) (s : T) :
    growth old view s ↔ ∃ t, old s = old t ∧ view s ≠ view t := by
  constructor
  · rintro ⟨_,q,knowsNow,new⟩
    exact Classical.byContradiction fun none => new fun t same =>
      knowsNow t (Classical.byContradiction fun diff => none ⟨t,same,diff⟩)
  · rintro ⟨t,same,diff⟩
    exact ⟨preserves keeps s,fun u => view s = view u,fun _ => id,
      fun prior => diff (prior t same)⟩

theorem sharperIff {old : T → V} {view : T → O} {fine : T → U}
    (keeps : PartII.Determines view old) (extra : PartII.Determines fine view) (s : T) :
    moreLearned old view fine s ↔ ∃ t, view s = view t ∧ fine s ≠ fine t := by
  refine ⟨?_,sharper keeps extra⟩
  rintro ⟨_,q,⟨settled,prior⟩,miss⟩
  exact (growthIff extra s).mp ⟨preserves extra s,q,settled,fun yes => miss ⟨yes,prior⟩⟩

/-- III.53. Once the subject contemplates itself, distinguish
the evidence for that contemplation from the change in power.
An old alternative must differ in some bodily affection. This
includes the case where the difference is a newly known absence. -/
theorem reflectiveGain (h : I.Ground f) (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) (old : T → V)
    (keeps : PartII.Determines (II.Reflection e) old) (self : II.SelfKnowledge e) :
    (∃ a, II.Evidence e m.body a ∧ II.Reflection e e.here (i.idea (i.idea a))) ∧
    (growth old (II.Reflection e) e.here ↔
      ∃ t a, old e.here = old t ∧ e.occurs e.here a ≠ e.occurs t a) ∧
    (∀ a, m.event m.body a →
      (learned old (II.Reflection e) e.here (fun t => e.occurs t a) ↔
        ∃ t, old e.here = old t ∧ ¬ e.occurs t a)) ∧
    (¬ knows old e.here (fun t => e.live t m.mind) →
      growth old (II.Reflection e) e.here ∧
      ∀ ability : T → Prop, (∀ t, ability t → e.live t m.mind) →
        knows (II.Reflection e) e.here ability → learned old (II.Reflection e) e.here ability) ∧
    ∀ fine : T → U, PartII.Determines fine (II.Reflection e) →
      (moreLearned old (II.Reflection e) fine e.here ↔
        ∃ t, II.Reflection e e.here = II.Reflection e t ∧ fine e.here ≠ fine t) := by
  refine ⟨(II.selfReport e h c locality remove).mp self,?_,?_,?_,fun _ extra => sharperIff keeps extra _⟩
  · rw [growthIff keeps]
    constructor
    · rintro ⟨t,same,diff⟩
      apply Classical.byContradiction
      intro no
      exact diff ((II.reflectionIff e _ _).mpr (locality _ _ (funext fun a =>
        Classical.byContradiction fun ne => no ⟨t,a,same,ne⟩)))
    · rintro ⟨t,a,same,ne⟩
      exact ⟨t,same,fun eq => ne (reflectedEvent e a _ _ eq)⟩
  · intro a actual
    have yes : knows (II.Reflection e) e.here (fun t => e.occurs t a) :=
      fun t eq => Eq.mp (reflectedEvent e a _ t eq) ((e.actual _).mpr actual)
    refine ⟨fun learn => Classical.byContradiction fun no => learn.2 fun t same =>
      Classical.byContradiction fun miss => no ⟨t,same,miss⟩,?_⟩
    rintro ⟨t,same,missing⟩
    exact ⟨yes,fun known => missing (known t same)⟩
  · intro unsure
    exact ⟨⟨preserves keeps _,fun t => e.live t m.mind,self,unsure⟩,
      fun _ implies now => ⟨now,fun earlier => unsure fun t eq => implies t (earlier t eq)⟩⟩

/-- Specialization used when awareness of the subject itself is new. -/
theorem firstReflection (h : I.Ground f) (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) (old : T → V)
    (keeps : PartII.Determines (II.Reflection e) old)
    (unsettled : ¬ knows old e.here (fun t => e.live t m.mind))
    (ability : T → Prop) (embodied : ∀ t, ability t → e.live t m.mind)
    (known : knows (II.Reflection e) e.here ability) :
    (∃ a, II.Evidence e m.body a ∧ II.Reflection e e.here (i.idea (i.idea a))) ∧
    growth old (II.Reflection e) e.here ∧
    learned old (II.Reflection e) e.here ability ∧
    ∀ fine : T → U, PartII.Determines fine (II.Reflection e) →
      (∃ t, II.Reflection e e.here = II.Reflection e t ∧ fine e.here ≠ fine t) →
      moreLearned old (II.Reflection e) fine e.here := by
  have self : II.SelfKnowledge e := fun t same => embodied t (known t same)
  obtain ⟨evidence,_,_,first,finer⟩ := reflectiveGain (U := U) e h c locality remove old keeps self
  exact ⟨evidence,(first unsettled).1,(first unsettled).2 ability embodied known,
    fun fine extra => (finer fine extra).mpr⟩

def blank (_ : T) : Unit := ()

theorem learnedDetermined {old : T → V} {view : T → O}
    (keeps : PartII.Determines view old) (fact : T → Prop) :
    PartII.Determines view (fun t => learned old view t fact) := by
  intro s t same
  change learned old view s fact = learned old view t fact
  unfold learned knows
  rw [same, keeps _ _ same]

variable (d : Dynamics l o N) (state : T → S)

/-- Desire attached to this affection is the ongoing exercise of the
subject's striving in the conditions where the affection occurs. -/
def prompted (a : X) (t : T) :=
  e.occurs t a ∧ Continues d m.mind (d.essence m.mind) (state t)

def contemplativeJoy (old : T → V) (t : T) :=
  growth old (II.Reflection e) t ∧ learned old (II.Reflection e) t
    (fun s => Continues d m.mind (d.essence m.mind) (state s))

theorem activeReflection (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) {a : X} (event : m.event m.body a) :
    ∀ old : T → V, PartII.Determines (II.Reflection e) old →
    (∃ t, old e.here = old t ∧ ¬ e.live t m.body) →
    let view := II.Reflection e
    (∃ t, ¬ contemplativeJoy e d state old t ∧ ¬ prompted e d state a t) ∧
    activeAffect old view e.here (contemplativeJoy e d state old) ∧
    Recognizes d e state view (d.essence m.mind) ∧
    activeAffect old view e.here (prompted e d state a) := by
  intro old keeps indistinct view
  have direct := (e.actual a).mpr event
  have known := ((judgedIff view e.here _).mpr ⟨direct, reflectedEvent e a⟩)
  obtain ⟨j, signal, _, _, _, _⟩ := known.2
  have strive : Recognizes d e state view (d.essence m.mind) := by
    rw [← signal]
    exact ((awarenessMoves d e state b live c locality remove ⟨a,event⟩ j signal).2.2.1 _).mpr rfl
  have embodied (u) (continues : Continues d m.mind (d.essence m.mind) (state u)) :=
    (live u).mpr ((continuesProfile d b _ _ _).mp continues).1
  have union := (II.unitedPresence e b.ground c).1.2.2
  obtain ⟨t, sameAsBefore, missing⟩ := indistinct
  have absent : ¬ e.occurs t a := fun yes => missing (e.source t a _ yes (e.own a event))
  have prior : ¬ knows old e.here (fun u => e.live u m.mind) :=
    fun seen => missing ((union t).mp (seen t sameAsBefore))
  have absentPower : ¬ Continues d m.mind (d.essence m.mind) (state t) :=
    fun yes => missing ((union t).mp ((live t).mpr ((continuesProfile d b _ _ _).mp yes).1))
  have progress := (firstReflection (U := T) e b.ground c locality remove old keeps prior _ embodied strive).2
  have joy : contemplativeJoy e d state old e.here := ⟨progress.1,progress.2.1⟩
  have disposition (u) : prompted e d state a u ↔ e.occurs u a := by
    refine ⟨And.left, fun yes => ⟨yes,(continuesProfile d b _ _ _).mpr ?_⟩⟩
    exact ⟨(live u).mp ((union u).mpr (e.source u a _ yes (e.own a event))),rfl⟩
  have decided : PartII.Determines view (contemplativeJoy e d state old) := by
    intro u v same
    unfold contemplativeJoy
    rw [growthDetermined keeps u v same]
    exact congrArg (And _) (learnedDetermined keeps _ u v same)
  refine ⟨⟨t,fun yes => absentPower (yes.2.1 t rfl),fun yes => absent yes.1⟩,
    (activeAffectIff _ _ _ _).mpr ⟨(judgedIff _ _ _).mpr ⟨joy,decided⟩,keeps⟩, strive,
    (activeAffectIff _ _ _ _).mpr ⟨(judgedIff _ _ _).mpr ⟨(disposition _).mpr direct, ?_⟩,
      keeps⟩⟩
  intro u v same
  exact propext ((disposition u).trans
    ((iff_of_eq (reflectedEvent e a u v same)).trans (disposition v).symm))

/-- With no prior information the removal test supplies an alternative
that the new evidence will exclude. No active affect is a premise. -/
theorem reflectiveAction (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) {a : X} (event : m.event m.body a) :
    let view := II.Reflection e
    (∃ t, ¬ contemplativeJoy e d state blank t ∧ ¬ prompted e d state a t) ∧
    activeAffect blank view e.here (contemplativeJoy e d state blank) ∧
    Recognizes d e state view (d.essence m.mind) ∧
    activeAffect blank view e.here (prompted e d state a) := by
  obtain ⟨t, absent, _⟩ := remove e.here
  exact activeReflection e d state b live c locality remove event blank
    (fun _ _ _ => rfl) ⟨t,rfl,absent⟩

/-- III.55. The failed goal can be an indirect consequence of an
effort, even with denials. Restrict prior support to relevant acts.
A strict loss in the order of discrimination requires and suffices
that no new distinction has been gained at this very situation. -/
theorem lostDistinction (b : Embodiment l o p) (x : X) {u v : Image Move}
    (effort : Motivated d x v) (implies : v.entails u)
    (old : T → V) (view : T → O) (s : T) (task : Move → T → Prop)
    (previous : ∀ a, AffirmPower.mentions a u → repertoire d (d.essence x) a →
      knows old s (task a))
    (blocked : ¬ u.holds (fun a => knows view s (task a))) :
    (∃ a, repertoire d (d.essence x) a ∧ AffirmPower.mentions a u ∧
      knows old s (task a) ∧ ¬ knows view s (task a)) ∧
    (growth view old s ↔ ∀ t, old s = old t → view s = view t) := by
  obtain ⟨c,a,act,used,missing⟩ :=
    AffirmPower.obstruction d b x effort implies (fun a => knows view s (task a)) blocked
  have actual : repertoire d (d.essence x) a := ⟨c,(contribution d b x c a).mp act⟩
  have was := previous _ used actual
  exact ⟨⟨a,actual,used,was,missing⟩,
    fun loss => loss.1 (fun t => view s = view t) (fun _ => id),
    fun localOnly => ⟨fun _ prior t same => prior t (localOnly _ same),task a,was,missing⟩⟩

/-- The relevant judgment is whether the earlier information can
be reconstructed from the resulting state. An adequate retention
judgment rules out losing a previously settled question. -/
theorem activeJudgment (old : T → V) (view : T → O) (s : T) (fact : T → Prop) (family : Family)
    (pain : family = .pain → fact s → growth view old s)
    (active : activeAffect old view s fact) : family = .joy ∨ family = .desire := by
  obtain ⟨current, keeps⟩ := (activeAffectIff _ _ _ _).mp active
  cases family with
  | joy => exact Or.inl rfl
  | desire => exact Or.inr rfl
  | pain =>
    obtain ⟨q,prior,lost⟩ := (pain rfl current.1).2
    exact (lost (preserves keeps s q prior)).elim

end Ethica.Proofs.III
