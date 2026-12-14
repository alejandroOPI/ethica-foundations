import Ethica.Proofs.FirstThought

namespace Ethica.Proofs.II

open I

variable {X A W H Act : Type} {f : Frame X A W} {i : Ideas f}

/-- II.11. Multiple constitutive ideas are allowed. Read a singular
object as an actual mode whose presence has a gap in every calendar
that respects existence. This does not measure finite duration. -/
theorem byPriority (a : Activity i) (a1 : I.A1 f) (a4 : I.A4 f) (r : SubstanceReasons f) (a3 : A3 a)
    (wf : FirstThought.wellFounded a) (chain : FirstThought.transitive a)
    (pair : FirstThought.directed a)
    (gap : ∀ x, FirstThought.minimal a x → ∃ w, ¬ f.holds w x) :
    ∃ x, First a (i.idea x) ∧ (∀ y, First a y → y = i.idea x) ∧
      f.holds a.now x ∧ ¬ Substance f x ∧ (∃ s, ModeOf f x s) ∧
      ∀ {T : Type} [Nonempty T] (q : Scope f T),
        (∀ w t, q.present x w t → f.holds w x) → ModeWithGap q x := by
  obtain ⟨x,first,unique,live,mode⟩ := FirstThought.actual a a4 r a3 wf chain pair gap
  refine ⟨x,first,unique,live,mode,(a1 x).resolve_left mode,?_⟩
  intro T some q dated
  obtain ⟨t⟩ := some
  have low : FirstThought.minimal a x := by
    refine ⟨first.1,?_⟩
    intro y act before
    rcases first.2 _ act with eq | prior
    · rw [eq] at before
      exact a.asymmetric _ _ before before
    · exact a.asymmetric _ _ before prior
  obtain ⟨w,away⟩ := gap x low
  exact ⟨mode,fun all => away (dated _ _ (all w t))⟩

/-- The single-focus case satisfies all three order conditions.
Use the general theorem to recover the referent fixed by focus. -/
theorem focused (h : Ground f) (a : Activity i) (a3 : A3 a) {x : X}
    (focus : Focus a x) (transient : ∃ w, ¬ f.holds w x) :
    ∃ y, First a y ∧ (∀ z, First a z → z = y) ∧ y = i.idea x ∧
      f.holds a.now x ∧ ¬ Substance f x := by
  obtain ⟨r⟩ := h.reasons
  have no (u v) (hu : a.act (i.idea u)) (hv : a.act (i.idea v)) :
      ¬ a.before (i.idea u) (i.idea v) := by
    rw [focus _ hu,focus _ hv]
    exact fun before => a.asymmetric _ _ before before
  have wf : FirstThought.wellFounded a :=
    ⟨fun v => Acc.intro v fun u e => (no u v e.1 e.2.1 e.2.2).elim⟩
  have chain : FirstThought.transitive a :=
    fun u v _ hu hv _ _ earlier => (no u v hu hv earlier).elim
  have pair : FirstThought.directed a := fun u v hu hv =>
    ⟨u,hu,Or.inl rfl,Or.inl (congrArg i.idea ((focus _ hu).trans (focus _ hv).symm))⟩
  obtain ⟨z,first,unique,live,mode,_⟩ := byPriority a h.classification h.cognition r a3 wf chain pair
    (fun u low => (focus u low.1).symm ▸ transient)
  have eq := focus _ first.1
  subst z
  exact ⟨_,first,unique,rfl,live,mode⟩

/-- A report supplied by the observer. Localization and a missed
event for each rival are data here. The causal derivations of II.12
and II.13 are separate, in ObjectPerception. -/
structure Mind (i : Ideas f) extends Activity i where
  subject : X
  body : X
  event : X → X → Prop
  sees : X → Prop
  a3 : A3 toActivity
  focus : Focus toActivity subject
  transient : ∃ w, ¬ f.holds w subject
  localize : ∀ e, event subject e → f.holds now e → sees (i.idea e)
  occurrence : ∀ x e, event x e → f.holds now e
  discriminate : ∀ x, x ≠ body → ∃ e, event x e ∧ ¬ sees (i.idea e)
  extended : i.aspect body = i.extension

variable (m : Mind i)

def Mind.mind (m : Mind i) := i.idea m.subject

theorem embodiedIdea (h : Ground f) :
    ∃ x, First m.toActivity m.mind ∧ m.mind = i.idea x ∧ f.holds m.now x ∧
      ¬ Substance f x := by
  obtain ⟨y, first, _, eq, present, mode⟩ := focused h m.toActivity m.a3 m.focus m.transient
  subst y
  exact ⟨m.subject, first, rfl, present, mode⟩

theorem perceptionReport (h : Ground f) :
    ∀ e, m.event (i.object m.mind) e → m.sees (i.idea e) ∧
      ∃ g, Root f g ∧ f.inside (i.idea e) g := by
  obtain ⟨g, r⟩ := root h
  intro e occurs
  rw [Mind.mind, i.faithful] at occurs
  exact ⟨m.localize e occurs (m.occurrence _ _ occurs), g, r, (r.2 _).1⟩

theorem bodyReport (h : Ground f) :
    i.object m.mind = m.body ∧ i.aspect m.body = i.extension ∧
      f.holds m.now m.body ∧ ¬ Substance f m.body := by
  have eq : i.object m.mind = m.body := by
    apply Classical.byContradiction
    intro different
    obtain ⟨e, occurs, missed⟩ := m.discriminate _ different
    exact missed (perceptionReport m h e occurs).1
  obtain ⟨x, _, same, real, mode⟩ := embodiedIdea m h
  have ex := eq
  rw [same, i.faithful] at ex
  exact ⟨eq, m.extended, ex ▸ real, ex ▸ mode⟩

/-- The report model of II.14 counts a family present at a single
occasion. The dispositional reading varies the occasion. -/
theorem capacityReport (h : Ground f) {n : Nat} (events : Fin n → X)
    (varied : ∀ a b, events a = events b → a = b)
    (occur : ∀ a, m.event m.body (events a)) :
    ∃ ideas : Fin n → X, (∀ a, m.sees (ideas a)) ∧
      (∀ a, ideas a = i.idea (events a)) ∧ ∀ a b, ideas a = ideas b → a = b := by
  refine ⟨fun a => i.idea (events a), fun a => (perceptionReport m h _ ?_).1, fun _ => rfl, ?_⟩
  · rw [(bodyReport m h).1]
    exact occur a
  · intro a b same
    exact varied a b (by simpa only [i.faithful] using congrArg i.object same)

/-- An alternative to the construction in IdeaParts. This makes
preservation of a part relation an explicit assumption. -/
theorem givenComposition (h : Ground f) (part : X → X → Prop)
    (composition : ∀ x y, part x y → part (i.idea x) (i.idea y))
    {n : Nat} (many : 2 ≤ n) (pieces : Fin n → X)
    (parts : ∀ j, part (pieces j) m.body)
    (varied : ∀ a b, pieces a = pieces b → a = b) :
    2 ≤ n ∧ ∃ ideas : Fin n → X, (∀ a, part (ideas a) m.mind) ∧
      ∀ a b, ideas a = ideas b → a = b := by
  have eq : i.idea (i.object m.mind) = m.mind := congrArg i.idea (i.faithful _)
  rw [(bodyReport m h).1] at eq
  refine ⟨many, fun a => i.idea (pieces a), fun a => ?_, ?_⟩
  · exact eq ▸ composition _ _ (parts a)
  · exact fun a b same => varied a b (by simpa only [i.faithful] using congrArg i.object same)

/-- Axiom I after Lemma III. Read a cause as a contributing source.
The affected body and the other body both enter the explanation of
this affection. Neither input by itself need suffice to produce it. -/
def PhysicalAxiom (f : Frame X A W) (affects : X → X → X → Prop) :=
  ∀ body other event, affects body other event →
    ∀ x, x = body ∨ x = other → f.cause x event

/-- The idea of the event requires the source and includes all of
its conceptual content in the sense of I.2. -/
def IncludesNature (f : Frame X A W) (event source : X) :=
  f.needs event source ∧ ∀ c, Content f source c → Content f event c

/-- Inclusion of a concept uses only its place in the order of
requirements. A causal interpretation of that order is separate. -/
theorem natureOfNeed {x e} (need : f.needs e x) : IncludesNature f e x := by
  refine ⟨need,?_⟩
  rintro (y | a) hit
  · exact Involves.via need hit
  · obtain ⟨z,uses,attr⟩ := hit
    exact ⟨z,Involves.via need uses,attr⟩

theorem natureOfCause (a4 : A4 f) {x e} (cause : f.cause x e) :
    IncludesNature f e x :=
  natureOfNeed (a4 _ _ cause)

/-- II.16 concerns the content of the idea of any such modification.
A separate corollary below locates the idea in a particular mind. -/
theorem p16 (a4 : A4 f) {affects : X → X → X → Prop} (physical : PhysicalAxiom f affects)
    {body other e} (contact : affects body other e) :
    IncludesNature f e body ∧ IncludesNature f e other ∧
    ∀ representation : Ideas f,
      IdeaOrder f representation (representation.idea body) (representation.idea e) ∧
      IdeaOrder f representation (representation.idea other) (representation.idea e) := by
  have left := natureOfCause a4 (physical _ _ _ contact _ (.inl rfl))
  have right := natureOfCause a4 (physical _ _ _ contact _ (.inr rfl))
  refine ⟨left,right,fun representation => ?_⟩
  simp only [IdeaOrder, representation.faithful]
  exact ⟨left.1,right.1⟩

theorem perceivedAffection (h : Ground f) {e other : X} (occurs : m.event m.body e)
    (joint : f.cause m.body e ∧ f.cause other e) :
    m.sees (i.idea e) ∧ IdeaOrder f i (i.idea m.body) (i.idea e) ∧
      IdeaOrder f i (i.idea other) (i.idea e) := by
  have physical : PhysicalAxiom f (fun b o y => f.cause b y ∧ f.cause o y) := by
    rintro _ _ _ both _ (rfl | rfl)
    · exact both.1
    · exact both.2
  have included := p16 h.cognition physical joint
  rw [← (bodyReport m h).1] at occurs
  exact ⟨(perceptionReport m h _ occurs).1,included.2.2 i⟩

inductive Trace (stimulus excluded : Nat → X → Prop) : Nat → X → Prop
  | contact {n x} : stimulus n x → Trace stimulus excluded n x
  | retained {n x} : Trace stimulus excluded n x → ¬ excluded (n+1) x →
      Trace stimulus excluded (n+1) x

theorem retainTrace {stimulus excluded : Nat → X → Prop} {x : X} {start : Nat}
    (contact : stimulus start x) (length : Nat)
    (clear : ∀ j, j ≤ length → ¬ excluded (start+j) x) :
    Trace stimulus excluded (start+length) x := by
  induction length with
  | zero => exact .contact contact
  | succ n ih =>
    exact .retained (ih fun j le => clear j (Nat.le_succ_of_le le)) (clear _ (Nat.le_refl _))

/-- A positive presentation is a perceived affection involving x.
An exclusion defeats a simultaneous positive presentation. -/
def Presents (record : Nat → X → Prop) (n : Nat) (x : X) :=
  ∃ e, record n e ∧ m.sees (i.idea e) ∧ IdeaOrder f i (i.idea x) (i.idea e)

def Appears (record excluded : Nat → X → Prop) (now : Nat) (x : X) :=
  ∃ t, t ≤ now ∧ Presents m record t x ∧ ¬ excluded t x ∧
    ∀ u, t < u → u ≤ now → ¬ (Presents m record u x ∨ excluded u x)

theorem lastPresentation {record excluded : Nat → X → Prop} {x : X} {n : Nat} :
    Appears m record excluded (n+1) x ↔ ¬ excluded (n+1) x ∧
      (Presents m record (n+1) x ∨ Appears m record excluded n x) := by
  constructor
  · rintro ⟨t, le, yes, clear, last⟩
    rcases Nat.lt_or_eq_of_le le with earlier | same
    · exact ⟨fun no => last _ earlier (Nat.le_refl _) (Or.inr no),
        Or.inr ⟨t, Nat.le_of_lt_succ earlier, yes, clear,
          fun u lt bound => last u lt (Nat.le_succ_of_le bound)⟩⟩
    · subst t
      exact ⟨clear, Or.inl yes⟩
  · rintro ⟨clear, yes | ⟨t, le, yes, prior, last⟩⟩
    · exact ⟨_, Nat.le_refl _, yes, clear, fun _ lt bound => (Nat.not_lt_of_ge bound lt).elim⟩
    · by_cases more : Presents m record (n+1) x
      · exact ⟨_, Nat.le_refl _, more, clear, fun _ lt bound => (Nat.not_lt_of_ge bound lt).elim⟩
      refine ⟨t, Nat.le_succ_of_le le, yes, prior, ?_⟩
      intro u lt bound
      rcases Nat.lt_or_eq_of_le bound with early | eq
      · exact last u lt (Nat.le_of_lt_succ early)
      · subst u
        exact fun event => event.elim more clear

theorem appearanceReport (h : Ground f) {record excluded : Nat → X → Prop} {x e : X} {start : Nat}
    (entry : record start e) (event : m.event m.body e)
    (joint : f.cause m.body e ∧ f.cause x e) (length : Nat)
    (clear : ∀ j, j ≤ length → ¬ excluded (start+j) x) :
    (∀ j, j ≤ length → Appears m record excluded (start+j) x) ∧
    (excluded (start+length+1) x → ¬ Appears m record excluded (start+length+1) x) := by
  obtain ⟨seen, _, related⟩ := perceivedAffection m h event joint
  refine ⟨?_, fun no still => (lastPresentation m).mp still |>.1 no⟩
  intro j bound
  induction j with
  | zero =>
    exact ⟨start, Nat.le_refl _, ⟨e, entry, seen, related⟩, clear 0 bound,
      fun _ lt le => (Nat.not_lt_of_ge le lt).elim⟩
  | succ n ih =>
    exact (lastPresentation m).mpr ⟨clear _ bound, Or.inr (ih (Nat.le_of_succ_le bound))⟩

def Accepted (record excluded : Nat → X → Prop) (n : Nat) (x : X) :=
  Presents m record n x ∧ ¬ excluded n x

theorem appearanceTrace (record excluded : Nat → X → Prop) (now : Nat) (x : X) :
    Appears m record excluded now x ↔ Trace (Accepted m record excluded) excluded now x := by
  constructor
  · intro appeared
    induction now with
    | zero =>
      obtain ⟨t, le, yes, no, _⟩ := appeared
      have eq := Nat.eq_zero_of_le_zero le
      subst t
      exact .contact ⟨yes, no⟩
    | succ n ih =>
      obtain ⟨clear, yes | earlier⟩ := (lastPresentation m).mp appeared
      · exact .contact ⟨yes, clear⟩
      · exact .retained (ih earlier) clear
  · intro trace
    induction trace with
    | contact pair =>
      exact ⟨_, Nat.le_refl _, pair.1, pair.2, fun _ lt le => (Nat.not_lt_of_ge le lt).elim⟩
    | retained _ clear ih => exact (lastPresentation m).mpr ⟨clear, Or.inr ih⟩

def Stored (stimulus : Nat → X → Prop) (cue other : X) : Nat → Prop
  | 0 => False
  | n+1 => Stored stimulus cue other n ∨ (stimulus n cue ∧ stimulus n other)

def Recalled (stimulus excluded : Nat → X → Prop) (now : Nat) (x : X) :=
  ∃ cue, Trace stimulus excluded now cue ∧ Stored stimulus cue x now

theorem memoryReport {stimulus excluded : Nat → X → Prop} {cue other : X} {t now : Nat}
    (past : t < now) (together : stimulus t cue ∧ stimulus t other)
    (recurs : Trace stimulus excluded now cue) :
    Recalled stimulus excluded now other := by
  refine ⟨cue, recurs, ?_⟩
  clear recurs
  induction now with
  | zero => exact (Nat.not_lt_zero _ past).elim
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ past) with earlier | same
    · exact Or.inl (ih earlier)
    · exact Or.inr (same ▸ together)

theorem appearanceRecall {record excluded : Nat → X → Prop} {cue other : X} {t now : Nat}
    (past : t < now) (together : Accepted m record excluded t cue ∧ Accepted m record excluded t other)
    (recurs : Appears m record excluded now cue) :
    Recalled (Accepted m record excluded) excluded now other :=
  memoryReport past together ((appearanceTrace m _ _ _ _).mp recurs)

theorem sharedRootReport (h : Ground f) (p : Production f) (o : Order f H Act) (real : Realizes p o) :
    ∃ g, Root f g ∧ f.inside (i.idea m.body) g ∧ f.inside (i.idea m.mind) g ∧
      ∀ w, Actual o w (i.idea m.body) ∧ Actual o w (i.idea m.mind) := by
  obtain ⟨g, r, _, all⟩ := ideasInOrder h p o real i
  exact ⟨g, r, (all _).1, (all _).1, fun w => ⟨(all _).2.2 w, (all _).2.2 w⟩⟩

end Ethica.Proofs.II
