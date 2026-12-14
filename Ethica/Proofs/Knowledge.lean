import Ethica.Proofs.Duration
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II

open I PartII

local notation "Determines" => PartII.Determines

structure Encounter (B P : Type) where
  body : B
  other : B
  part : P
  duration : Nat
  externalDuration : Nat

variable {B P O V S X A W Act H Point : Type} {f : Frame X A W}

def Signal (mix : B → B → O) (s : Encounter B P) := mix s.body s.other

structure Channel (B P O : Type) where
  mix : B → B → O
  left : B
  right : B
  different : left ≠ right
  symmetric : ∀ x y, mix x y = mix y x
  seed : P

variable (c : Channel B P O)

def initial := Encounter.mk c.left c.right c.seed 1 1
def reversed := Encounter.mk c.right c.left c.seed 1 1
def observe := Signal (P := P) c.mix

theorem partReport {other : P} (ne : c.seed ≠ other) :
    ¬ Determines (observe c) Encounter.part :=
  indistinguishable _ _ (first := initial c) (second := {initial c with part := other}) rfl ne

theorem otherReport : ¬ Determines (observe c) Encounter.other :=
  indistinguishable _ _ (first := initial c) (second := reversed c)
    (c.symmetric _ _) c.different.symm

theorem participantReport : ¬ Determines (observe c) Encounter.body ∧
    ∀ s : Encounter B P, s.body ≠ s.other → ∃ t, observe c s = observe c t ∧ s.body ≠ t.body := by
  refine ⟨indistinguishable _ _ (first := initial c) (second := reversed c)
    (c.symmetric _ _) c.different, fun s ne => ?_⟩
  exact ⟨{s with body := s.other, other := s.body}, c.symmetric _ _, ne⟩

theorem pairReport : ¬ Determines (observe c) (fun s => (s.body, s.other)) :=
  fun clear => otherReport c (fun _ _ same => congrArg Prod.snd (clear _ _ same))

theorem reflectedBody (reflect : O → V) :
    ¬ Determines (fun s => reflect (observe c s)) Encounter.body :=
  fun clear => (participantReport c).1 (fun _ _ same => clear _ _ (congrArg reflect same))

theorem mindReport {i : Ideas f} (h : Ground f) (m : Encounter B P → Mind i)
    (identify : X → B) (tracks : ∀ s, identify (m s).body = s.body) (reflect : O → V) :
    ¬ Determines (fun s => reflect (observe c s)) (fun s => (m s).mind) ∧
    ∀ s : Encounter B P, s.body ≠ s.other → ∃ t, reflect (observe c s) = reflect (observe c t) ∧
      (m s).mind ≠ (m t).mind := by
  have recover (s) : identify (i.object (m s).mind) = s.body := by
    rw [(bodyReport (m s) h).1, tracks]
  have same (s t) (eq : (m s).mind = (m t).mind) : s.body = t.body := by
    rw [← recover s, ← recover t, eq]
  refine ⟨fun clear => reflectedBody c reflect (fun s t eq => same s t (clear s t eq)), ?_⟩
  intro s external
  obtain ⟨t, eq, ne⟩ := (participantReport c).2 s external
  exact ⟨t, congrArg reflect eq, fun equal => ne (same s t equal)⟩

theorem freeDuration : ¬ Determines (observe c) Encounter.duration :=
  indistinguishable _ _ (first := initial c) (second := {initial c with duration := 2})
    rfl (by change 1 ≠ 2; decide)

theorem freeExternalDuration : ¬ Determines (observe c) Encounter.externalDuration :=
  indistinguishable _ _ (first := initial c) (second := {initial c with externalDuration := 2})
    rfl (by change 1 ≠ 2; decide)

structure Judgment (S O V : Type) where
  signal : S → O
  reality : S → V
  interpret : O → V
  supported : ∀ s, ∃ t, signal s = signal t ∧ interpret (signal s) = reality t

variable (j : Judgment S O V)

def Accurate (s : S) := j.interpret (j.signal s) = j.reality s
def Adequate := Determines j.signal j.reality

theorem canonicalAgreement (i : Ideas f) (h : Ground f) :
    ∃ g, Root f g ∧ ∀ x, f.inside (i.idea x) g ∧ i.object (i.idea x) = x := by
  obtain ⟨g, r⟩ := root h
  exact ⟨g, r, fun x => ⟨(r.2 _).1, i.faithful x⟩⟩

/-- The intended object x is specified separately from the object's
decoding. An idea and x agree on which causes lead to them. -/
def ParallelContent (i : Ideas f) (y x : X) :=
  ∀ z, Path (IdeaOrder f i) (i.idea z) y ↔ Path f.cause z x

theorem decodedPast {targets : X → Prop} (i : Ideas f) (h : Ground f)
    (ok : FiniteAnalysis f targets) (y : X) (mem : targets (i.object y)) :
    ParallelContent i y (i.object y) := by
  intro z
  rw [byAnalysis h.cognition i ok z _ mem]
  have replace {u v w : X} (path : Path (IdeaOrder f i) u v) (eq : i.object v = i.object w) :
      Path (IdeaOrder f i) u w := by
    induction path with
    | edge e => exact .edge (by unfold IdeaOrder at *; rwa [← eq])
    | step e _ ih => exact .step e (ih eq)
  exact ⟨fun path => replace path (i.faithful _).symm, fun path => replace path (i.faithful _)⟩

def decodedTargets (i : Ideas f) (represents : X → X → Prop) (t : X) :=
  ∃ y x, represents y x ∧ i.object y = t

theorem identityReport (i : Ideas f) (h : Ground f)
    (distinguish : DistinctPasts f) (represents : X → X → Prop)
    (ok : FiniteAnalysis f (decodedTargets i represents))
    (parallel : ∀ y x, represents y x → ParallelContent i y x) :
    ∃ g, Root f g ∧ ∀ y x, represents y x → f.inside y g ∧ i.object y = x := by
  obtain ⟨g, r⟩ := root h
  exact ⟨g, r, fun y x content => ⟨(r.2 _).1, distinguish _ _
    (fun z => (decodedPast i h ok y ⟨y,x,content,rfl⟩ z).symm.trans (parallel y x content z))⟩⟩

theorem correspondenceIff (i : Ideas f) (h : Ground f) (ok : FiniteAnalysis f (fun _ => True)) :
    (∀ y x, ParallelContent i y x → i.object y = x) ↔ DistinctPasts f := by
  constructor
  · intro correct x y same
    have about : ParallelContent i (i.idea x) y :=
      fun z => (byAnalysis h.cognition i ok z x trivial).symm.trans (same z)
    exact (i.faithful x).symm.trans (correct _ _ about)
  · intro separate
    obtain ⟨_, _, agreement⟩ := identityReport i h separate (ParallelContent i) (narrowAnalysis ok (fun _ _ => trivial)) (fun _ _ => id)
    exact fun y x content => (agreement y x content).2

theorem positiveReport (i : Ideas f) (h : Ground f)
    (distinguish : DistinctPasts f) (positive : X → X → Prop)
    (ok : FiniteAnalysis f (decodedTargets i positive))
    (constituted : ∀ y x, positive y x → ParallelContent i y x) :
    ¬ ∃ y x, positive y x ∧ i.object y ≠ x := by
  obtain ⟨_, _, agreement⟩ := identityReport i h distinguish positive ok constituted
  rintro ⟨y, x, pos, error⟩
  exact error (agreement y x pos).2

theorem supportedTruth (clear : Adequate j) : ∀ s, Accurate j s := by
  intro s
  obtain ⟨t, same, fits⟩ := j.supported s
  exact fits.trans (clear _ _ same).symm

theorem reportError : (∃ s, ¬ Accurate j s) ↔ ¬ Adequate j := by
  constructor
  · exact fun ⟨s, error⟩ clear => error (supportedTruth j clear s)
  · intro unclear
    apply Classical.byContradiction
    intro none
    have all (s) : Accurate j s := Classical.byContradiction fun err => none ⟨s, err⟩
    exact unclear (fun s t same =>
      (all s).symm.trans ((congrArg j.interpret same).trans (all t)))

variable {Key Answer : Type} {t : History f H Act} {m : Mechanism f Act Key Answer}

def DeterminesAction (t : History f H Act) (w : H) (g x : X) (a : Act) :=
  I.Determines t w g x a ∧ ∀ b, t.acts w x b → b = a

/-- One selection across all ideas. A private observer can recover
an act exactly when each of its causal answers is recoverable.
Both recoverable and unrecoverable acts obey the same transfer law. -/
theorem actionReport (h : Ground f) (p : Production f) (op : Operation p t m) (i : Ideas f) :
    ∃ g, Root f g ∧ ∃ act : H → X → Act,
      (∀ w x, DeterminesAction t w g (i.idea x) (act w x)) ∧
      (∀ w v x, SameInputs t m w v (i.idea x) → act w x = act v x) ∧
      ∀ (obs : H → O) x, Determines obs (fun w => act w x) ↔
        ∀ k, Determines obs (fun w => m.answer g (i.idea x) k (Readout t m w)) := by
  obtain ⟨g,r,all⟩ := I.totalOperation h p op
  let act := fun w x => Classical.choose (all w (i.idea x)).2
  have fixed (w x) : DeterminesAction t w g (i.idea x) (act w x) :=
    Classical.choose_spec (all w (i.idea x)).2
  have source (w) := r.1.2 _ (t.divine w).1
  have answers (w x k) : m.test (act w x) k = m.answer g (i.idea x) k (Readout t m w) := by
    rw [← source w]
    exact ((op.law _ _ _).mp (fixed w x).1.1).2 k
  refine ⟨g,r,act,fixed,?_,?_⟩
  · intro w v x inputs
    have det := I.completeCause op.law (fixed w x).1 v ((source w).trans (source v).symm) inputs
    exact (fixed v x).2 _ det.1
  · intro obs x
    constructor
    · intro known k w v same
      exact (answers w x k).symm.trans
        ((congrArg (fun a => m.test a k) (known w v same)).trans (answers v x k))
    · intro each w v same
      apply op.separate
      intro k
      exact (answers w x k).trans ((each k w v same).trans (answers v x k).symm)

theorem uniqueReport (shared : S → Prop) (common : ∀ x, shared x) {x y : S} (diff : y ≠ x) :
    ¬ ∀ t, shared t ↔ t = x :=
  fun identity => diff ((identity y).mp (common y))

/-- Separate the information supplied by a common notion from
the use of that notion by an interpreter with a supported report. -/
theorem constantReport (signal : S → O) (property : S → V)
    (common : ∀ x y, property x = property y) :
    Determines signal property := e2p38 _ _ common

theorem commonReport (common : ∀ x y, j.reality x = j.reality y) :
    Adequate j ∧ ∀ s, Accurate j s := by
  have clear : Adequate j := constantReport _ _ common
  exact ⟨clear, supportedTruth j clear⟩

theorem regionReport (signal : S → O) (property : S → V) (relevant : S → Prop)
    (stable : ∀ s t, relevant s → relevant t → property s = property t)
    (closed : ∀ s t, relevant s → signal s = signal t → relevant t) :
    ∀ s, relevant s → ∀ t, signal s = signal t → property s = property t :=
  fun s own t same => stable s t own (closed s t own same)

theorem regionalReport (relevant : S → Prop)
    (stable : ∀ s t, relevant s → relevant t → j.reality s = j.reality t)
    (closed : ∀ s t, relevant s → j.signal s = j.signal t → relevant t) :
    ∀ s, relevant s → Accurate j s ∧ ∀ t, j.signal s = j.signal t → j.reality s = j.reality t := by
  intro s own
  have agrees := regionReport _ _ _ stable closed s own
  obtain ⟨t, same, fits⟩ := j.supported s
  exact ⟨fits.trans (agrees t same).symm, agrees⟩

theorem functionalReport {U : Type} (signal : S → O) (inputs : U → S → V) (compute : (U → V) → B)
    (clear : ∀ u, Determines signal (inputs u)) :
    Determines signal (fun s => compute (fun u => inputs u s)) :=
  fun _ _ same => congrArg compute (funext fun u => clear u _ _ same)

theorem reportKinds (kind : Kind) (higher : kind ≠ Kind.imagination → Adequate j) :
    (kind ≠ Kind.imagination → ∀ s, Accurate j s) ∧
    ((∃ s, ¬ Accurate j s) → kind = Kind.imagination) :=
  ⟨fun good => supportedTruth j (higher good),
    fun wrong => Classical.byContradiction fun good => (reportError j).mp wrong (higher good)⟩

theorem reportTests [DecidableEq V] :
    Adequate j ↔ ∀ answer, Determines j.signal (fun s => decide (j.reality s = answer)) := by
  refine ⟨fun clear => e2p42 _ _ clear, ?_⟩
  intro tests s t same
  have eq := tests (j.reality t) s t same
  simpa using eq

theorem globalCertainty (clear : Adequate j) (s : S) :
    Accurate j s ∧ Knows (fun x y => j.signal x = j.signal y) (Accurate j) s ∧
    Knows (fun x y => j.signal x = j.signal y)
      (Knows (fun x y => j.signal x = j.signal y) (Accurate j)) s :=
  ⟨supportedTruth j clear s, fun t _ => supportedTruth j clear t, fun _ _ t _ => supportedTruth j clear t⟩

/-- Adequacy of this presentation is local to its signal. Other signals
of the very same observer may fail to determine an answer. -/
def ClearAt (s : S) := ∀ t, j.signal s = j.signal t → j.reality s = j.reality t

def Candidates (o : O) (v : V) := ∃ t, j.signal t = o ∧ j.reality t = v

def CanDoubt (s : S) :=
  ∃ v, Candidates j (j.signal s) v ∧ v ≠ j.interpret (j.signal s)

def Reflects : Nat → S → Prop
  | 0 => Accurate j
  | n+1 => Knows (fun s t => j.signal s = j.signal t) (Reflects n)

theorem localTruth (s : S) :
    ClearAt j s ↔ Knows (fun u v => j.signal u = j.signal v) (Accurate j) s := by
  constructor
  · intro clear t same
    have fixed (u v : S) (a : j.signal s = j.signal u) (b : j.signal s = j.signal v) :=
      (clear u a).symm.trans (clear v b)
    exact (regionalReport j (fun u => j.signal s = j.signal u) fixed
      (fun _ _ a b => a.trans b) t same).1
  · intro knows t same
    exact (knows s rfl).symm.trans ((congrArg j.interpret same).trans (knows t same))

theorem certaintyReport (s : S) :
    ClearAt j s ↔ (∀ n, Reflects j n s) ∧ ¬ CanDoubt j s ∧
      (∀ v, Candidates j (j.signal s) v ↔ v = j.interpret (j.signal s)) := by
  constructor
  · intro clear
    have certain := (localTruth j s).mp clear
    have unique (v) : Candidates j (j.signal s) v ↔ v = j.interpret (j.signal s) := by
      constructor
      · rintro ⟨t, eq, rfl⟩
        exact (certain t eq.symm).symm.trans (congrArg j.interpret eq)
      · rintro rfl
        exact ⟨s, rfl, (certain s rfl).symm⟩
    refine ⟨fun n => ?_, fun ⟨v, possible, ne⟩ => ne ((unique v).mp possible), unique⟩
    suffices ∀ t, j.signal s = j.signal t → Reflects j n t from this s rfl
    induction n with
    | zero => exact certain
    | succ n ih => exact fun _ eq u next => ih u (eq.trans next)
  · rintro ⟨all, _⟩
    exact (localTruth j s).mpr (all 1)

/-- A finite observer may confuse several situations. Its interpretation
must be an idea of the object in at least one such situation. II.32
supplies correctness there. At a clear signal this suffices for II.43. -/
theorem finiteObserver (i : Ideas f) (h : Ground f)
    (distinguish : DistinctPasts f) (represents : X → X → Prop)
    (ok : FiniteAnalysis f (decodedTargets i represents))
    (parallel : ∀ y x, represents y x → ParallelContent i y x)
    (signal : S → O) (thing : S → X) (read : O → X)
    (possible : ∀ s, ∃ t, signal s = signal t ∧ represents (read (signal s)) (thing t)) :
    ∃ j : Judgment S O X, j.signal = signal ∧ j.reality = thing ∧
      j.interpret = i.object ∘ read ∧ (Adequate j → ∀ s, Accurate j s) ∧
      ∀ s, ClearAt j s → (∀ n, Reflects j n s) ∧ ¬ CanDoubt j s := by
  obtain ⟨_, _, correct⟩ := identityReport i h distinguish represents ok parallel
  have supported (s) : ∃ t, signal s = signal t ∧ i.object (read (signal s)) = thing t := by
    obtain ⟨t, same, about⟩ := possible s
    exact ⟨t, same, (correct _ _ about).2⟩
  let j : Judgment S O X := ⟨signal, thing, i.object ∘ read, supported⟩
  refine ⟨j, rfl, rfl, rfl, supportedTruth j, fun s clear => ?_⟩
  obtain ⟨all, no, _⟩ := (certaintyReport j s).mp clear
  exact ⟨all, no⟩

theorem invariantAction (h : Ground f) (p : Production f) (op : Operation p t m)
    {w : H} {x : X} (base : GroundedAt m x) {a : Act} (actual : t.acts w x a) :
    ∀ v, t.acts v x a := by
  obtain ⟨_,_,_,law⟩ := I.pointwiseAction h p op base
  rw [(law w).2 _ actual]
  exact fun v => (law v).1.1

/-- A proposed alternative needs a witness in a history compatible
with what is observed. This condition permits many alternatives in
orders with varying laws. -/
def Warrant (k : Judgment H O Act) (options : O → Act → Prop) :=
  ∀ w a, options (k.signal w) a → Candidates k (k.signal w) a

theorem groundedReport (h : Ground f) (p : Production f) (op : Operation p t m)
    (x : X) (base : GroundedAt m x) (k : Judgment H O Act) (faithful : ∀ w, t.acts w x (k.reality w))
    (options : O → Act → Prop) (admits : ∀ w, options (k.signal w) (k.interpret (k.signal w)))
    (warrant : Warrant k options) :
    ∀ w, Accurate k w ∧ (∀ n, Reflects k n w) ∧
      ∀ a, options (k.signal w) a ↔ ∀ v, t.acts v x a := by
  obtain ⟨_,_,b,law⟩ := I.pointwiseAction h p op base
  have same (v) : k.reality v = b := (law v).2 _ (faithful v)
  obtain ⟨clear,accurate⟩ := commonReport k fun s t => (same s).trans (same t).symm
  intro w
  have sure := (certaintyReport k w).mp (fun t eq => clear w t eq)
  refine ⟨accurate w, sure.1, fun a => ⟨fun allowed => ?_, fun all => ?_⟩⟩
  · obtain ⟨v, _, rfl⟩ := warrant w a allowed
    exact invariantAction h p op base (faithful v)
  · rw [(law w).2 a (all w), ← same w, ← accurate w]
    exact admits w

theorem groundReport (h : Ground f) (i : Ideas f) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      ∀ x, i.object (i.idea x) = g ∨ f.needs (i.object (i.idea x)) g := by
  obtain ⟨g, r, necessary, _⟩ := I.p19 h
  obtain ⟨book⟩ := h.reasons
  exact ⟨g, r, necessary,
    (I.p8 f h.cognition book h.distinction h.unity h.fixed r.1.1.1 (h.realized r.1.1.1)).2.1,
    fun x => (r.2 _).2.1⟩

theorem fixedProfile (h : Ground f) (o : Order f H Act) (signal : H → O) :
    Determines signal (fun w => f.has (o.source w)) := by
  obtain ⟨g, r⟩ := root h
  intro u v _
  exact congrArg f.has ((r.1.2 _ (o.divine u).1).trans (r.1.2 _ (o.divine v).1).symm)

theorem implicitProfile (h : Ground f) (o : Order f H Act) {i : Ideas f} (m : Mind i)
    (signal : H → O) :
    (∃ x, m.mind = i.idea x) ∧ Determines signal (fun w => f.has (o.source w)) := by
  obtain ⟨x, _, same, _⟩ := embodiedIdea m h
  exact ⟨⟨x, same⟩, fixedProfile h o signal⟩

def Basic (f : Frame X A W) (x : X) := ∀ z, f.needs x z → z = x

/-- A basic concept is reported by its idea. D4 identifies the content
being assessed with the constituting attributes of its object. -/
def essenceView (i : Ideas f) : Judgment {x // Basic f x} X (A → Prop) where
  signal x := i.idea x.val
  reality x := f.has x.val
  interpret y := f.has (i.object y)
  supported x := ⟨x, rfl, congrArg f.has (i.faithful _)⟩

theorem essenceReport (h : Ground f) (i : Ideas f) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∀ x, Basic f x ↔ x = g) ∧ Adequate (essenceView i) ∧
      ∀ x, Basic f x → (essenceView i).interpret (i.idea x) = f.has g := by
  obtain ⟨g, r, necessary, infinite, all⟩ := groundReport h i
  have unique (x) : Basic f x ↔ x = g := by
    constructor
    · intro basic
      have involves := all x
      rw [i.faithful] at involves
      exact involves.elim id (fun need => (basic _ need).symm)
    · rintro rfl
      exact r.1.1.1.2
  have common (x y : {x // Basic f x}) : (essenceView i).reality x = (essenceView i).reality y :=
    congrArg f.has (((unique _).mp x.property).trans ((unique _).mp y.property).symm)
  obtain ⟨clear, right⟩ := commonReport (essenceView i) common
  refine ⟨g, r, necessary, infinite, unique, clear, fun x basic => ?_⟩
  exact (right ⟨x, basic⟩).trans (congrArg f.has ((unique _).mp basic))

/-- At each nonbasic concept the mind explicitly grasps at least one
strict prerequisite at a smaller rank. Nothing selects a particular
object as the endpoint or requires grasping every prerequisite. -/
def Descent (i : Ideas f) (grasps : X → Prop) (rank : X → Nat) :=
  ∀ x, grasps (i.idea x) → ¬ Basic f x → ∃ y,
    f.needs x y ∧ y ≠ x ∧ rank y < rank x ∧ grasps (i.idea y)

inductive Inquiry (i : Ideas f) (grasps : X → Prop) : X → X → Prop
  | stop {x} : grasps (i.idea x) → Basic f x → Inquiry i grasps x x
  | advance {x y z} : grasps (i.idea x) → f.needs x y → y ≠ x →
      Inquiry i grasps y z → Inquiry i grasps x z

theorem findBasis (i : Ideas f) {grasps : X → Prop} {rank : X → Nat}
    (descent : Descent i grasps rank) (x : X) (seen : grasps (i.idea x)) :
    ∃ z, Inquiry i grasps x z ∧ Basic f z ∧ grasps (i.idea z) := by
  suffices ∀ n y, rank y ≤ n → grasps (i.idea y) →
      ∃ z, Inquiry i grasps y z ∧ Basic f z ∧ grasps (i.idea z) from
    this _ x (Nat.le_refl _) seen
  intro n
  induction n with
  | zero =>
    intro y bound yes
    have basic : Basic f y := by
      apply Classical.byContradiction
      intro notBasic
      obtain ⟨_, _, _, smaller, _⟩ := descent y yes notBasic
      omega
    exact ⟨_, .stop yes basic, basic, yes⟩
  | succ n ih =>
    intro y bound yes
    by_cases basic : Basic f y
    · exact ⟨_, .stop yes basic, basic, yes⟩
    obtain ⟨u, need, diff, smaller, next⟩ := descent y yes basic
    obtain ⟨z, path, done, own⟩ := ih u (by omega) next
    exact ⟨z, .advance yes need diff path, done, own⟩

theorem byDescent (h : Ground f) {i : Ideas f} {m : Mind i} (d : Experience m S)
    (affected : ∃ e, m.event m.body e)
    (grasps : X → Prop) (notice : ∀ y, m.sees y → grasps y)
    (rank : X → Nat) (descent : Descent i grasps rank) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧ grasps (i.idea g) ∧
      Adequate (essenceView i) ∧ (essenceView i).interpret (i.idea g) = f.has g ∧
      ∀ e, m.event m.body e → Inquiry i grasps e g ∧ Reflection d d.here (i.idea (i.idea e)) := by
  obtain ⟨g, r, necessary, infinite, unique, clear, read⟩ := essenceReport h i
  have follow (e) (event : m.event m.body e) :
      grasps (i.idea g) ∧ Inquiry i grasps e g ∧ Reflection d d.here (i.idea (i.idea e)) := by
    obtain ⟨seen, _, reflection⟩ := reflectionReport d h event
    obtain ⟨z, path, basic, own⟩ := findBasis i descent e (notice _ seen)
    have eq := (unique z).mp basic
    subst z
    exact ⟨own, path, reflection⟩
  obtain ⟨e, event⟩ := affected
  exact ⟨g, r, necessary, infinite, (follow e event).1, clear,
    read _ ((unique _).mpr rfl), fun y occurs => (follow y occurs).2⟩

/-- A rank left completely free can hide the conclusion. -/
theorem descentIff (h : Ground f) (i : Ideas f) {grasps : X → Prop}
    (nonempty : ∃ x, grasps (i.idea x)) :
    (∃ rank, Descent i grasps rank) ↔ ∃ g, Root f g ∧ grasps (i.idea g) := by
  constructor
  · rintro ⟨rank, descent⟩
    obtain ⟨x, seen⟩ := nonempty
    obtain ⟨z, _, basic, own⟩ := findBasis i descent x seen
    obtain ⟨g, r, _, _, unique, _⟩ := essenceReport h i
    exact ⟨g, r, (unique z).mp basic ▸ own⟩
  · rintro ⟨g, r, own⟩
    classical
    refine ⟨fun x => if x = g then 0 else 1, fun x _ notBasic => ?_⟩
    have diff : x ≠ g := fun eq => notBasic (eq.symm ▸ r.1.1.1.2)
    exact ⟨g, (r.2 x).2.1.resolve_left diff, Ne.symm diff, by simp [diff], own⟩

/-- A stronger reading of I.A4. Perception of an effect makes the
concept of each of its efficient causes available in the same mind. -/
def ConsciousCauses {i : Ideas f} (m : Mind i) (grasps : X → Prop) :=
  ∀ e, m.sees (i.idea e) → ∀ y, f.cause y e → grasps (i.idea y)

theorem conceptReport (h : Ground f) (p : Production f) {i : Ideas f} {m : Mind i}
    (d : Experience m S) (affected : ∃ e, m.event m.body e)
    (grasps : X → Prop) (notice : ∀ y, m.sees y → grasps y) (causes : ConsciousCauses m grasps) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      grasps (i.idea g) ∧ grasps (i.idea m.body) ∧
      Adequate (essenceView i) ∧ (essenceView i).interpret (i.idea g) = f.has g ∧
      ∀ e, m.event m.body e → Inquiry i grasps e g ∧ Reflection d d.here (i.idea (i.idea e)) := by
  obtain ⟨g, r, nec, inf, unique, clear, read⟩ := essenceReport h i
  obtain ⟨s, rs, produces⟩ := I.p18 h p
  rw [r.1.2 s rs.1.1.1] at produces
  obtain ⟨e, event⟩ := affected
  have seen := (reflectionReport d h event).1
  have divine := causes e seen g (produces e).1
  have bodily := causes e seen _ (d.own e event)
  have basic := (unique g).mpr rfl
  refine ⟨g, r, nec, inf, divine, bodily, clear, read g basic, ?_⟩
  intro x occurs
  obtain ⟨noticed, _, reflection⟩ := reflectionReport d h occurs
  refine ⟨?_, reflection⟩
  by_cases eq : x = g
  · subst x; exact .stop divine basic
  · exact .advance (notice _ noticed) (h.cognition _ _ (produces x).1)
      (Ne.symm eq) (.stop divine basic)

theorem limitedWill (h : Ground f) (q : Scope f Point) (laws : DatedLaws q) (origin : Origin q)
    {will : X} (finite : ModeWithGap q will) :
    (¬ ∀ source, q.via source will → source = will) ∧
    ∃ chain : Nat → X, chain 0 = will ∧ ∀ n, q.via (chain (n+1)) (chain n) := by
  obtain ⟨seq, first, step⟩ := I.regress h q laws origin finite
  refine ⟨fun free => (step 0).2.1 ?_, seq, first, fun n => (step n).2.2.2.1⟩
  rw [first]
  exact free _ (first ▸ (step 0).2.2.2.1)

inductive Assent (claims : X → V → Prop) : List X → V → Prop
  | here {x xs v} : claims x v → Assent claims (x :: xs) v
  | later {x xs v} : Assent claims xs v → Assent claims (x :: xs) v

theorem listedAssents (claims : X → V → Prop) (ideas : List X) (v : V) :
    Assent claims ideas v ↔ ∃ x, x ∈ ideas ∧ claims x v := by
  induction ideas with
  | nil => constructor <;> intro h <;> simp_all <;> cases h
  | cons head tail ih =>
    constructor
    · intro h
      cases h with
      | here claim => exact ⟨head, List.mem_cons_self, claim⟩
      | later rest =>
        obtain ⟨x, mem, claim⟩ := ih.mp rest
        exact ⟨x, List.mem_cons_of_mem _ mem, claim⟩
    · rintro ⟨x, mem, claim⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .here claim
      · exact .later (ih.mpr ⟨_, rest, claim⟩)

end Ethica.Proofs.II
