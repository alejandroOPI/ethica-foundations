import Ethica.Proofs.Aspects
import Ethica.PartII.Parallelism

namespace Ethica.Proofs.II

open I PartII

variable {X A W Act H Point : Type} {f : Frame X A W}

structure Ideas (f : Frame X A W) where
  thought : A
  extension : A
  distinct : thought ≠ extension
  idea : X → X
  object : X → X
  faithful : ∀ x, object (idea x) = x
  aspect : X → A
  thinking : ∀ x, aspect (idea x) = thought

def IdeaOrder (f : Frame X A W) (i : Ideas f) (y z : X) :=
  f.needs (i.object z) (i.object y)

/-- Comprehensiveness in the objective order. It is a question
about every represented content, without naming the referent of y. -/
def Encompasses (i : Ideas f) (y : X) :=
  ∀ x, IdeaOrder f i y (i.idea x)

def ExpressedIdeas (p : Production f) (i : Ideas f) (y z : X) (a : A) :=
  IdeaOrder f i y z ∧ i.aspect z = i.thought ∧ p.express (i.object z) a

theorem liftWays (p : Production f) (i : Ideas f) {y g : X} (all : Encompasses i y)
    (ways : ManyWays p.express (f.has g)) : ManyWays (ExpressedIdeas p i y) (f.has g) := by
  obtain ⟨attrs,xs,diff,distinct,hits,extra⟩ := ways
  refine ⟨attrs,fun n => i.idea (xs n),diff,?_,?_,?_⟩
  · intro u v eq
    exact distinct _ _ (by simpa only [i.faithful] using congrArg i.object eq)
  · intro n
    exact ⟨(hits n).1,all _,i.thinking _,by rw [i.faithful]; exact (hits n).2⟩
  · intro u v lt hit
    exact extra u v lt (by simpa only [i.faithful] using hit.2.2)

variable {K V : Type} {t : History f H Act} {m : Mechanism f Act K V}

def CanThink (p : Production f) (m : Mechanism f Act K V) (i : Ideas f) :=
  ∀ g, Root f g → ∀ x, Follows p g x → Conceivable m g (i.idea x)

def FullThought (p : Production f) (t : History f H Act) (i : Ideas f) (g : X) :=
  f.has g i.thought ∧ Encompasses i (i.idea g) ∧
  (∀ x, f.inside (i.idea x) g ∧ i.object (i.idea x) = x ∧ ∀ w, Acting t w (i.idea x)) ∧
  (FiniteGrowth p.express → ManyWays (ExpressedIdeas p i (i.idea g)) (f.has g))

/-- I.35 (ability) is needed only for candidate ideas. A4 places all the
represented consequences in the objective order of the idea of God. -/
theorem fromCandidates (h : Ground f) (p : Production f) (law : ExerciseLaw t m) (i : Ideas f)
    (can : CanThink p m i) : ∃ g, Root f g ∧ FullThought p t i g := by
  obtain ⟨g,r,_,range,many⟩ := p16 h p.express
  obtain ⟨d,rd,causes⟩ := p18 h p
  rw [r.1.2 d rd.1.1.1] at causes
  have all : Encompasses i (i.idea g) := by
    intro x
    simp only [IdeaOrder,i.faithful]
    exact h.cognition _ _ (causes x).1
  exact ⟨g,r,r.1.1.2.1 _,all,fun x => ⟨(r.2 _).1,i.faithful x,
    fromAbility law r _ (can g r x (range.mp p.articulate x))⟩,fun growth => liftWays p i all (many growth)⟩

/-- Obtain the attribute by II.1 (names). The extra formation law concerns
only the channel of thought and the ideas of expressible objects. -/
theorem fromThought {C : Type} {p : Production f} (h : Ground f)
    (d : Concepts f p.express C) (pass : Passage d) {thoughts : X → Prop} (i : Ideas f)
    (instances : Particulars d thoughts (d.name i.thought)) (law : ExerciseLaw t m)
    (form : ∀ g a, AttributeOf d g thoughts (d.name i.thought) a →
      ∀ x, Follows p g x → ∀ y, i.aspect y = a → i.object y = x → Conceivable m g y) :
    ∃ g, Root f g ∧ FullThought p t i g := by
  obtain ⟨g,a,r,thought⟩ := byRecognition h p.articulate d pass instances
  obtain ⟨x,hx⟩ := instances.1
  have eq := (pass.recognizes x a (instances.2 x hx).1 (((thought.2.2.2.2 x hx).2 a).mpr rfl) _
    thought.2.1.symm).symm
  subst a
  apply fromCandidates h p law i
  intro s rs x hit
  rw [r.1.2 s rs.1.1.1] at hit ⊢
  exact form g _ thought x hit _ (i.thinking _) (i.faithful _)

theorem ideasInOrder (h : Ground f) (p : Production f) (o : Order f H Act) (real : Realizes p o)
    (i : Ideas f) :
    ∃ g, Root f g ∧ f.has g i.thought ∧ ∀ x, f.inside (i.idea x) g ∧
      i.object (i.idea x) = x ∧ ∀ w, Actual o w (i.idea x) := by
  have op := Order.operation real
  obtain ⟨g,r,attr,_,all,_⟩ := fromCandidates h p op.exercise i (by
    intro s rs x _
    apply op.possible
    obtain ⟨a,express⟩ := p.articulate _ _ rs.1.1.1 (rs.2 (i.idea x)).1
    exact ⟨a,rs.1.1.2.1 a,express⟩)
  exact ⟨g,r,attr,fun x => ⟨(all x).1,(all x).2.1,fun w => ((all x).2.2 w).2⟩⟩

/-- The idea of the substance itself is among the instances in
the universal condition. D3 then pins down the common referent. -/
theorem soleReferent (i : Ideas f) {s y : X} (sub : Substance f s) (all : Encompasses i y) :
    i.object y = s := by
  have need := all s
  unfold IdeaOrder at need
  rw [i.faithful] at need
  exact sub.2 _ need

def CompleteIdea (i : Ideas f) (y : X) := i.aspect y = i.thought ∧ Encompasses i y

def ContentSuffices (i : Ideas f) :=
  ∀ y z, CompleteIdea i y → CompleteIdea i z → i.object y = i.object z →
    (∀ a, f.has y a ↔ f.has z a) ∧ (∀ x, Modifications f y x ↔ Modifications f z x)

theorem uniquenessOfCandidates (h : Ground f) (p : Production f) (law : ExerciseLaw t m) (i : Ideas f)
    (can : CanThink p m i) :
    ∃ g, Root f g ∧ CompleteIdea i (i.idea g) ∧ (∀ w, Acting t w (i.idea g)) ∧
      (∀ y, Encompasses i y ↔ i.object y = g) ∧
      (∀ y, CompleteIdea i y → FiniteGrowth p.express →
        ManyWays (ExpressedIdeas p i y) (f.has g)) ∧
      ((∀ y, CompleteIdea i y → y = i.idea g) ↔
        ContentSuffices i ∧ DiscernibleOn f (CompleteIdea i)) := by
  obtain ⟨g,r,_,all,actual,many⟩ := fromCandidates h p law i can
  have same (y) (complete : Encompasses i y) := (soleReferent i r.1.1.1 complete).trans
    (i.faithful g).symm
  have whole : CompleteIdea i (i.idea g) := ⟨i.thinking _,all⟩
  refine ⟨g,r,whole,(actual g).2.2,fun y => ⟨soleReferent i r.1.1.1,?_⟩,?_,?_⟩
  · intro eq x
    change f.needs (i.object (i.idea x)) (i.object y)
    rw [eq,← i.faithful g]
    exact all x
  · intro y complete growth
    have equal : ExpressedIdeas p i y = ExpressedIdeas p i (i.idea g) := by
      funext z a
      simp only [ExpressedIdeas,IdeaOrder,same y complete.2]
    rw [equal]
    exact many growth
  · constructor
    · intro unique
      refine ⟨?_,fun y z left right ne =>
        (ne ((unique y left).trans (unique z right).symm)).elim⟩
      intro y z left right _
      rw [unique y left,unique z right]
      exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
    · rintro ⟨byContent,sep⟩ y left
      exact Classical.byContradiction fun ne =>
        I.p4 f sep y _ left whole ne (byContent y _ left whole (same y left.2))

theorem p7Edge (a4 : A4 f) (i : Ideas f) {x y} (edge : f.cause x y) :
    IdeaOrder f i (i.idea x) (i.idea y) := by
  simp only [IdeaOrder,i.faithful]
  exact a4 x y edge

/-- The forward argument works with the map obtained from II.3,
before any assignment of an aspect to other ideas. -/
theorem p7Contents (a4 : A4 f) {idea object : X → X}
    (back : ∀ x, object (idea x) = x) {x y : X} (path : Path f.cause x y) :
    Path (fun u v => f.needs (object v) (object u)) (idea x) (idea y) := by
  apply map_path idea _ _ _ path
  intro a b edge
  simp only [back]
  exact a4 a b edge

theorem p7Forward (a4 : A4 f) (i : Ideas f) {x y : X} (path : Path f.cause x y) :
    Path (IdeaOrder f i) (i.idea x) (i.idea y) :=
  p7Contents a4 i.faithful path

theorem joinPath {R : X → X → Prop} {x y z : X} (left : Path R x y) (right : Path R y z) :
    Path R x z := by
  induction left with
  | edge e => exact .step e right
  | step e _ ih => exact .step e (ih right)

def DistinctPasts (f : Frame X A W) :=
  ∀ x y, (∀ z, Path f.cause z x ↔ Path f.cause z y) → x = y

def CausalReading (f : Frame X A W) := ∀ x y, f.needs y x → Path f.cause x y

/-- A draft describes which stocks of names suffice for one depth of
analysis. At depth zero nothing has to be unpacked. At each subsequent
depth, naming the causes and supplying the previous analyses for them
is sufficient. A draft may also accept shorter explanations. -/
structure Draft (f : Frame X A W) where
  form : Nat → X → (X → Prop) → Prop
  start : ∀ y u, form 0 y u
  extend : ∀ n y u, (∀ z, f.cause z y → u z ∧ form n z u) → form (n+1) y u

def Detected (s : Draft f) (x y : X) :=
  ∃ n, ¬ s.form n y (fun z => z ≠ x)

/-- Only ask about direct requirements of things involved in the
selected contents. The depth can vary with both the thing and the
requirement. There is no bound on the length of the causal regress. -/
def FiniteAnalysis (f : Frame X A W) (targets : X → Prop) :=
  ∃ s : Draft f, ∀ t, targets t → ∀ y, Involves f t y →
    ∀ x, f.needs y x → Detected s x y

variable {targets : X → Prop}

theorem narrowAnalysis {smaller : X → Prop} (ok : FiniteAnalysis f targets)
    (sub : ∀ y, smaller y → targets y) : FiniteAnalysis f smaller := by
  obtain ⟨s,all⟩ := ok
  exact ⟨s,fun y mem => all y (sub y mem)⟩

theorem detectedPath (s : Draft f) {x y : X} (hit : Detected s x y) :
    Path f.cause x y := by
  obtain ⟨n,no⟩ := hit
  induction n generalizing y with
  | zero => exact (no (s.start y _)).elim
  | succ n ih =>
    apply Classical.byContradiction
    intro missing
    apply no
    apply s.extend
    intro z edge
    exact ⟨fun eq => missing (.edge (eq ▸ edge)),
      Classical.byContradiction fun fails => missing (joinPath (ih fails) (.edge edge))⟩

/-- The most demanding draft permitted by the two formation rules. -/
def unfoldCauses (f : Frame X A W) : Nat → X → (X → Prop) → Prop
  | 0, _, _ => True
  | n+1, y, u => ∀ z, f.cause z y → u z ∧ unfoldCauses f n z u

def fullDraft (f : Frame X A W) : Draft f :=
  ⟨unfoldCauses f,fun _ _ => trivial,fun _ _ _ h => h⟩

theorem pathDetected {x y : X} (path : Path f.cause x y) :
    Detected (fullDraft f) x y := by
  have reaches (u v : X) (p : Path f.cause u v) (n : Nat) :
      ∃ m, ∀ stock, unfoldCauses f m v stock → stock u ∧ unfoldCauses f n u stock := by
    induction p generalizing n with
    | edge cause => exact ⟨n+1,fun _ ok => ok _ cause⟩
    | step cause _ ih =>
      obtain ⟨m,all⟩ := ih (n+1)
      exact ⟨m,fun stock ok => (all stock ok).2 _ cause⟩
  obtain ⟨m,all⟩ := reaches x y path 0
  exact ⟨m,fun ok => (all (fun z => z ≠ x) ok).1 rfl⟩

theorem analysisCost :
    FiniteAnalysis f targets ↔ ∀ t, targets t → ∀ y, Involves f t y →
      ∀ x, f.needs y x → Path f.cause x y := by
  constructor
  · rintro ⟨s,all⟩ t mem y used x need
    exact detectedPath s (all t mem y used x need)
  · intro law
    exact ⟨fullDraft f,fun t mem y used x need => pathDetected (law t mem y used x need)⟩

theorem fullAnalysis : FiniteAnalysis f (fun _ => True) ↔ CausalReading f :=
  ⟨fun ok x y => analysisCost.mp ok y trivial y (.self _) x,
    fun back => analysisCost.mpr fun _ _ y _ x => back x y⟩

theorem CausalReading.onTargets (back : CausalReading f) (selected : X → Prop) :
    FiniteAnalysis f selected :=
  narrowAnalysis (fullAnalysis.mpr back) (fun _ _ => trivial)

theorem ideaInvolves (i : Ideas f) {u v} (chain : Path (IdeaOrder f i) u v) :
    ∀ z, Involves f (i.object u) z → Involves f (i.object v) z := by
  induction chain with
  | edge e => exact fun _ used => .via e used
  | step e _ ih => exact fun _ used => ih _ (.via e used)

/-- The proof covers intermediate ideas outside the image of the
canonical map. Only the final referent has to be among the targets. -/
theorem recoverChain (i : Ideas f) (ok : FiniteAnalysis f targets) {u v}
    (chain : Path (IdeaOrder f i) u v) (mem : targets (i.object v)) :
    Path f.cause (i.object u) (i.object v) := by
  have recover {a b} (path : Path (IdeaOrder f i) a b) (part : Involves f (i.object v) (i.object b)) :
      Path f.cause (i.object a) (i.object b) := by
    induction path with
    | edge e => exact analysisCost.mp ok _ mem _ part _ e
    | @step a c b e rest ih =>
      have upstream : Involves f (i.object v) (i.object c) := by
        exact part.trans (ideaInvolves i rest _ (.self _))
      exact joinPath (analysisCost.mp ok _ mem _ upstream _ e) (ih part)
  exact recover chain (.self _)

theorem byAnalysis (a4 : A4 f) (i : Ideas f) (ok : FiniteAnalysis f targets)
    (x y : X) (mem : targets y) :
    Path f.cause x y ↔ Path (IdeaOrder f i) (i.idea x) (i.idea y) := by
  refine ⟨p7Forward a4 i,fun chain => ?_⟩
  have hit : targets (i.object (i.idea y)) := by rwa [i.faithful]
  simpa only [i.faithful] using recoverChain i ok chain hit

/-- Simply asking for some globally successful analysis has exactly
the force of parallelism. A4 supplies only the forward implication. -/
theorem parallelCost (a4 : A4 f) (i : Ideas f) :
    (∀ x y, Path f.cause x y ↔ Path (IdeaOrder f i) (i.idea x) (i.idea y)) ↔
      FiniteAnalysis f (fun _ => True) := by
  constructor
  · intro all
    apply fullAnalysis.mpr
    intro x y need
    exact (all x y).mpr (.edge (by simpa only [IdeaOrder,i.faithful] using need))
  · exact fun ok x y => byAnalysis a4 i ok x y trivial

/-- The local equation allows a requirement to be passed on by a
cause which itself needs that concept. It says nothing about how
many times that can happen. -/
def LocalRule (f : Frame X A W) :=
  ∀ x y, f.needs y x ↔ f.cause x y ∨ ∃ z, f.cause z y ∧ f.needs z x

/-- Successive appeals to earlier causes never defer a single
unchanged requirement forever without encountering it directly. -/
def NoDeferral (f : Frame X A W) :=
  ¬ ∃ x, ∃ ys : Nat → X, ∀ n, f.needs (ys n) x ∧ ¬ f.cause x (ys n) ∧
    f.cause (ys (n+1)) (ys n)

theorem deferred (rule : LocalRule f) {x y} (need : f.needs y x)
    (miss : ¬ Detected (fullDraft f) x y) :
    ∃ ys : Nat → X, ys 0 = y ∧ ∀ n, f.needs (ys n) x ∧ ¬ f.cause x (ys n) ∧
      f.cause (ys (n+1)) (ys n) := by
  let D := {z // f.needs z x ∧ ¬ Path f.cause x z}
  have step (z : D) : ∃ w : D, f.cause w.val z.val := by
    obtain ⟨w,edge,uses⟩ := ((rule x _).mp z.property.1).resolve_left
      (fun h => z.property.2 (.edge h))
    exact ⟨⟨w,uses,fun path => z.property.2 (joinPath path (.edge edge))⟩,edge⟩
  let ys : Nat → D := Nat.rec (motive := fun _ => D)
    ⟨y,need,fun path => miss (pathDetected path)⟩ (fun _ z => Classical.choose (step z))
  exact ⟨fun n => (ys n).val,rfl,fun n => ⟨(ys n).property.1,
    fun h => (ys n).property.2 (.edge h),Classical.choose_spec (step (ys n))⟩⟩

theorem analysisOfLocal (rule : LocalRule f) (stops : NoDeferral f) :
    FiniteAnalysis f (fun _ => True) := by
  refine ⟨fullDraft f,fun _ _ y _ x need => ?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨ys,_,steps⟩ := deferred rule need miss
  exact stops ⟨x,ys,steps⟩

theorem localParallel (i : Ideas f) (rule : LocalRule f) (stops : NoDeferral f) (x y : X) :
    Path f.cause x y ↔ Path (IdeaOrder f i) (i.idea x) (i.idea y) :=
  byAnalysis (fun a b edge => (rule a b).mpr (Or.inl edge)) i (analysisOfLocal rule stops) x y trivial

/-- Formal inclusion asks for the same attribution for every way a
thing is expressed, plus the order of its causes in the idea of God.
No dated occurrence follows from membership in this order. -/
def Included (p : Production f) (i : Ideas f) (g x : X) :=
  Follows p g x ∧ f.inside (i.idea x) g ∧
  (∀ a, ExpressedIdeas p i (i.idea g) (i.idea x) a ↔ f.has g a ∧ p.express x a) ∧
  (∀ y, Path f.cause y x → Path (IdeaOrder f i) (i.idea y) (i.idea x))

def AccurateDates (i : Ideas f) (q : Scope f Point) (dated : X → W → Point → Prop) :=
  ∀ x w t, dated (i.idea x) w t → q.present x w t

/-- Separate the proposition from the temporal reading of its corollary.
The latter costs exactly soundness on the designated ideas. -/
theorem byExpression (h : Ground f) (p : Production f) (i : Ideas f) (q : Scope f Point)
    (dated : X → W → Point → Prop) :
    ∃ g, Root f g ∧ Encompasses i (i.idea g) ∧
      (FiniteGrowth p.express → ManyWays (ExpressedIdeas p i (i.idea g)) (f.has g)) ∧
      (∀ x, Included p i g x) ∧
      (AccurateDates i q dated ↔ ∀ x w t, ¬ q.present x w t →
        Included p i g x ∧ ¬ dated (i.idea x) w t) := by
  obtain ⟨g,r,_,range,many⟩ := p16 h p.express
  obtain ⟨s,rs,caused⟩ := p18 h p
  rw [r.1.2 _ rs.1.1.1] at caused
  have all : Encompasses i (i.idea g) := fun x => p7Edge h.cognition i (caused x).1
  have included (x) : Included p i g x := by
    refine ⟨range.mp p.articulate x,(r.2 _).1,fun a => ?_,fun _ => p7Forward h.cognition i⟩
    simp only [ExpressedIdeas,all x,i.thinking,i.faithful,r.1.1.2.1 a,true_and]
  refine ⟨g,r,all,fun growth => liftWays p i all (many growth),included,?_⟩
  exact ⟨fun sound x w t absent => ⟨included x,mt (sound x w t) absent⟩,
    fun law x w t now => Classical.byContradiction fun absent => (law x w t absent).2 now⟩

theorem undatedIdea (h : Ground f) (p : Production f) (i : Ideas f) (q : Scope f Point)
    (dated : X → W → Point → Prop)
    (sound : ∀ y w t, dated y w t → q.present (i.object y) w t)
    {x w t} (absent : ¬ q.present x w t) :
    ∃ g, Root f g ∧ Included p i g x ∧ ¬ dated (i.idea x) w t := by
  obtain ⟨g,r,_,_,_,cost⟩ := byExpression h p i q dated
  have correct : AccurateDates i q dated := fun y v u yes => by
    simpa only [i.faithful] using sound _ _ _ yes
  exact ⟨g,r,cost.mp correct x w t absent⟩

theorem chainOfIdeas (h : Ground f) (q : Scope f Point) (laws : DatedLaws q) (origin : Origin q)
    (i : Ideas f)
    {x : X} (finite : ModeWithGap q x) :
    ∃ seq : Nat → X, seq 0 = i.idea x ∧ ∀ n, seq (n+1) ≠ seq n ∧
      i.aspect (seq n) = i.thought ∧ IdeaOrder f i (seq (n+1)) (seq n) := by
  obtain ⟨chain, start, step⟩ := regress h q laws origin finite
  refine ⟨fun n => i.idea (chain n), congrArg i.idea start, fun n =>
    ⟨?_, i.thinking _, ?_⟩⟩
  · intro same
    exact (step n).2.1 (by simpa only [i.faithful] using congrArg i.object same)
  · simp only [IdeaOrder, i.faithful]
    exact h.cognition _ _ (step n).2.2.2.2

/-- Dated ideas represent occurrences. Formal ideas need not be dated. -/
structure Dating (i : Ideas f) (q : Scope f Point) where
  dated : X → W → Point → Prop
  sound : ∀ y w t, dated y w t → q.present (i.object y) w t
  complete : ∀ x w t, q.present x w t → dated (i.idea x) w t
  realized : ∀ x, ModeWithGap q x → ∀ w t, q.present (i.idea x) w t ↔ dated (i.idea x) w t

def ActualLink (i : Ideas f) (q : Scope f Point) (d : Dating i q)
    (g : X) (w : W) (t : Point) (x y : X) :=
  ModeWithGap q x ∧ q.present x w t ∧ d.dated (i.idea x) w t ∧
  ¬ (∀ v u, d.dated (i.idea x) v u) ∧
  f.cause g (i.idea x) ∧ (∀ a, ¬ q.direct a (i.idea x)) ∧
  i.idea y ≠ i.idea x ∧ q.via y x ∧ f.cause y x ∧
  Path (IdeaOrder f i) (i.idea y) (i.idea x)

theorem timedOrder {C : Type} {p : Production f} {concepts : Concepts f p.express C}
    (h : Ground f) (q : Scope f Point) (laws : DatedLaws q)
    (i : Ideas f) (d : Dating i q)
    (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ x, ModeWithGap q x → ¬ Substance f (i.idea x) ∧ p.express (i.idea x) i.thought)
    {x : X} {w : W} {t : Point} (live : LiveAt q w t) (finite : ModeWithGap q x) (now : q.present x w t) :
    ∃ g, ∃ seq : Nat → X, Root f g ∧ seq 0 = x ∧ ∀ n,
      ActualLink i q d g w t (seq n) (seq (n+1)) ∧
      (∀ role, e.via role (i.idea (seq n)) ↔ role = .inl i.thought) := by
  obtain ⟨g, r, law⟩ := fromRoles h p.articulate p.efficacy concepts pass e
  obtain ⟨seq,start,here,step,_⟩ := regressFromOrigin h q laws live finite now
  refine ⟨g, seq, r, start, fun n => ?_⟩
  obtain ⟨bounded, ne, _, via, edge⟩ := step n
  obtain ⟨mode, expr⟩ := mental _ bounded
  obtain ⟨divine, only⟩ := law _ _ mode expr
  have limited : ¬ (∀ v u, d.dated (i.idea (seq n)) v u) := by
    intro always
    apply bounded.2
    intro v u
    apply Classical.byContradiction
    intro absent
    obtain ⟨_, _, _, missing⟩ := undatedIdea h p i q d.dated d.sound absent
    exact missing (always v u)
  refine ⟨⟨bounded, here n, d.complete _ _ _ (here n), limited, divine,
    fun a direct => limited (fun v u => (d.realized _ bounded v u).mp ((I.p21 h q direct).2.2 laws v u)),
    ?_, via, edge, p7Forward h.cognition i (.edge edge)⟩, only⟩
  exact fun same => ne (by simpa only [i.faithful] using congrArg i.object same)

/-- The cause of a finite thought is itself a thought with a singular
referent. This is a restriction on the types of the sources, not a
postulate of the existence of a causal chain. -/
def ThoughtSources (i : Ideas f) (q : Scope f Point) :=
  ∀ y x, ModeWithGap q x → q.via y (i.idea x) →
    ModeWithGap q (i.object y) ∧ i.idea (i.object y) = y

def ActualIdea (i : Ideas f) (q : Scope f Point) (d : Dating i q)
    (g : X) (w : W) (t : Point) (y : X) :=
  ModeWithGap q y ∧ ModeWithGap q (i.object y) ∧ i.idea (i.object y) = y ∧
  q.present (i.object y) w t ∧ d.dated y w t ∧ i.aspect y = i.thought ∧
  f.cause g y ∧ ∀ a, ¬ q.direct a y

/-- Compare one actual date with a date of absence. Among the
available causes of a relevant idea we can select an idea of a
singular object. A recipient with no live cause passes this test,
so availability still needs an independent argument. -/
def SourceChoice (i : Ideas f) (q : Scope f Point) (w : W) (t : Point) (v : W) (u : Point) :=
  ∀ z, ModeWithGap q z → q.present z w t → ¬ q.present z v u →
    (∃ y, Link q y (i.idea z) ∧ q.present y w t) →
    ∃ y, Link q y (i.idea z) ∧ q.present y w t ∧
      i.idea (i.object y) = y ∧ ModeWithGap q (i.object y)

theorem ThoughtSources.choose {i : Ideas f} {q : Scope f Point}
    (all : ThoughtSources i q) (w v : W) (t u : Point) : SourceChoice i q w t v u := by
  rintro z mode _ _ ⟨y,link,here⟩
  exact ⟨y,link,here,(all y z mode link.2.2.1).symm⟩

/-- Presence transfers in both directions for a singular object.
The II.8 argument for absence uses just the forward realization. -/
theorem Dating.agreement {i : Ideas f} {q : Scope f Point} (d : Dating i q)
    {x : X} (finite : ModeWithGap q x) (v : W) (u : Point) :
    q.present x v u ↔ q.present (i.idea x) v u := by
  rw [d.realized x finite]
  exact ⟨d.complete x v u,fun now => by simpa only [i.faithful] using d.sound _ _ _ now⟩

/-- The object of each selected idea is present now. Any date
missing the first object misses every later idea and its object.
II.7 orders the ideas of the mental causes. It does not convert a
path between objects into immediate causation between ideas. -/
theorem byChoice {C : Type} {p : Production f} {concepts : Concepts f p.express C}
    (h : Ground f) (q : Scope f Point) (laws : DatedLaws q)
    (i : Ideas f) (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    {x : X} {w v : W} {t u : Point}
    (mental : ∀ z, ModeWithGap q z → q.present z w t → ¬ q.present z v u →
      p.express (i.idea z) i.thought)
    (choose : SourceChoice i q w t v u) (live : LiveAt q w t)
    (object : ¬ Substance f x) (idea : ¬ Substance f (i.idea x))
    (absent : ¬ q.present x v u) (now : q.present x w t) :
    ∃ g, ∃ seq : Nat → X, Root f g ∧ seq 0 = i.idea x ∧ ∀ n,
      ActualIdea i q d g w t (seq n) ∧ seq (n+1) ≠ seq n ∧
      q.via (seq (n+1)) (seq n) ∧ f.cause (seq (n+1)) (seq n) ∧
      (∀ role, e.via role (seq n) ↔ role = .inl i.thought) ∧
      IdeaOrder f i (i.idea (seq (n+1))) (i.idea (seq n)) ∧
      ∀ a b, ¬ q.present x a b → ¬ q.present (seq n) a b ∧
        ¬ q.present (i.object (seq n)) a b := by
  have finite : ModeWithGap q x := ⟨object,fun all => absent (all v u)⟩
  obtain ⟨_,_,_,undated⟩ := undatedIdea h p i q d.dated d.sound absent
  have miss := mt (d.realized x finite v u).mp undated
  have startMode : ModeWithGap q (i.idea x) := ⟨idea,fun all => miss (all v u)⟩
  let keep := fun y => q.present y w t ∧ ¬ q.present y v u ∧
    i.idea (i.object y) = y ∧ ModeWithGap q (i.object y)
  have matchDate {y} (ok : keep y) (a b) : q.present (i.object y) a b ↔ q.present y a b := by
    have eq := d.agreement ok.2.2.2 a b
    rwa [ok.2.2.1] at eq
  have origin : OriginOn q keep := by
    intro z mode ok
    rcases live z mode ok.1 with direct | available
    · exact .inl direct
    have pick := choose (i.object z) ok.2.2.2 ((matchDate ok w t).mpr ok.1)
      (mt (matchDate ok v u).mp ok.2.1)
    rw [ok.2.2.1] at pick
    obtain ⟨y,link,here,rest⟩ := pick available
    exact .inr ⟨y,link,here,mt (laws.transmits _ _ link.2.2.1 v u) ok.2.1,rest⟩
  have initial : keep (i.idea x) := by
    exact ⟨(d.agreement finite w t).mp now,miss,by rw [i.faithful],by rwa [i.faithful]⟩
  obtain ⟨s,start,here,steps,trace⟩ := regressFromOrigin h q laws origin startMode initial
  obtain ⟨g,rt,roles⟩ := fromRoles h p.articulate p.efficacy concepts pass e
  refine ⟨g,s,rt,start,fun n => ?_⟩
  obtain ⟨small,ne,_,via,cause⟩ := steps n
  obtain ⟨active,gone,canon,limited⟩ := here n
  have body := (matchDate (here n) w t).mpr active
  have expr := mental _ limited body (mt (matchDate (here n) v u).mp gone)
  have date := d.realized _ limited w t
  have thought := i.thinking (i.object (s n))
  rw [canon] at expr date thought
  obtain ⟨divine,only⟩ := roles _ _ small.1 expr
  refine ⟨⟨small,limited,canon,body,date.mp active,thought,divine,
    fun _ direct => small.2 ((I.p21 h q direct).2.2 laws)⟩,ne,via,cause,only,
    p7Edge h.cognition i cause,?_⟩
  intro a b no
  have missing := trace.2.1 a b (start.symm ▸ mt (d.agreement finite a b).mpr no) n
  exact ⟨missing,mt (matchDate (here n) a b).mp missing⟩

/-- The earlier unrestricted source and expression assumptions
still give the regress at any actual occurrence. -/
theorem p9OfAll {C : Type} {p : Production f} {concepts : Concepts f p.express C}
    (h : Ground f) (q : Scope f Point) (laws : DatedLaws q)
    (i : Ideas f) (d : Dating i q)
    (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ x, ModeWithGap q x → ¬ Substance f (i.idea x) ∧ p.express (i.idea x) i.thought)
    (closed : ThoughtSources i q)
    {x : X} {w : W} {t : Point} (live : LiveAt q w t) (finite : ModeWithGap q x) (now : q.present x w t) :
    ∃ g, ∃ seq : Nat → X, Root f g ∧ seq 0 = i.idea x ∧ ∀ n,
      ActualIdea i q d g w t (seq n) ∧ seq (n+1) ≠ seq n ∧
      q.via (seq (n+1)) (seq n) ∧ f.cause (seq (n+1)) (seq n) ∧
      (∀ role, e.via role (seq n) ↔ role = .inl i.thought) := by
  obtain ⟨v,u,absent⟩ : ∃ v u, ¬ q.present x v u := by
    exact Classical.byContradiction fun no => finite.2 fun v u =>
      Classical.byContradiction fun miss => no ⟨v,u,miss⟩
  obtain ⟨g,s,rt,start,steps⟩ := byChoice (p := p) h q laws i d e pass
    (fun z mode _ _ => (mental z mode).2) (closed.choose w v t u)
    live finite.1 (mental x finite).1 absent now
  refine ⟨g,s,rt,start,fun n => ?_⟩
  obtain ⟨actual,ne,via,edge,role,_⟩ := steps n
  exact ⟨actual,ne,via,edge,role⟩

theorem viaMonism (h : Ground f) {human : X} (a1 : ∃ w, ¬ f.holds w human)
    (constitutes : X → X → Prop)
    (d2 : ∀ x y, constitutes x y → ∀ w, f.holds w x → f.holds w y) :
    ∀ x, Substance f x → ¬ constitutes x human := by
  obtain ⟨w, absent⟩ := a1
  obtain ⟨book⟩ := h.reasons
  exact fun x sub essential => absent (d2 x human essential w
    ((I.p7 f h.cognition book sub (h.realized sub)).2 w))

end Ethica.Proofs.II
