import Ethica.Proofs.Histories

namespace Ethica.Proofs.I

variable {X A W H Act Point : Type} {f : Frame X A W}

structure Order (f : Frame X A W) (H Act : Type) where
  initial : H
  source : H → X
  divine : ∀ w, Divine f (source w)
  law : X → X → Act
  acts : H → X → Act → Prop
  enabled : X → X → Prop
  rule : ∀ w x a, acts w x a ↔ enabled (source w) x ∧ a = law (source w) x
  event : X → Act → X

/-- The earlier functional model is a special case with one test
returning the action itself and no varying input from other actions. -/
def Order.history (o : Order f H Act) : History f H Act where
  initial := o.initial
  source := o.source
  divine := o.divine
  present w x := ∃ a, o.acts w x a
  acts := o.acts
  event := o.event
  precedes w := EventOrder f o.event (o.acts w)

def Order.mechanism (o : Order f H Act) : Mechanism f Act Unit Act where
  test a _ := a
  enabled := o.enabled
  uses _ _ := False
  causal _ _ edge := edge.elim
  answer g x _ _ := o.law g x
  localAnswer _ _ _ _ _ _ := rfl

/-- Failing to occur at some point is independent of D2
limitation in kind. Keep the two predicates separate. -/
def ModeWithGap (q : Scope f Point) (x : X) := ¬ Substance f x ∧ ¬ Unbounded q x

/-- The domain of inquiry may be the entire scope or just those
things present at a fixed point. Causes need only be selected
within that domain, without requiring every cause there. -/
def OriginOn (q : Scope f Point) (keep : X → Prop) :=
  ∀ x, ¬ Substance f x → keep x → (∃ a, q.direct a x) ∨ ∃ y, Link q y x ∧ keep y

def LiveAt (q : Scope f Point) (w : W) (t : Point) :=
  OriginOn q (fun x => q.present x w t)

theorem liveOfRequires {q : Scope f Point} (origin : Origin q) (required : RequiresSource q)
    (w : W) (t : Point) : LiveAt q w t := by
  intro x mode here
  rcases origin x mode with direct | ⟨y,edge⟩
  · exact Or.inl direct
  · exact Or.inr ⟨y,edge,required _ _ edge.2.2.1 w t here⟩

/-- Consequences are considered under the same attribute as the
modification from which they follow. -/
def SameKind (q : Scope f Point) (kind : X → A → Prop) :=
  ∀ y x a, Link q y x → kind x a → kind y a

theorem limitUpstream {q : Scope f Point} {kind : X → A → Prop}
    (same : SameKind q kind) (separate : SeparatesLimits q kind) (record : RecordsLimits q kind)
    {a : A} {x y : X} (edge : Link q y x) (bound : Limited f kind a x) :
    Limited f kind a y := by
  obtain ⟨z,ne,hx,hz,limit⟩ := bound
  obtain ⟨set,ok,yes,no⟩ := separate a x z ne hx hz limit
  have absent : ¬ set y := fun hit => no (ok.2 _ _ edge hit)
  have diff : z ≠ y := fun eq => absent (eq ▸ yes)
  have hy := same _ _ _ edge hx
  exact ⟨z,diff,hy,hz,record _ _ _ diff hy hz set ok yes absent⟩

/-- Interpret causation through the exercise of a power.
Transitivity is an explicit condition on this reading. -/
structure ActCauses (o : History f H Act) : Prop where
  effective : ∀ w x a, o.acts w x a → f.cause x (o.event x a)
  transitive : ∀ z y x, f.cause z y → f.cause y x → f.cause z x

def RegressLaws (q : Scope f Point) (chain : Nat → X) :=
  (∀ kind a, SameKind q kind → SeparatesLimits q kind → RecordsLimits q kind →
    Limited f kind a (chain 0) → ∀ n, Limited f kind a (chain n)) ∧
  (∀ w t, ¬ q.present (chain 0) w t → ∀ n, ¬ q.present (chain n) w t) ∧
  ∀ {Scene Action : Type} (_p : Production f) (o : History f Scene Action), ActCauses o →
    ∃ g, Root f g ∧ ∀ n w act, o.acts w (chain n) act →
      Determines o w (chain (n+1)) (chain n) act ∧ Determines o w g (chain n) act

theorem traceRegress (h : Ground f) {q : Scope f Point} (laws : DatedLaws q)
    {chain : Nat → X} (links : ∀ n, Link q (chain (n+1)) (chain n)) : RegressLaws q chain := by
  refine ⟨?_,?_,?_⟩
  · intro kind a same separate record limit n
    induction n with
    | zero => exact limit
    | succ n ih => exact limitUpstream same separate record (links n) ih
  · intro w t absent n
    induction n with
    | zero => exact absent
    | succ n ih => exact fun yes => ih (laws.transmits _ _ (links n).2.2.1 w t yes)
  · intro Scene Action p o acts
    obtain ⟨g,r,universal⟩ := eventCause h p o
    refine ⟨g,r,fun n w act does => ?_⟩
    have step : Determines o w (chain (n+1)) (chain n) act :=
      ⟨does,acts.transitive _ _ _ (links n).2.2.2 (acts.effective _ _ _ does)⟩
    exact ⟨step,(universal w _ act).1.mp step.1⟩

theorem regressFromOrigin (h : Ground f) (q : Scope f Point) (laws : DatedLaws q)
    {keep : X → Prop} (origin : OriginOn q keep)
    {x : X} (finite : ModeWithGap q x) (here : keep x) :
    ∃ chain : Nat → X, chain 0 = x ∧ (∀ i, keep (chain i)) ∧
      (∀ i, ModeWithGap q (chain i) ∧ Link q (chain (i+1)) (chain i)) ∧ RegressLaws q chain := by
  let M := {y : X // ModeWithGap q y ∧ keep y}
  have step (y : M) : ∃ z : M, Link q z.val y.val := by
    rcases origin y.val y.property.1.1 y.property.2 with ⟨a,direct⟩ | ⟨z,edge,live⟩
    · exact (y.property.1.2 ((p21 h q direct).2.2 laws)).elim
    · exact ⟨⟨z,⟨edge.2.1,fun all => y.property.1.2 ((p22 h q edge).1 laws all)⟩,live⟩,edge⟩
  let seq : Nat → M := Nat.rec (motive := fun _ => M) ⟨x,finite,here⟩
    (fun _ y => Classical.choose (step y))
  have edge (i : Nat) : Link q (seq (i+1)).val (seq i).val := Classical.choose_spec (step (seq i))
  exact ⟨fun i => (seq i).val,rfl,fun i => (seq i).property.2,
    fun i => ⟨(seq i).property.1,edge i⟩,traceRegress h laws edge⟩

theorem regress (h : Ground f) (q : Scope f Point) (laws : DatedLaws q)
    (origin : Origin q) {x : X} (finite : ModeWithGap q x) :
    ∃ chain : Nat → X, chain 0 = x ∧ ∀ i, ModeWithGap q (chain i) ∧
      Link q (chain (i+1)) (chain i) := by
  have choose : OriginOn q (fun _ => True) := by
    intro y mode _
    exact (origin y mode).imp_right fun ⟨z,edge⟩ => ⟨z,edge,trivial⟩
  obtain ⟨chain,start,_,step,_⟩ := regressFromOrigin h q laws choose finite trivial
  exact ⟨chain,start,step⟩

def Actual (o : Order f H Act) (w : H) (x : X) := ∃ a, o.acts w x a

def Realizes (p : Production f) (o : Order f H Act) :=
  ∀ g x, Follows p g x → o.enabled g x

theorem Order.operation {p : Production f} {o : Order f H Act} (real : Realizes p o) :
    Operation p o.history o.mechanism where
  law w x a := (o.rule w x a).trans ⟨fun ⟨en,eq⟩ => ⟨en,fun _ => eq⟩,
    fun ⟨en,fit⟩ => ⟨en,fit ()⟩⟩
  realizes := real
  represent g x _ _ := ⟨o.law g x,fun _ => rfl⟩
  separate _ _ same := same ()
  manifest _ _ yes := yes

theorem uniqueActions (h : Ground f) (p : Production f) (o : Order f H Act) (real : Realizes p o) :
    ∃ g, Root f g ∧ ∀ w x, ∃ a, Determines o.history w g x a ∧ ∀ b, o.acts w x b → b = a := by
  obtain ⟨g,r,all⟩ := totalOperation h p (Order.operation real)
  exact ⟨g,r,fun w x => (all w x).2⟩

theorem fixedActions (h : Ground f) (p : Production f) (o : Order f H Act) (real : Realizes p o) :
    ∃ g, Root f g ∧ ∀ x, ∃ a, ∀ w, Determines o.history w g x a ∧ ∀ b, o.acts w x b → b = a := by
  obtain ⟨g,r,all⟩ := globalOrder h p (Order.operation real)
    (fun ⟨_,edges⟩ => edges 0) (fun _ => rfl)
  exact ⟨g,r,all.1⟩

/-- Once an Order realizes all formal consequences, the old class
of action records is exactly the total invariant deterministic ones.
The reconstruction here has no explanatory force. -/
theorem functionalIff (h : Ground f) (p : Production f) (t : History f H Act) :
    (∃ o : Order f H Act, Realizes p o ∧ o.source = t.source ∧ o.acts = t.acts) ↔
    PartI.Determinate t.acts ∧ PartI.Invariant t.acts := by
  constructor
  · rintro ⟨o,real,_,eq⟩
    rw [← eq]
    obtain ⟨_,_,fixed⟩ := fixedActions h p o real
    constructor
    · intro w x
      obtain ⟨a,act⟩ := fixed x
      exact ⟨a,(act w).1.1,(act w).2⟩
    · intro w v x a actual
      obtain ⟨b,act⟩ := fixed x
      rw [(act w).2 a actual]
      exact (act v).1.1
  · rintro ⟨det,inv⟩
    let law := fun (_ : X) x => Classical.choose (det t.initial x)
    have rule (w x a) : t.acts w x a ↔ True ∧ a = law (t.source w) x := by
      obtain ⟨here,unique⟩ := Classical.choose_spec (det t.initial x)
      exact ⟨fun act => ⟨trivial,unique _ (inv w t.initial x a act)⟩,
        fun ⟨_,eq⟩ => eq.symm ▸ inv t.initial w x _ here⟩
    exact ⟨⟨t.initial,t.source,t.divine,law,t.acts,fun _ _ => True,rule,t.event⟩,
      fun _ _ _ => trivial,rfl,rfl⟩

theorem thingContent (h : Ground f) {Idea : Type} (understands : Idea → Prop) (object : Idea → X)
    (a6 : ∀ i, understands i → ∃ w, f.holds w (object i)) :
    ∃ g, Root f g ∧ ∀ i, understands i →
      (∃ w, f.holds w (object i)) ∧
      ((object i = g ∧ ∃ a, f.has g a) ∨ ModeOf f (object i) g) := by
  obtain ⟨g, r⟩ := root h
  refine ⟨g, r, fun i known => ⟨a6 i known, ?_⟩⟩
  rcases h.classification (object i) with sub | ⟨s, mode⟩
  · exact Or.inl ⟨r.1.2 _ sub, h.endowed g r.1.1.1⟩
  · exact Or.inr (r.1.2 s mode.1 ▸ mode)

structure Presentation (X A Content : Type) where
  thing : X → Content
  aspect : X → A → Content

variable {Content : Type}

def InNature (f : Frame X A W) (d : Presentation X A Content) (y : Content) :=
  ∃ s w, f.holds w s ∧
    (y = d.thing s ∨ (Substance f s ∧ ∃ a, f.has s a ∧ y = d.aspect s a))

def About (f : Frame X A W) (d : Presentation X A Content) (g : X) (y : Content) :=
  (∃ a, f.has g a ∧ y = d.aspect g a) ∨ (∃ x, ModeOf f x g ∧ y = d.thing x)

def ThroughAttribute (f : Frame X A W) (d : Presentation X A Content) :=
  ∀ s, Substance f s → ∃ a, f.has s a ∧ d.thing s = d.aspect s a

/-- When the formal domain includes uninstantiated modes, the
converse requires an actual presentation of the mode somewhere. -/
def RealContent (f : Frame X A W) (d : Presentation X A Content) (g : X) (y : Content) :=
  (∃ a, f.has g a ∧ y = d.aspect g a) ∨
    ∃ x w, ModeOf f x g ∧ f.holds w x ∧ y = d.thing x

theorem realAbout (d : Presentation X A Content) {g : X} {y : Content} :
    RealContent f d g y → About f d g y := by
  rintro (aspect | ⟨x,_,mode,_,item⟩)
  · exact Or.inl aspect
  · exact Or.inr ⟨x,mode,item⟩

/-- Stronger identity of presentation labels, independent of the
D4 analysis of intellectual content in I.30. -/
theorem literalRange (h : Ground f) (d : Presentation X A Content) (via : ThroughAttribute f d) :
    ∃ g, Root f g ∧ ∀ understands : Content → Prop,
      (∀ y, understands y → InNature f d y) ↔ (∀ y, understands y → RealContent f d g y) := by
  obtain ⟨g,r⟩ := root h
  refine ⟨g,r,fun understands => ⟨?_,?_⟩⟩
  · intro corresponds y known
    obtain ⟨s,w,here,item | ⟨sub,a,attr,item⟩⟩ := corresponds y known
    · rcases h.classification s with sub | ⟨t,mode⟩
      · obtain ⟨a,attr,viaA⟩ := via s sub
        rw [← r.1.2 s sub]
        exact Or.inl ⟨a,attr,item.trans viaA⟩
      · exact Or.inr ⟨s,w,r.1.2 t mode.1 ▸ mode,here,item⟩
    · subst y
      rw [r.1.2 s sub] at attr ⊢
      exact Or.inl ⟨a,attr,rfl⟩
  · intro classified y known
    rcases classified y known with ⟨a,attr,same⟩ | ⟨x,w,_,here,same⟩
    · obtain ⟨w,here⟩ := h.realized r.1.1.1
      exact ⟨g,w,here,Or.inr ⟨r.1.1.1,a,attr,same⟩⟩
    · exact ⟨x,w,here,Or.inl same⟩

/-- A1 makes the usual premise about a particular thought exactly
as strong as denying that it is a substance. Merely calling the
operation determinate would leave this step open. -/
theorem otherConceptIff (a1 : A1 f) (x : X) :
    (∃ y, y ≠ x ∧ f.needs x y) ↔ ¬ Substance f x := by
  refine ⟨fun ⟨y,ne,need⟩ sub => ne (sub.2 y need),fun non => ?_⟩
  obtain ⟨s,mode⟩ := (a1 x).resolve_left non
  exact ⟨s,Ne.symm mode.2.1,mode.2.2.2⟩

/-- A gap in presence supplies an independent reason for the
distinction in the human case. I.7 applies only to the putative
substance, so the thought itself need never be present. -/
theorem otherConceptOfGap (h : Ground f) {x : X} (gap : ∃ w, ¬ f.holds w x) :
    ∃ y, y ≠ x ∧ f.needs x y := by
  apply (otherConceptIff h.classification x).mpr
  obtain ⟨book⟩ := h.reasons
  obtain ⟨w,absent⟩ := gap
  exact fun sub => absent ((p7 f h.cognition book sub (h.realized sub)).2 w)

/-- Classification once a distinct requirement is known. I.32 uses
only this step. The argument for a particular act is in ThoughtForm. -/
theorem modeOfRequirement (h : Ground f) {x : X} (thinking : ∃ y, y ≠ x ∧ f.needs x y) :
    ∃ g, Root f g ∧ ModeOf f x g ∧ ¬ Substance f x := by
  have notSub := (otherConceptIff h.classification x).mp thinking
  obtain ⟨g, r⟩ := root h
  obtain ⟨s, mode⟩ := (h.classification x).resolve_left notSub
  exact ⟨g, r, r.1.2 s mode.1 ▸ mode, notSub⟩

/-- D7 includes a requirement on existence as well as one on action.
The second condition tests every determination of an actual act. -/
def FreeCause (t : History f H Act) (x : X) :=
  FromItself f x ∧ ∀ w y a, Determines t w y x a → y = x

def ConstrainedBy (t : History f H Act) (x y : X) :=
  y ≠ x ∧ f.cause y x ∧ ∀ w, Settled t y w x

theorem excludesFreedom {t : History f H Act} {x y : X} (other : ConstrainedBy t x y) :
    ¬ FreeCause t x := by
  obtain ⟨a,det,_⟩ := (other.2.2 t.initial).2
  exact fun own => other.1 (own.2 _ _ a det)

/-- Interpret the attribute of thought by a class of modes. Require
its membership to pass to mediators, and its immediate instances
to arise directly only through the designated attribute. -/
structure Thought (q : Scope f Point) (a : A) where
  thinking : X → Prop
  prior : ∀ y x, Link q y x → thinking x → thinking y
  first : ∀ b x, q.direct b x → thinking x → b = a

theorem identifiesAspect {q : Scope f Point} {a b : A} (d : Thought q a)
    {x : X} (thinks : d.thinking x) (why : FromAttribute q b x) : b = a := by
  have path := (traceAttribute q b x).mp why
  clear why
  induction path with
  | first rule => exact d.first _ _ rule thinks
  | next _ edge ih => exact ih (d.prior _ _ edge thinks)

/-- When the event is the very mode whose activity we record,
a cause of that mode is already a cause of the event. For distinct
events it suffices that the actor produces them and causation
composes through this actor. No other middle terms are tested. -/
def ActingAt (t : History f H Act) (x : X) :=
  (∀ w a, t.acts w x a → t.event x a = x) ∨
  ((∀ w a, t.acts w x a → f.cause x (t.event x a)) ∧
    ∀ y z, f.cause y x → f.cause x z → f.cause y z)

theorem ActCauses.atActor {t : History f H Act} (law : ActCauses t) (x : X) :
    ActingAt t x :=
  .inr ⟨fun w => law.effective w x,fun y z => law.transitive y x z⟩

theorem ActingAt.determines {t : History f H Act} {x y : X} (law : ActingAt t x)
    (cause : f.cause y x) {w : H} {a : Act} (does : t.acts w x a) :
    Determines t w y x a := by
  refine ⟨does,?_⟩
  rcases law with same | ⟨effective,compose⟩
  · rw [same w a does]
    exact cause
  · exact compose _ _ cause (effective _ _ does)

/-- Once actions are settled, a cause of the actor constrains its
activity precisely when it also causes each recorded event. -/
theorem constrainedIff {t : History f H Act} {g x y : X}
    (settled : ∀ w, Settled t g w x) (ne : y ≠ x) (cause : f.cause y x) :
    ConstrainedBy t x y ↔ ∀ w a, t.acts w x a → f.cause y (t.event x a) := by
  constructor
  · intro driven w a does
    obtain ⟨b,det,only⟩ := (driven.2.2 w).2
    rw [only a does]
    exact det.2
  · intro events
    refine ⟨ne,cause,fun w => ?_⟩
    obtain ⟨live,a,does,unique⟩ := settled w
    exact ⟨live,a,⟨does.1,events w a does.1⟩,unique⟩

def WillRoutes (t : History f H Act) (g x : X) (q : Scope f Point) :=
  (∀ {keep : X → Prop}, DatedLaws q → OriginOn q keep → (∀ y, keep y → ActingAt t y) →
    keep x → ¬ Unbounded q x →
    ∃ seq : Nat → X, seq 0 = x ∧ ∀ n, ModeWithGap q (seq n) ∧
      Link q (seq (n+1)) (seq n) ∧ ConstrainedBy t (seq n) (seq (n+1))) ∧
  (FromNature q g x → ∀ a (d : Thought q a), d.thinking x →
    EternalAspect f g a ∧ Consequence q a x ∧
      (q.direct a x ∨ ∃ y, d.thinking y ∧ Link q y x ∧ Consequence q a y))

/-- The verdict on freedom does not presuppose that a date gap and
derivability from the whole nature exhaust the cases. -/
theorem willInHistories {K V : Type} {t : History f H Act} {m : Mechanism f Act K V}
    (h : Ground f) (p : Production f) (op : Operation p t m)
    {will : X} (thinking : ∃ y, y ≠ will ∧ f.needs will y) :
    ∃ g, Root f g ∧ ConstrainedBy t will g ∧ ¬ FreeCause t will ∧
      ¬ FromItself f will ∧ ∀ q : Scope f Point, WillRoutes t g will q := by
  obtain ⟨g,r,mode,non⟩ := modeOfRequirement h thinking
  obtain ⟨s,rs,caused⟩ := p18 h p
  obtain ⟨w₀,_⟩ := h.existing
  obtain ⟨u,ru,settled⟩ := totalOperation h p op
  rw [r.1.2 s rs.1.1.1] at caused
  rw [r.1.2 u ru.1.1.1] at settled
  have other : ConstrainedBy t will g := ⟨Ne.symm mode.2.1,(caused will).1,fun w => settled w will⟩
  refine ⟨g,r,other,excludesFreedom other,directProduct24 w₀ h.cognition other.2.1 other.1,
    fun q => ⟨?_,?_⟩⟩
  · intro keep dates origin acts here gap
    obtain ⟨seq,start,kept,steps,_⟩ := regressFromOrigin h q dates origin (x := will) ⟨non,gap⟩ here
    refine ⟨seq,start,fun n => ⟨(steps n).1,(steps n).2,?_⟩⟩
    have edge := (steps n).2
    apply (constrainedIff (fun w => settled w (seq n)) edge.1 edge.2.2.2).mpr
    exact fun _ _ does => ((acts _ (kept n)).determines edge.2.2.2 does).2
  · intro eternal a d thinks
    obtain ⟨_,b,aspect,all,step⟩ := p23 h q mode eternal
    have eq := identifiesAspect d thinks all.1
    subst b
    exact ⟨aspect,all,step.imp_right fun ⟨y,_,link,prior⟩ =>
      ⟨y,d.prior y will link thinks,link,prior⟩⟩

/-- Audit the initial premise of I.32 against its positive verdict.
A4 gives the reverse direction without any inference from a lack
of freedom to the existence of a determiner. -/
theorem willCost {K V : Type} {t : History f H Act} {m : Mechanism f Act K V}
    (h : Ground f) (p : Production f) (op : Operation p t m) (x : X) :
    (∃ y, y ≠ x ∧ f.needs x y) ↔ ∃ g, Root f g ∧ ConstrainedBy t x g := by
  constructor
  · intro other
    obtain ⟨g,r,driven,_⟩ := willInHistories (Point := Unit) h p op other
    exact ⟨g,r,driven⟩
  · rintro ⟨g,_,driven⟩
    exact ⟨g,driven.1,h.cognition g x driven.2.1⟩

/-- The previous unrestricted finite route follows by retaining
every mode and using global composition. -/
theorem WillRoutes.unrestricted {t : History f H Act} {g x : X} {q : Scope f Point}
    (routes : WillRoutes t g x q) (dates : DatedLaws q) (origin : Origin q)
    (acts : ActCauses t) (gap : ¬ Unbounded q x) :
    ∃ seq : Nat → X, seq 0 = x ∧ ∀ n, ModeWithGap q (seq n) ∧
      Link q (seq (n+1)) (seq n) ∧ ConstrainedBy t (seq n) (seq (n+1)) :=
  routes.1 (keep := fun _ => True) dates
    (fun y ns _ => (origin y ns).imp_right fun ⟨z,edge⟩ => ⟨z,edge,trivial⟩)
    (fun y _ => acts.atActor y) trivial gap

def Power (f : Frame X A W) (g : X) := f.cause g

theorem causalProfile (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ Power f g = Follows p g := by
  obtain ⟨g, r, law, _⟩ := p17 h p.express p.articulate
  refine ⟨g, r, funext fun x => propext ⟨law x, ?_⟩⟩
  rintro ⟨a, has, expr⟩
  exact p.efficacy g x a r.1.1.1 has expr

theorem recoverProfile (express : X → A → Prop) :
    Function.Injective (Effects express) ↔ Distinctive express := by
  constructor
  · intro recover a
    apply Classical.byContradiction
    intro missing
    have same : Effects express (fun _ => True) = Effects express (fun b => a ≠ b) := by
      funext x
      apply propext
      constructor
      · rintro ⟨b, _, occurs⟩
        by_cases eq : a = b
        · subst b
          apply Classical.byContradiction
          intro none
          exact missing ⟨x, occurs, fun b h =>
            Classical.byContradiction fun ne => none ⟨b, ne, h⟩⟩
        · exact ⟨b, eq, occurs⟩
      · rintro ⟨b, _, occurs⟩
        exact ⟨b, trivial, occurs⟩
    exact (Eq.mp (congrFun (recover same) a) trivial) rfl
  · intro distinct first second same
    funext a
    obtain ⟨x, own, only⟩ := distinct a
    have test (profile : A → Prop) : Effects express profile x ↔ profile a := by
      constructor
      · rintro ⟨b, has, h⟩
        exact (only b h).symm ▸ has
      · exact fun has => ⟨a, has, own⟩
    exact propext ((test first).symm.trans ((iff_of_eq (congrFun same x)).trans (test second)))

end Ethica.Proofs.I
