import Ethica.Proofs.ObservedChains
import Ethica.Proofs.Conatus
import Ethica.Proofs.ConstitutiveDates
import Ethica.Proofs.Volition

namespace Ethica.Proofs.III

open I II PartII

variable {X A W H Act K V C O B S T : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {d : Concepts f p.express C} {r : CausalAccount f}
  {m : Mechanism f Act K V} {t : History f H Act} {body x y : X} {a b : A}

namespace BodilyDetermination

/-- Hold fixed all the other inputs used by this test. The responsive
ones may change together. The alternatives are inputs to one law,
without assuming that both are recorded histories. -/
def changes (m : Mechanism f Act K V) (sources : X → Prop) (y : X) :=
  ∃ g, Root f g ∧ ∃ k u v,
    (∀ z j, m.uses (z,j) (y,k) → ¬ sources z → ∀ value, u z j value ↔ v z j value) ∧
    m.answer g y k u ≠ m.answer g y k v

/-- An inventory suffices to calculate a test if inputs whose
sources can be formed with it suffice to fix the answer. -/
def calculates (d : Concepts f p.express C) (m : Mechanism f Act K V)
    (y : X) (stock : C ⊕ Referent X A → Prop) :=
  ∀ g, Root f g → ∀ k u v,
    (∀ z j, m.uses (z,j) (y,k) → d.form z stock → ∀ value, u z j value ↔ v z j value) →
    m.answer g y k u = m.answer g y k v

/-- The interpretive step. Each resource dispensable for forming
a mode can be left out of some calculation of that mode's responses.
No demand on unused causal edges or on other modes' resources. -/
def executable (d : Concepts f p.express C) (m : Mechanism f Act K V) (y : X) :=
  ∀ c, (∃ stock, d.form y stock ∧ ¬ stock c) →
    ∃ stock, calculates d m y stock ∧ ¬ stock c

theorem byCalculation (run : ∀ stock, d.form y stock → calculates d m y stock) :
    executable d m y := by
  rintro _ ⟨stock,form,lacks⟩
  exact ⟨stock,run stock form,lacks⟩

/-- The law of the mechanism turns an effective variation into a
causal edge. A causal edge need not affect any answer. -/
theorem edge {sources : X → Prop} (effect : changes m sources y) :
    ∃ z, sources z ∧ f.cause z y := by
  obtain ⟨_,_,_,_,_,fixed,diff⟩ := effect
  apply Classical.byContradiction
  intro none
  exact diff (m.localAnswer _ _ _ _ _ (fun z j use =>
    fixed z j use (fun mem => none ⟨z,mem,m.causal _ _ use⟩)))

/-- Whatever resource every changed mode needs is indispensable
for forming the target. This is a conclusion about the responses
of this target, without preservation along all conceptual edges. -/
theorem necessary {sources : X → Prop} {c : C ⊕ Referent X A}
    (run : executable d m y) (effect : changes m sources y)
    (need : ∀ z, sources z → Requires d z c) : Requires d y c := by
  intro stock form
  apply Classical.byContradiction
  intro missing
  obtain ⟨other,works,lacks⟩ := run c ⟨stock,form,missing⟩
  obtain ⟨g,rt,k,u,v,fixed,diff⟩ := effect
  exact diff (works g rt k u v (fun z j use ready =>
    fixed z j use (fun mem => lacks (need z mem _ ready))))

/-- II.6 first provides the required key of each source. Apply
II.6 again to the resulting possible role at the target. Even a
simultaneous change of an entire class of inputs is covered. -/
theorem oneAspect (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    {sources : X → Prop} (source : ∀ z, sources z → ¬ Substance f z ∧ p.express z a)
    (mode : ¬ Substance f y) (form : p.express y b)
    (run : executable d m y) (effect : changes m sources y) : a = b := by
  obtain ⟨_,_,roles⟩ := II.fromRoles h p.articulate p.efficacy d pass explain
  have keyNeeded (z) (member : sources z) : Requires d z (key d a) :=
    explain.a4 (.inl a) z (((roles z a (source z member).1 (source z member).2).2 _).mpr rfl)
  obtain ⟨other,via⟩ := (possibleRole d explain y (.inl a)).mpr (necessary run effect keyNeeded)
  obtain ⟨_,_,rule⟩ := II.fromRoles h p.articulate p.efficacy d pass other
  exact Sum.inl.inj (((rule y b mode form).2 _).mp via)

/-- The exclusion of direct control also constrains the acts that
can occur under the law. There is no requirement that actions be
uniquely identified by their answers. -/
theorem actsIff (law : Governed t m) {sources : X → Prop} (none : ¬ changes m sources y)
    (h : Ground f) (w v : H)
    (same : ∀ k z j, m.uses (z,j) (y,k) → ¬ sources z →
      ∀ value, Readout t m w z j value ↔ Readout t m v z j value) :
    ∀ act, t.acts w y act ↔ t.acts v y act := by
  obtain ⟨g,rt⟩ := root h
  have left := rt.1.2 _ (t.divine w).1
  have right := rt.1.2 _ (t.divine v).1
  have agree (k) : m.answer g y k (Readout t m w) = m.answer g y k (Readout t m v) :=
    Classical.byContradiction fun diff => none ⟨g,rt,k,_,_,same k,diff⟩
  intro act
  rw [law,law]
  unfold I.Fits
  simp only [left,right,agree]

def modes (p : Production f) (a : A) (z : X) := ¬ Substance f z ∧ p.express z a

/-- A variation produced by modes cannot be a variation they
produce in a substance. I.6 settles this case without any claim
about how long the recipient exists. -/
theorem changedMode (h : Ground f) {sources : X → Prop}
    (source : ∀ z, sources z → ¬ Substance f z) (effect : changes m sources y) :
    ¬ Substance f y := by
  obtain ⟨z,mem,cause⟩ := edge effect
  intro sub
  exact I.p6 f h.cognition (source := z) sub (fun eq => source z mem (eq.symm ▸ sub)) cause

/-- III.2 for any two distinct attributes, prior to identifying
the bearer of the mind and body. -/
theorem excludes (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    (form : p.express y b) (run : executable d m y) (ne : a ≠ b) :
    ¬ changes m (modes p a) y := by
  intro effect
  have mode := changedMode h (fun _ mem => mem.1) effect
  exact ne (oneAspect h pass explain (fun _ mem => mem) mode form run effect)

/-- Specialize a class exclusion once the actor is known to be a mode. -/
theorem member (mode : modes p a x) (none : ¬ changes m (modes p a) y) :
    ¬ changes m (· = x) y := by
  rintro ⟨g,rt,k,u,v,fixed,ne⟩
  exact none ⟨g,rt,k,u,v,fun z j use outside => fixed z j use
    (fun eq => outside (eq.symm ▸ mode)),ne⟩

/-- A gap in the Frame still suffices independently of any calendar. -/
theorem particular (h : Ground f) (form : p.express x a)
    (absent : ∃ w, ¬ f.holds w x) (none : ¬ changes m (modes p a) y) :
    ¬ changes m (· = x) y :=
  member ⟨(otherConceptIff h.classification x).mp (otherConceptOfGap h absent),form⟩ none

/-- For inputs to this recipient, an omitted resource can still be
omitted after supplying all the other resources. Upward closure of
formation suffices. No assumption on inventories at other sources. -/
def enlargement (d : Concepts f p.express C) (m : Mechanism f Act K V) (y : X) :=
  ∀ z j k, m.uses (z,j) (y,k) → ∀ c, ¬ Requires d z c → d.form z (· ≠ c)

/-- If the actual input list consists of modes and admits enlargement,
the calculation premise has exactly the force of excluding every
rival attribute. A group may change its inputs jointly. -/
theorem calculationIff (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    (form : p.express y b) (inputs : ∀ z j k, m.uses (z,j) (y,k) → ¬ Substance f z)
    (more : enlargement d m y) :
    executable d m y ↔ ∀ a, a ≠ b → ¬ changes m (modes p a) y := by
  refine ⟨fun run _ => excludes h pass explain form run,?_⟩
  rintro none c ⟨stock,formed,missing⟩
  refine ⟨(· ≠ c),?_,fun ne => ne rfl⟩
  intro g rt k u v fixed
  apply Classical.byContradiction
  intro diff
  have effect : changes m (fun z => ¬ Substance f z ∧ Requires d z c) y := by
    refine ⟨g,rt,k,u,v,?_,diff⟩
    intro z j used outside
    exact fixed z j used (more z j k used c (fun req => outside ⟨inputs z j k used,req⟩))
  obtain ⟨z,⟨mode,need⟩,_⟩ := edge effect
  obtain ⟨a,expr⟩ := p.articulate z g rt.1.1.1 (rt.2 _).1
  have name := requiredKey h d pass mode expr need
  have prior : a ≠ b := by
    intro eq
    obtain ⟨_,_,roles⟩ := II.fromRoles h p.articulate p.efficacy d pass explain
    have my := changedMode h (fun _ mem => mem.1) effect
    rw [name,eq] at missing
    exact missing (explain.a4 (.inl b) y (((roles y b my form).2 _).mpr rfl) stock formed)
  apply none a prior
  refine ⟨g,rt,k,u,v,?_,diff⟩
  intro x j used outside
  apply fixed x j used
  apply more x j k used
  intro req
  have mx := inputs x j k used
  obtain ⟨l,own⟩ := p.articulate x g rt.1.1.1 (rt.2 _).1
  have equal := name.symm.trans (requiredKey h d pass mx own req)
  have same := pass.recognizes x l mx own a (Sum.inl.inj equal)
  exact outside ⟨mx,same.symm ▸ own⟩

/-- To recover the old claim about a bare edge one must rule out
edges that make no difference even in a separate input test. -/
theorem bareEdge (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    (left : modes p a x) (right : modes p b y) (ne : a ≠ b)
    (run : executable d m y) (effective : f.cause x y → changes m (· = x) y) :
    ¬ f.cause x y := by
  intro cause
  exact ne (oneAspect h pass explain (fun z (eq : z = x) => eq.symm ▸ left) right.1 right.2 run
    (effective cause))

/-- A declared edge from one of the selected modes to something
outside the class may be inert. Remove just those edges. -/
def withoutControl (group : X → Prop) (uses : X × K → X × K → Prop) (s e : X × K) :=
  uses s e ∧ (¬ group e.1 → ¬ group s.1)

def confined (m : Mechanism f Act K V) (group : X → Prop) :=
  ∀ y, ¬ group y → ¬ changes m group y

/-- Apply III.2 along a chain. No partition into just two attributes
is needed, and no calculation law inside the excluded class is used. -/
theorem confinement (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    (run : ∀ y, ¬ modes p a y → executable d m y) : confined m (modes p a) := by
  intro y out effect
  have mode := changedMode h (fun _ mem => mem.1) effect
  obtain ⟨g,rt⟩ := root h
  obtain ⟨b,form⟩ := p.articulate y g rt.1.1.1 (rt.2 y).1
  exact excludes (a := a) h pass explain form (run y out) (fun eq => out ⟨mode,eq.symm ▸ form⟩) effect

variable {group : X → Prop} {g : X}

/-- Only genuine roots supply histories. Fix that source to give
a local answer law even at unused source names. -/
def restricted (rt : Root f g) (law : confined m group) : Mechanism f Act K V :=
  { m with
    uses := withoutControl group m.uses
    causal := fun _ _ use => m.causal _ _ use.1
    answer := fun _ => m.answer g
    localAnswer := by
      intro _ y k u v fixed
      by_cases inside : group y
      · exact m.localAnswer g y k u v
          (fun z j use => fixed z j ⟨use,fun no => (no inside).elim⟩)
      · exact Classical.byContradiction fun diff => law y inside
          ⟨g,rt,k,u,v,fun z j use outside => fixed z j ⟨use,fun _ => outside⟩,diff⟩ }

theorem preserve (h : Ground f) (op : Operation p t m) (rt : Root f g)
    (law : confined m group) : Operation p t (restricted rt law) := by
  obtain ⟨u,r,_,range,_⟩ := I.p16 h p.express
  rw [rt.1.2 _ r.1.1.1] at range
  refine ⟨?_,op.realizes,fun _ x _ => op.represent g x
    (op.realizes g x (range.mp p.articulate x)),op.separate,op.manifest⟩
  intro w x act
  rw [op.law]
  unfold I.Fits
  rw [rt.1.2 _ (t.divine w).1]
  rfl

/-- Different recorded acts outside the group require a whole
regress of varying inputs outside it. The original graph may also
contain paths through the group, including infinite ones. -/
theorem traceOutside (h : Ground f) (op : Operation p t m) (law : confined m group)
    (outside : ¬ group x) {w v : H} {left right : Act} (one : t.acts w x left)
    (two : t.acts v x right) (diff : left ≠ right) :
    ∃ chain : Nat → X × K, (chain 0).1 = x ∧ ∀ n,
      ¬ group (chain n).1 ∧ m.uses (chain (n+1)) (chain n) ∧ Varies t m w v (chain n) := by
  obtain ⟨g,rt⟩ := root h
  obtain ⟨chain,start,links⟩ := traceActs h p (preserve h op rt law) one two diff
  have out (n) : ¬ group (chain n).1 := by
    induction n with
    | zero => rwa [start]
    | succ n ih => exact (links n).1.2 ih
  exact ⟨chain,start,fun n => ⟨out n,(links n).1.1,(links n).2⟩⟩

/-- I.33's observation criterion, now for laws on the original graph
that exclude control by the specified class. An omitted chain can
still carry two histories via the construction of ObservedChains. -/
theorem confinedCoverageIff (h : Ground f) (p : Production f) (group : X → Prop)
    (uses : X × K → X × K → Prop) (causal : ∀ s e, uses s e → f.cause s.1 e.1)
    (seen : X × K → Prop) (x : X) :
    Covers (withoutControl group uses) seen x ↔
      ∀ {S B D : Type} (u : History f S B) (l : Mechanism f B K D),
        l.uses = uses → Operation p u l → confined l group →
        ∀ w v, I.record u l seen w = I.record u l seen v →
          ∀ a b, u.acts w x a → u.acts v x b → a = b := by
  constructor
  · rintro cover S B D u l rfl op law w v same a b one two
    obtain ⟨_,rt⟩ := root h
    exact fromRecord h p (preserve h op rt law) cover same one two
  · intro all
    apply (coverageIff h p _ (fun s e edge => causal s e edge.1) seen x).mpr
    intro S B D u l edges op
    let expanded : Mechanism f B K D := { l with
      uses := uses
      causal := causal
      localAnswer := fun g y k a b fixed => l.localAnswer g y k a b
        (fun z j use => fixed z j ((show withoutControl group uses (z,j) (y,k) by rwa [← edges]).1)) }
    have still : Operation p u expanded :=
      ⟨op.law,op.realizes,op.represent,op.separate,op.manifest⟩
    have law : confined expanded group := by
      rintro y out ⟨g,_,k,a,b,fixed,diff⟩
      apply diff
      apply l.localAnswer
      intro z j use
      rw [edges] at use
      exact fixed z j use.1 (use.2 out)
    exact all u expanded rfl still law

/-- The motion and rest argument. In a live regress, if the
selected singular causes really affect their targets' tests, each
earlier cause of an extended mode must itself be extended. Only
the extended targets need executable laws. -/
theorem movement (h : Ground f) (pass : Passage d) (explain : ExplanationBy d)
    {q : Scope f T} (laws : DatedLaws q) {w : W} {t : T} (live : LiveAt q w t)
    (finite : ModeWithGap q x) (present : q.present x w t) (expressed : p.express x a)
    (run : ∀ y, ModeWithGap q y → q.present y w t → p.express y a → executable d m y)
    (active : ∀ y z, ModeWithGap q y → q.present y w t → p.express y a → Link q z y →
      changes m (· = z) y) :
    ∃ chain : Nat → X, chain 0 = x ∧ ∀ n,
      q.present (chain n) w t ∧ modes p a (chain n) ∧ Link q (chain (n+1)) (chain n) ∧
      changes m (· = chain (n+1)) (chain n) := by
  obtain ⟨chain,start,here,links,_⟩ := I.regressFromOrigin h q laws live finite present
  obtain ⟨g,rt⟩ := root h
  have follows (n) (form : p.express (chain n) a) :=
    active _ _ (links n).1 (here n) form (links n).2
  have each (n) : p.express (chain n) a := by
    induction n with
    | zero => exact start.symm ▸ expressed
    | succ n ih =>
      obtain ⟨b,expr⟩ := p.articulate (chain (n+1)) g rt.1.1.1 (rt.2 _).1
      have one : b = a := oneAspect h pass explain
        (fun z (eq : z = chain (n+1)) => eq.symm ▸ And.intro (links (n+1)).1.1 expr)
        (links n).1.1 ih (run _ (links n).1 (here n) ih) (follows n ih)
      exact one ▸ expr
  exact ⟨chain,start,fun n => ⟨here n,⟨(links n).1.1,each n⟩,(links n).2,follows n (each n)⟩⟩

/-- The same individual and the same dates under two attributes.
II.7 concerns the objective order of the ideas, separately from
which formal inputs can affect the act of thinking. -/
theorem parallel (h : Ground f) {q : Scope f T} (dates : Dating i q)
    (ext : i.aspect x = i.extension) (finite : ModeWithGap q x)
    (analysis : FiniteAnalysis f (· = x)) :
    Form.bearer i (i.idea x) = Form.bearer i x ∧
    (∀ w u, q.present x w u ↔ q.present (i.idea x) w u) ∧
    ∀ z, Path f.cause z x ↔ Path (IdeaOrder f i) (i.idea z) (i.idea x) :=
  ⟨(Form.underlying ext 1).trans (Form.underlying ext 0).symm,
    SecondOrder.sameDate dates finite,fun z => II.byAnalysis h.cognition i analysis z x rfl⟩

/-- The decree in the scholium, first by subject matter. Whenever
the disposition occurs, some act answers its question. This does
not single out which act answers. -/
theorem someDecree (a : Acts i T S) (prior : a.RequiresIdea) (decides : a.Decides)
    {v : X} (will : a.will v) (dates : IdeaEvents.agrees i (a.topic v)) :
    ∀ w, (∃ u, a.will u ∧ a.topic u = a.topic v ∧ f.holds w u) ↔ f.holds w (a.topic v) := by
  intro w
  rw [← dates w]
  constructor
  · rintro ⟨u,act,eq,here⟩
    rw [← eq]
    exact prior u act (.inl w) here
  · exact decides v will (.inl w)

/-- For a particular decree, it suffices that every other answer
on this topic occur only when this one does. Compare existence in
states alone, without requiring agreement on conception tests. -/
theorem decreeIff (a : Acts i T S) (prior : a.RequiresIdea) (decides : a.Decides)
    {v : X} (will : a.will v) (dates : IdeaEvents.agrees i (a.topic v)) :
    (∀ w, f.holds w v ↔ f.holds w (a.topic v)) ↔
      ∀ u, a.will u → a.topic u = a.topic v → ∀ w, f.holds w u → f.holds w v := by
  have occurs := someDecree a prior decides will dates
  constructor
  · exact fun all u act eq w live => (all w).mpr ((occurs w).mp ⟨u,act,eq,live⟩)
  · intro all w
    rw [← occurs w]
    exact ⟨fun live => ⟨v,will,rfl,live⟩,fun ⟨u,act,eq,live⟩ => all u act eq w live⟩

/-- The scholium's decree. For a topic that is a bodily
determination, II.49 links the volition to its idea. The dates
of the idea give the dates of the determination. A dream about
a word need not have the utterance itself as its topic. -/
theorem decree (a : Acts i T S) (prior : a.RequiresIdea) (meaning : a.Coherent)
    (unique : a.IndividuatesActs) (suspend : a.Suspension)
    {v : X} (will : a.will v) (dates : IdeaEvents.agrees i (a.topic v)) :
    ∀ w, f.holds w v ↔ f.holds w (a.topic v) := by
  apply (decreeIff a prior (a.active meaning suspend) will dates).mpr
  intro u act same w live
  exact unique u v act will same (a.sameVerdict meaning act will same) ▸ live

end BodilyDetermination

open BodilyDetermination

/-- III.2. II.21 identifies one bearer. II.6 excludes each class
of rival inputs. A gap in the presence of each member of the pair
then specializes the exclusions to this very body and mind. -/
theorem p2OfGap (o : Observer i O) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body B) (mindGap : ∃ w, ¬ f.holds w (i.idea o.subject))
    {d : Concepts f p.express C} (pass : Passage d) (explain : ExplanationBy d)
    (physical : p.express body i.extension) (thought : p.express (i.idea o.subject) i.thought)
    (bodyLaw : executable d m body) (mindLaw : executable d m (i.idea o.subject)) :
    o.subject = body ∧ First o.toActivity (i.idea o.subject) ∧
    Form.bearer i (i.idea o.subject) = Form.bearer i body ∧
    ¬ changes m (modes p i.extension) (i.idea o.subject) ∧
    ¬ changes m (modes p i.thought) body ∧
    ¬ changes m (· = body) (i.idea o.subject) ∧
    ¬ changes m (· = i.idea o.subject) body := by
  obtain ⟨eq,first,_,_,same,_⟩ := II.p21 o h p ev
  have toMind := excludes h pass explain thought mindLaw i.distinct.symm
  have toBody := excludes h pass explain physical bodyLaw i.distinct
  exact ⟨eq,first,same,toMind,toBody,particular h physical (eq ▸ o.absent) toMind,
    particular h thought mindGap toBody⟩

/-- III.2 with the date of the object registered. II.11 supplies
the first idea. II.8 keeps that idea in the divine order even when
it has no occurrence. This suffices to classify the named actors
without assuming the mind is ever absent from the Frame. -/
theorem p2 (o : Observer i O) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body B) {q : Scope f T}
    (dates : Dating i q) (record : Registers q o.subject)
    {d : Concepts f p.express C} (pass : Passage d) (explain : ExplanationBy d)
    (physical : p.express body i.extension) (thought : p.express (i.idea o.subject) i.thought)
    (bodyLaw : executable d m body) (mindLaw : executable d m (i.idea o.subject)) :
    o.subject = body ∧ First o.toActivity (i.idea o.subject) ∧
    Form.bearer i (i.idea o.subject) = Form.bearer i body ∧
    ¬ changes m (modes p i.extension) (i.idea o.subject) ∧
    ¬ changes m (modes p i.thought) body ∧
    ¬ changes m (· = body) (i.idea o.subject) ∧
    ¬ changes m (· = i.idea o.subject) body := by
  obtain ⟨eq,_,_,_,same,_⟩ := II.p21 o h p ev
  obtain ⟨first,extended,mental,_⟩ :=
    firstInTime o.toActivity h p o.a3 o.focus o.absent dates record
  have toMind := excludes h pass explain thought mindLaw i.distinct.symm
  have toBody := excludes h pass explain physical bodyLaw i.distinct
  exact ⟨eq,first,same,toMind,toBody,member ⟨eq ▸ extended,physical⟩ toMind,
    member ⟨mental,thought⟩ toBody⟩

end Ethica.Proofs.III
