import Ethica.Proofs.NecessityOfReason
import Ethica.Proofs.Consequences

namespace Ethica.Proofs.III

open I II II.NecessityOfReason

variable {X A W O Act L D K U : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L D}
  {x y : X} {k j : L} {w v : W}

namespace OriginOfAction

/-- A question about an exercise of power. I.29 (total) and the local
action law identify this with the answer in the actual act. -/
def value (t : History f W Act) (m : Mechanism f Act L D) (x : X) (k : L) (w : W) :=
  m.answer (t.source w) x k (Readout t m w)

theorem expressed (op : Operation p t m) (x : X) (k : L) :
    ConstitutiveAnswer.expresses t m x k (value t m x k) :=
  ⟨id, fun w a act => (((op.law w x a).mp act).2 k).symm⟩

theorem readIff (h : Ground f) (op : Operation p t m) (w : W) (x : X) (k : L) (z : D) :
    Readout t m w x k z ↔ value t m x k w = z := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨a,here,_⟩ := (all w x).2
  exact ⟨fun ⟨c,act,eq⟩ => (((op.law w x c).mp act).2 k).symm.trans eq,
    fun eq => ⟨a,here.1,(((op.law w x a).mp here.1).2 k).trans eq⟩⟩

/-- The signal of II.11 at the first idea, without extra access
to the other sources of the effect. -/
def view (o : Observer i O) := o.view (i.idea o.subject)

def clear (o : Observer i O) (t : History f W Act) (m : Mechanism f Act L D)
    (x : X) (k : L) :=
  Profiles.Settled (view o) (value t m x k) o.now

/-- III.D1. To understand this exercise through the mind alone,
settle its answer together with the contributions used in giving
it. The list of inputs comes from the mechanism. No inverse from
the bare answer to a cause is postulated. -/
def account (t : History f W Act) (m : Mechanism f Act L D) (y : X) (j : L) (w : W) :=
  (value t m y j w, fun u : {z // m.uses z (y,j)} => Readout t m w u.val.1 u.val.2)

def action (o : Observer i O) (t : History f W Act) (m : Mechanism f Act L D)
    (y : X) (j : L) :=
  Profiles.Settled (view o) (account t m y j) o.now

def passion (o : Observer i O) (t : History f W Act) (m : Mechanism f Act L D)
    (y : X) (j : L) :=
  ∃ v, view o o.now = view o v ∧ account t m y j o.now ≠ account t m y j v

/-- The account is determined by the immediate inputs alone.
The rule may have other outputs and the regress may be infinite. -/
theorem accountIff (h : Ground f) (op : Operation p t m) :
    account t m y j w = account t m y j v ↔ inputs t m y j w v := by
  constructor
  · intro eq z l used a
    exact (congrFun (congrFun (congrArg Prod.snd eq) ⟨(z,l),used⟩) a).to_iff
  · intro same
    have needed := (necessaryIff h op (expressed op y j) w _).mpr rfl
    exact Prod.ext (needed v same).symm (funext fun u => funext fun a =>
      propext (same _ _ u.property a))

/-- Test the efficacy of the selected key against silence. Other
keys of the same contributor are held out too. -/
def probe (m : Mechanism f Act L D) (g : X) (k : L) : Probe X (L × D × D) :=
  fun group y test =>
    m.answer g y test.1 (fun z l d => group z ∧ l = k ∧ d = test.2.1) = test.2.2

theorem locality (m : Mechanism f Act L D) (g : X) (k : L) :
    LocalProbe f (probe m g k) := by
  intro u v y same test
  unfold probe
  rw [m.localAnswer g y test.1 _ (fun z l d => v z ∧ l = k ∧ d = test.2.1)
    (fun z _ edge _ => and_congr (same z (m.causal _ _ edge)) Iff.rfl)]

def produces (m : Mechanism f Act L D) (g : X) (x : X) (k : L) (y : X) (j : L) :=
  ∃ a b, ¬ (probe m g k (· = x) y (j,a,b) ↔ probe m g k (fun _ => False) y (j,a,b))

theorem uses {g : X} (made : produces m g x k y j) : m.uses (x,k) (y,j) := by
  obtain ⟨a,b,diff⟩ := made
  apply Classical.byContradiction
  intro idle
  apply diff
  unfold probe
  rw [m.localAnswer g y j _ (fun _ l d => False ∧ l = k ∧ d = a)
    (by
      intro z l edge d
      constructor
      · rintro ⟨rfl,rfl,_⟩
        exact (idle edge).elim
      · exact fun no => no.1.elim)]

/-- Other keys, even on this same idea, are separate inputs. -/
def rest (o : Observer i O) (t : History f W Act) (m : Mechanism f Act L D)
    (x : X) (k : L) (y : X) (j : L) :=
  ∀ z l, m.uses (z,l) (y,j) → (z,l) ≠ (x,k) → clear o t m z l

end OriginOfAction

open OriginOfAction

/-- III.3 for an exercise with its proximate sources. Each input
of an action has to be adequate. In a passion at least one input
is inadequate, even if others are adequate. The judgment concerns
this result, not everything the person does. -/
theorem origins (h : Ground f) (op : Operation p t m) (o : Observer i O) (y : X) (j : L) :
    (action o t m y j ↔ ∀ x k, m.uses (x,k) (y,j) → clear o t m x k) ∧
    (passion o t m y j ↔ ∃ x k, m.uses (x,k) (y,j) ∧ ¬ clear o t m x k) := by
  have yes : action o t m y j ↔ ∀ x k, m.uses (x,k) (y,j) → clear o t m x k := by
    constructor
    · intro act x k edge v same
      have read := (accountIff h op).mp (act v same) x k edge (value t m x k v)
      rw [readIff h op,readIff h op] at read
      exact read.mpr rfl
    · intro all v same
      apply (accountIff h op).mpr
      intro x k edge z
      rw [readIff h op,readIff h op,all x k edge v same]
  refine ⟨yes,fun ⟨v,same,diff⟩ => ?_,fun ⟨x,k,edge,no⟩ => ?_⟩
  · apply Classical.byContradiction
    intro none
    exact diff (yes.mpr (fun x k edge => Classical.byContradiction fun no =>
      none ⟨x,k,edge,no⟩) v same)
  · apply Classical.byContradiction
    intro none
    exact no (yes.mp (fun v same => Classical.byContradiction fun diff =>
      none ⟨v,same,diff⟩) x k edge)

/-- III.1. I.36 (observations) yields a genuine consequence of the given test
of a perceived idea. For an adequate test the exact remaining cost
of some action is that some consequence have no hidden co-input.
An inadequate test suffices for passion at every consequence
relying on it, without any injectivity assumption on the answer. -/
theorem p1 (h : Ground f) (op : Operation p t m) (o : Observer i O)
    {domain : X → Prop} (held : o.sees x) (relevant : domain x)
    (visible : ReadsPower p (fun z => o.sees z ∧ domain z) (OriginOfAction.probe m (t.source o.now) k)) :
    let made := produces m (t.source o.now) x k
    (∃ y j, made y j ∧ f.cause x y ∧ f.needs y x ∧ t.present o.now y) ∧
    ((∃ y j, made y j ∧ action o t m y j) ↔
      clear o t m x k ∧ ∃ y j, made y j ∧ rest o t m x k y j) ∧
    (¬ clear o t m x k → ∃ y j, made y j ∧ passion o t m y j) ∧
    ∀ y j, made y j → ¬ clear o t m x k → passion o t m y j := by
  intro made
  obtain ⟨y,⟨⟨j,a,b⟩,diff⟩,cause,need⟩ :=
    I.probeEffect h p (locality m _ k) visible x ⟨held,relevant⟩
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  have actual : made y j := ⟨a,b,diff⟩
  have passive (z l) (out : made z l) (no : ¬ clear o t m x k) :=
    (origins h op o z l).2.mpr ⟨x,k,uses out,no⟩
  refine ⟨⟨y,j,actual,cause,need,(all _ _).1⟩,⟨?_,?_⟩,
    fun no => ⟨y,j,actual,passive y j actual no⟩,passive⟩
  · rintro ⟨z,l,hit,act⟩
    have known := (origins h op o z l).1.mp act
    exact ⟨known _ _ (uses hit),z,l,hit,fun _ _ edge _ => known _ _ edge⟩
  · rintro ⟨known,z,l,hit,other⟩
    refine ⟨z,l,hit,(origins h op o z l).1.mpr ?_⟩
    intro u v edge
    by_cases eq : (u,v) = (x,k)
    · cases eq
      exact known
    · exact other _ _ edge eq

namespace OriginOfAction

variable {b : EvidenceBook i W K} {can : (K → Prop) → Prop} {stock : K → Prop}

/-- From the common notions of II.38–40 one obtains an action
when every other contributor is settled too. II.44 identifies the
answer as necessary under the same inputs, even if it varies
between histories. -/
theorem byReason (h : Ground f) (op : Operation p t m)
    (fit : FullAccount.Fit b can o.now) (use : can stock)
    (access : ∀ v, b.agrees o.now v stock → view o o.now = view o v)
    (origin : ConsequentIdeas.Reason o (value t m x k))
    (edge : m.uses (x,k) (y,j)) (other : rest o t m x k y j) :
    f.needs y x ∧ action o t m y j ∧
    ∀ a, ¬ b.excluded can (fun v => value t m x k v = a) o.now ↔
      required t m x k (value t m x k) o.now a := by
  have route : LocalKinds.Origin b stock (fun (_ : Unit) _ => True) o.now .reason
      (value t m x k) := .observed origin access
  refine ⟨h.cognition _ _ (m.causal _ _ edge),(origins h op o y j).1.mpr ?_,(II.p44 h op (expressed op x k) fit route use).2.1⟩
  intro z l edge
  by_cases same : (z,l) = (x,k)
  · cases same
    exact origin.settled
  · exact other _ _ edge same

/-- III.1 from II.35. A mistake about this very question reveals
a privation, hence an input not fixed by the constitutive view.
No identification of falsity with passion in general follows. -/
theorem byMistake (h : Ground f) (op : Operation p t m)
    (fit : FullAccount.Fit b can o.now) (use : can stock)
    (access : ∀ v, b.agrees o.now v stock → view o o.now = view o v)
    {prompt : X → Prop} {image : K} (available : stock image)
    (mental : i.aspect (b.idea o.now image) = i.thought)
    (mode : ¬ Substance f (b.idea o.now image)) (P : D → Prop)
    (wrong : b.mistaken can prompt image (fun w => P (value t m x k w)) o.now)
    (edge : m.uses (x,k) (y,j)) :
    ¬ clear o t m x k ∧ passion o t m y j := by
  have privation := ((II.byPromptedJudgment b can o.now h fit prompt image _ ⟨stock,use,available⟩
    mental mode).2.1.mp wrong).2.2
  have no : ¬ clear o t m x k :=
    fun yes => privation ⟨stock,use,fun v same => congrArg P (yes v (access v same))⟩
  exact ⟨no,(origins h op o _ _).2.mpr ⟨_,_,edge,no⟩⟩

/-- III.3S. Trace a passion upstream. Each member of the regress
differs in the same two histories, and no test available at the
first idea can belong to the regress. -/
theorem hiddenCauses {visible : L → Prop} (h : Ground f) (op : Operation p t m)
    (read : ConstitutiveAnswer.readable o t m visible) (pass : passion o t m y j) :
    ∃ v, view o o.now = view o v ∧ ∃ chain : Nat → X × L,
      m.uses (chain 0) (y,j) ∧ ∀ n, m.uses (chain (n+1)) (chain n) ∧
        Varies t m o.now v (chain n) ∧
        ((chain n).1 = i.idea o.subject → ¬ visible (chain n).2) := by
  obtain ⟨v,same,diff⟩ := pass
  have lose : ∃ z, m.uses z (y,j) ∧ Varies t m o.now v z := by
    apply Classical.byContradiction
    intro none
    exact diff ((accountIff h op).mpr (fun x k edge => Classical.byContradiction
      fun no => none ⟨(x,k),edge,no⟩))
  obtain ⟨z,uses,different⟩ := lose
  obtain ⟨g,rt,all⟩ := I.totalOperation h p op
  have source := (rt.1.2 _ (t.divine o.now).1).trans (rt.1.2 _ (t.divine v).1).symm
  obtain ⟨chain,start,steps⟩ := traceFrom op.law source all different
  refine ⟨v,same,chain,start.symm ▸ uses,fun n => ⟨(steps n).1,(steps n).2,?_⟩⟩
  intro eq key
  apply (steps n).2
  rw [eq]
  exact read _ ((firstIdea _ o.a3 o.focus _).mpr rfl) v same _ key

end OriginOfAction
open II.IdeaParts PartII

namespace OriginOfAction

/-- A chain starts at an immediate input. A later question can
serve as a witness only if it too is an immediate input to this
very exercise. No condition on the clarity of any answer. -/
def reaches (edges : X × L → X × L → Prop) (inside : X → Prop) (y : X) (j : L) :=
  ∀ c : Nat → X × L, edges (c 0) (y,j) → (∀ n, edges (c (n+1)) (c n)) →
    ∃ n, edges (c n) (y,j) ∧ inside (c n).1

theorem direct {inside : X → Prop}
    (all : ∀ x k, m.uses (x,k) (y,j) → inside x) :
    reaches m.uses inside y j :=
  fun _ edge _ => ⟨0,edge,all _ _ edge⟩

/-- For a question of the body itself, the causal law already
puts every immediate input in its account. No reverse II.7. -/
theorem atBody {J : Type} (i : Ideas f) (pieces : J → X) (m : Mechanism f Act L D)
    (body : X) (j : L) :
    reaches m.uses (accounts i body pieces (fun _ => True)) body j := by
  apply direct
  intro x k edge
  by_cases member : ∃ u, pieces u = x
  · obtain ⟨u,rfl⟩ := member
    exact .inr ⟨u,trivial,.inl rfl⟩
  · exact .inl ⟨x,⟨m.causal _ _ edge,fun u eq => member ⟨u,eq⟩⟩,.inl rfl⟩

/-- For any two histories with different accounts, find a
proximate input in the selected domain varying between those same
histories. No assumption about an observer or the output value. -/
theorem locateChange {inside : X → Prop} (h : Ground f) (op : Operation p t m)
    (cover : reaches m.uses inside y j) (change : account t m y j w ≠ account t m y j v) :
    ∃ x k, m.uses (x,k) (y,j) ∧ inside x ∧ value t m x k w ≠ value t m x k v := by
  have diff : ∃ z, m.uses z (y,j) ∧ Varies t m w v z := by
    apply Classical.byContradiction
    intro none
    exact change ((accountIff h op).mpr (fun x k edge => Classical.byContradiction
      fun no => none ⟨(x,k),edge,no⟩))
  obtain ⟨a,edge,varies⟩ := diff
  obtain ⟨_,root,settled⟩ := I.totalOperation h p op
  have source := (root.1.2 _ (t.divine w).1).trans (root.1.2 _ (t.divine v).1).symm
  obtain ⟨c,start,steps⟩ := traceFrom op.law source settled varies
  obtain ⟨n,used,hit⟩ := cover c (start.symm ▸ edge) fun n => (steps n).1
  refine ⟨_,_,used,hit,fun eq => (steps n).2 ?_⟩
  intro z
  rw [readIff h op,readIff h op,eq]

theorem locate {inside : X → Prop} (h : Ground f) (op : Operation p t m)
    (cover : reaches m.uses inside y j) (pass : passion o t m y j) :
    ∃ x k, m.uses (x,k) (y,j) ∧ inside x ∧ ¬ clear o t m x k := by
  obtain ⟨v,same,diff⟩ := pass
  obtain ⟨x,k,edge,hit,ne⟩ := locateChange h op cover diff
  exact ⟨x,k,edge,hit,fun known => ne (known v same)⟩

/-- Causal contributors outside the pieces enter by II.7. For
the pieces, the conceptual links come from II.15's composition. -/
theorem inMind {J : Type} {pieces : J → X} {body : X} {r : CausalAccount f}
    {background : X → Prop} (a4 : I.A4 f) (eq : o.subject = body)
    (whole : Composed r i o.now (i.idea o.subject) pieces background)
    (source : accounts i body pieces (fun _ => True) x) :
    Path (IdeaOrder f i) (i.idea x) (i.idea o.subject) := by
  have extendPath {z} (prior : supplies i z x)
      (last : IdeaOrder f i (i.idea z) (i.idea o.subject)) :
      Path (IdeaOrder f i) (i.idea x) (i.idea o.subject) := by
    rcases prior with rfl|path
    · exact .edge last
    · exact joinPath path (.edge last)
  subst body
  rcases source with ⟨z,out,prior⟩|⟨u,_,prior⟩
  · exact extendPath prior (II.p7Edge a4 i out.1)
  · exact extendPath prior (whole.inputs u).2

end OriginOfAction

/-- III.3. Action requires clarity at all inputs by III.1's
origin lemma. To test it, it suffices to check those accounted
for by the composite mind, provided the chain condition holds.
A passion has a proximate inadequate input in both explanations. -/
theorem p3 {J B : Type} {r : CausalAccount f} {body : X} {pieces : J → X}
    (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    {children : J → B → X} (sub : ∀ u, Formation r (pieces u) (children u))
    (cover : reaches m.uses (accounts i body pieces (fun _ => True)) y j) :
    First o.toActivity (i.idea o.subject) ∧
    Composed r i o.now (i.idea o.subject) pieces build.background ∧
    (action o t m y j →
      (∀ x k, m.uses (x,k) (y,j) → clear o t m x k) ∧
      ∀ v, account t m y j o.now ≠ account t m y j v →
        ∃ x k, m.uses (x,k) (y,j) ∧ accounts i body pieces (fun _ => True) x ∧
          Path (IdeaOrder f i) (i.idea x) (i.idea o.subject) ∧
          clear o t m x k ∧ value t m x k o.now ≠ value t m x k v) ∧
    (action o t m y j ↔ ∀ x k, m.uses (x,k) (y,j) →
      accounts i body pieces (fun _ => True) x → clear o t m x k) ∧
    (passion o t m y j ↔ ∃ x k, m.uses (x,k) (y,j) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea y) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea o.subject) ∧
      accounts i body pieces (fun _ => True) x ∧ ¬ clear o t m x k) := by
  obtain ⟨first,eq,_,whole,_⟩ := II.byFormationRules o h p ev build sub
  obtain ⟨active,passive⟩ := origins h op o y j
  refine ⟨first,whole,?_,⟨fun act x k edge _ => active.mp act x k edge,?_⟩,⟨?_,?_⟩⟩
  · intro act
    refine ⟨active.mp act,?_⟩
    intro v diff
    obtain ⟨x,k,edge,member,ne⟩ := locateChange h op cover diff
    exact ⟨x,k,edge,member,inMind h.cognition eq whole member,active.mp act _ _ edge,ne⟩
  · intro adequate v same
    apply Classical.byContradiction
    intro diff
    obtain ⟨x,k,edge,member,no⟩ := locate h op cover (show passion o t m y j from ⟨v,same,diff⟩)
    exact no (adequate _ _ edge member)
  · intro pass
    obtain ⟨x,k,edge,member,no⟩ := locate h op cover pass
    exact ⟨x,k,edge,p7Forward h.cognition i (.edge (m.causal _ _ edge)),
      inMind h.cognition eq whole member,member,no⟩
  · rintro ⟨x,k,edge,_,_,_,no⟩
    exact passive.mpr ⟨x,k,edge,no⟩

/-- The earlier criterion is sufficient. It still gives strict
composition and accounts for each input individually. -/
theorem p3Strict {J B : Type} {r : CausalAccount f} {body : X} {pieces : J → X}
    (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body K) (build : Assembly r body pieces)
    (same : Agreement i body pieces) {children : J → B → X}
    (sub : ∀ u, Assembly r (pieces u) (children u))
    (agree : ∀ u a, IdeaEvents.agrees i (children u a)) (analysis : atWhole f body)
    (own : ∀ x k, m.uses (x,k) (y,j) →
      Path (IdeaOrder f i) (i.idea x) (i.idea o.subject)) :
    First o.toActivity (i.idea o.subject) ∧
    Composite p i o.now (i.idea o.subject) pieces ∧
    (action o t m y j ↔ ∀ x k, m.uses (x,k) (y,j) →
      accounts i body pieces (fun _ => True) x → clear o t m x k) ∧
    (passion o t m y j ↔ ∃ x k, m.uses (x,k) (y,j) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea y) ∧
      accounts i body pieces (fun _ => True) x ∧ ¬ clear o t m x k) := by
  obtain ⟨first,whole,_,_,parts⟩ := II.p15Strict o h p ev build same sub agree analysis
  have cover : reaches m.uses (accounts i body pieces (fun _ => True)) y j :=
    direct (fun x k edge => (parts x).mp (own x k edge))
  obtain ⟨_,_,_,act,pass⟩ := p3 h op ev build.toFormation (fun u => (sub u).toFormation) cover
  refine ⟨first,whole,act,pass.trans ⟨?_,?_⟩⟩
  · rintro ⟨x,k,edge,path,_,member,no⟩
    exact ⟨x,k,edge,path,member,no⟩
  · rintro ⟨x,k,edge,path,member,no⟩
    exact ⟨x,k,edge,path,own x k edge,member,no⟩

end Ethica.Proofs.III
