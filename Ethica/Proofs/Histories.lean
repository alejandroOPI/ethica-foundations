import Ethica.Proofs.Derivation
import Ethica.Proofs.EssenceProduction
import Ethica.PartI.Necessity

namespace Ethica.Proofs.I

variable {X A W H Act K V : Type} {f : Frame X A W}

/-- A record of possible histories. Neither existence, the action relation
nor the order of production is required to agree across histories. -/
structure History (f : Frame X A W) (H Act : Type) where
  initial : H
  source : H → X
  divine : ∀ w, Divine f (source w)
  present : H → X → Prop
  acts : H → X → Act → Prop
  event : X → Act → X
  precedes : H → X → X → Prop

def Determines (t : History f H Act) (w : H) (y x : X) (a : Act) :=
  t.acts w x a ∧ f.cause y (t.event x a)

/-- Only the result of an action is in question here. Its cause
of existence alone suffices for the uses in I.28 and I.29 (total). -/
theorem eventCause (h : Ground f) (p : Production f) (t : History f H Act) :
    ∃ g, Root f g ∧ ∀ w x a, (t.acts w x a ↔ Determines t w g x a) ∧
      (¬ Determines t w g x a → ¬ Determines t w x x a) := by
  obtain ⟨g, r, caused⟩ := p18 h p
  have divine : ∀ w x a, t.acts w x a → Determines t w g x a :=
    fun _ _ _ act => ⟨act, (caused _).1⟩
  exact ⟨g, r, fun w x a => ⟨⟨divine w x a, And.left⟩, fun no self => no (divine w x a self.1)⟩⟩

/-- Each observable aspect of an act has its own causal inputs.
The inputs are relations, so a history can initially record no act
or several incompatible acts. -/
structure Mechanism (f : Frame X A W) (Act K V : Type) where
  test : Act → K → V
  enabled : X → X → Prop
  uses : (X × K) → (X × K) → Prop
  causal : ∀ i j, uses i j → f.cause i.1 j.1
  answer : X → X → K → (X → K → V → Prop) → V
  localAnswer : ∀ g x k (u v : X → K → V → Prop),
    (∀ y j, uses (y,j) (x,k) → ∀ z, u y j z ↔ v y j z) →
      answer g x k u = answer g x k v

variable {t : History f H Act} {m : Mechanism f Act K V}

def Readout (t : History f H Act) (m : Mechanism f Act K V)
    (w : H) (x : X) (k : K) (z : V) := ∃ a, t.acts w x a ∧ m.test a k = z

def Fits (t : History f H Act) (m : Mechanism f Act K V) (w : H) (x : X) (a : Act) :=
  ∀ k, m.test a k = m.answer (t.source w) x k (Readout t m w)

/-- The two directions of A3 applied to a complete set of answers.
No rule requires the tests to distinguish all actions. -/
def Governed (t : History f H Act) (m : Mechanism f Act K V) :=
  ∀ w x a, t.acts w x a ↔ m.enabled (t.source w) x ∧ Fits t m w x a

def SameInputs (t : History f H Act) (m : Mechanism f Act K V) (w v : H) (x : X) :=
  ∀ k y j, m.uses (y,j) (x,k) → ∀ z, Readout t m w y j z ↔ Readout t m v y j z

/-- The rules and local commitments of I.25, on the same frame
and production as the action. No divine cause is a field. -/
structure EssenceProduction.Account (p : Production f) (N : Type) where
  constitution : Constitution f N
  unique : Individuates constitution
  makes : X → X → Prop
  transfer : ∀ y x, constitution.essence x = constitution.existence x →
    f.cause y x → makes y x
  compose : ∀ y z x, makes y z → makes z x → makes y x
  rules : EssenceProduction.Rules X A
  actual : EssenceProduction.Solution p rules p.express
  productive : EssenceProduction.Productive p rules makes
  coverage : EssenceProduction.ForcedCoverage p rules

namespace Determination

/-- The positivity requirement is local to the questions consulted
by this actor. No answer is required at unused positions. -/
def Supplied (t : History f H Act) (m : Mechanism f Act K V) (w : H) (x : X) :=
  ∀ k y j, m.uses (y,j) (x,k) → ∃ b, t.acts w y b

def Both (f : Frame X A W) (makes : X → X → Prop) (g z : X) :=
  f.cause g z ∧ makes g z

/-- Read the answers supplied by actual contributors, retaining
only those whose bearer and exercise have the specified source. -/
def From (t : History f H Act) (m : Mechanism f Act K V) (makes : X → X → Prop)
    (w : H) (g y : X) (j : K) (z : V) :=
  ∃ b, t.acts w y b ∧ m.test b j = z ∧ Both f makes g y ∧ Both f makes g (t.event y b)

/-- Test a proposed action by the rule and the positive inputs.
The proposed action need not have been read from the record. -/
def Directs (t : History f H Act) (m : Mechanism f Act K V) (makes : X → X → Prop)
    (w : H) (g x : X) (a : Act) :=
  Both f makes g (t.event x a) ∧ m.enabled g x ∧ ∀ k,
    (∀ y j, m.uses (y,j) (x,k) → f.cause y x ∧ ∃ z, From t m makes w g y j z) ∧
    m.test a k = m.answer g x k (From t m makes w g)

variable {g : X} {makes : X → X → Prop}

/-- The exact additional cost over recording an act. A mechanism
can answer by default even when a consulted actor does nothing. -/
theorem directsIff (law : Governed t m) (r : Root f g)
    (causes : ∀ z, Both f makes g z) (w : H) (x : X) (a : Act) :
    Directs t m makes w g x a ↔ t.acts w x a ∧ Supplied t m w x := by
  have same : From t m makes w g = Readout t m w := by
    funext y j z
    exact propext ⟨fun ⟨b,act,ans,_⟩ => ⟨b,act,ans⟩,
      fun ⟨b,act,ans⟩ => ⟨b,act,ans,causes _,causes _⟩⟩
  unfold Directs
  rw [same,law w x a]
  unfold Fits
  rw [r.1.2 _ (t.divine w).1]
  constructor
  · rintro ⟨_,enabled,answers⟩
    refine ⟨⟨enabled,fun k => (answers k).2⟩,fun k y j edge => ?_⟩
    obtain ⟨_,b,act,_⟩ := ((answers k).1 y j edge).2
    exact ⟨b,act⟩
  · rintro ⟨⟨enabled,fit⟩,supplied⟩
    refine ⟨causes _,enabled,fun k => ⟨fun y j edge => ?_,fit k⟩⟩
    obtain ⟨b,act⟩ := supplied k y j edge
    exact ⟨m.causal _ _ edge,_,b,act,rfl⟩

end Determination

open Determination

/-- I.26. I.25 grounds the existence and essence of each positive
determination. The action follows from these inputs by the local law.
Self-determination would itself be an exercise, hence cannot escape
the same determination. No uniqueness of the response is required. -/
theorem p26 {N : Type} (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (law : Governed t m) (positive : ∀ w x a, t.acts w x a → Supplied t m w x) :
    ∃ g, Root f g ∧ ∀ w x a,
      (t.acts w x a ↔ Directs t m d.makes w g x a) ∧
      (Directs t m d.makes w g x a → Determines t w g x a) ∧
      (¬ Directs t m d.makes w g x a → ¬ Determines t w x x a) := by
  obtain ⟨g,r,all⟩ := p25 h p d.constitution d.unique d.makes d.transfer d.compose
    d.rules d.actual d.productive d.coverage
  refine ⟨g,r,fun w x a => ?_⟩
  have iff := directsIff (makes := d.makes) law r all w x a
  have forward (act : t.acts w x a) := iff.mpr ⟨act,positive w x a act⟩
  exact ⟨⟨forward,fun given => (iff.mp given).1⟩,fun given => ⟨(iff.mp given).1,given.1.1⟩,
    fun absent self => absent (forward self.1)⟩

/-- Persistence under the same complete cause. Another compatible
act need not be excluded. -/
theorem completeCause (law : Governed t m) {g x : X} {w : H} {a : Act}
    (given : Determines t w g x a) :
    ∀ v, t.source w = t.source v → SameInputs t m w v x → Determines t v g x a := by
  intro v same inputs
  obtain ⟨enabled,fit⟩ := (law w x a).mp given.1
  refine ⟨(law v x a).mpr ⟨same ▸ enabled, fun k => ?_⟩,given.2⟩
  rw [fit k,same]
  exact m.localAnswer _ _ _ _ _ (inputs k)

/-- Existence and exercise of power are related explicitly.
Representability concerns arbitrary inputs, including ones never recorded. -/
structure Operation (p : Production f) (t : History f H Act) (m : Mechanism f Act K V) : Prop where
  law : Governed t m
  realizes : ∀ g x, Follows p g x → m.enabled g x
  represent : ∀ g x, m.enabled g x → ∀ u, ∃ a, ∀ k, m.test a k = m.answer g x k u
  separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b
  manifest : ∀ w x, (∃ a, t.acts w x a) → t.present w x

/-- I.16 enables each contributor. Only representation at the
actual inputs is needed to exhibit an action. -/
theorem actionsAvailable (h : Ground f) (p : Production f) (law : Governed t m)
    (enabled : ∀ g x, Follows p g x → m.enabled g x)
    (fits : ∀ w x, m.enabled (t.source w) x → ∃ a, Fits t m w x a) :
    ∀ w x, ∃ a, t.acts w x a := by
  obtain ⟨g,r,_,range,_⟩ := p16 h p.express
  intro w x
  have en : m.enabled (t.source w) x := by
    rw [r.1.2 _ (t.divine w).1]
    exact enabled g x (range.mp p.articulate x)
  obtain ⟨a,fit⟩ := fits w x en
  exact ⟨a,(law w x a).mpr ⟨en,fit⟩⟩

/-- Under the laws used in I.29 (total), every consulted question has
a positive supplier. No appeal to I.29 or I.33 is needed. -/
theorem Operation.supplied {p : Production f} (op : Operation p t m) (h : Ground f) :
    ∀ w x, Supplied t m w x := by
  have active := actionsAvailable h p op.law op.realizes
    (fun w x en => op.represent _ x en (Readout t m w))
  exact fun w _ _ y _ _ => active w y

/-- With the same inputs, the original action persists by I.27.
The alternative actions remaining open are exactly those that
agree on every test. This uses no separation axiom for actions. -/
theorem directionPersists {N : Type} (h : Ground f) (p : Production f)
    (d : EssenceProduction.Account p N) (law : Governed t m)
    (positive : ∀ w x a, t.acts w x a → Supplied t m w x) :
    ∃ g, Root f g ∧ ∀ w x a, t.acts w x a → ∀ v, SameInputs t m w v x →
      ∀ b, Directs t m d.makes v g x b ↔ ∀ k, m.test b k = m.test a k := by
  obtain ⟨g,r,all⟩ := p26 h p d law positive
  refine ⟨g,r,fun w x a act v inputs b => ?_⟩
  have given := (all w x a).2.1 ((all w x a).1.mp act)
  have same := (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  have again := completeCause law given v same inputs
  obtain ⟨en,fit⟩ := (law v x a).mp again.1
  rw [← (all v x b).1,law v x b]
  exact ⟨fun next k => (next.2 k).trans (fit k).symm,
    fun eq => ⟨en,fun k => (eq k).trans (fit k)⟩⟩

def Settled (t : History f H Act) (g : X) (w : H) (x : X) :=
  t.present w x ∧ ∃ a, Determines t w g x a ∧ ∀ b, t.acts w x b → b = a

/-- The total operation reading. The index here is a full history.
Using a single date as the index would force perpetual activity. -/
theorem totalOperation (h : Ground f) (p : Production f) (op : Operation p t m) :
    ∃ g, Root f g ∧ ∀ w x, Settled t g w x := by
  obtain ⟨g,r,det⟩ := eventCause h p t
  have active := actionsAvailable h p op.law op.realizes
    (fun w x en => op.represent _ x en (Readout t m w))
  refine ⟨g,r,fun w x => ?_⟩
  obtain ⟨a,act⟩ := active w x
  have fit := ((op.law w x a).mp act).2
  exact ⟨op.manifest w x ⟨a,act⟩,a,(det w x a).1.mp act,
    fun b other => op.separate b a fun k =>
      ((op.law w x b).mp other).2 k |>.trans (fit k).symm⟩

/-- A gap between two histories can be traced to an earlier gap
in the value of a test. No discrimination of acts is used here. -/
def Varies (t : History f H Act) (m : Mechanism f Act K V) (w v : H) (i : X × K) :=
  ¬ ∀ z, Readout t m w i.1 i.2 z ↔ Readout t m v i.1 i.2 z

theorem earlierActive {w v : H} (law : Governed t m) (same : t.source w = t.source v)
    {i : X × K} (left : ∃ a, t.acts w i.1 a) (right : ∃ b, t.acts v i.1 b)
    (diff : Varies t m w v i) :
    ∃ j, m.uses j i ∧ Varies t m w v j := by
  classical
  apply Classical.byContradiction
  intro none
  apply diff
  have eq := m.localAnswer (t.source v) i.1 i.2 (Readout t m w) (Readout t m v)
    (fun y j edge => Classical.byContradiction fun no => none ⟨(y,j),edge,no⟩)
  obtain ⟨a,aw⟩ := left
  obtain ⟨b,bv⟩ := right
  have agree : ∀ a b, t.acts w i.1 a → t.acts v i.1 b → m.test a i.2 = m.test b i.2 := by
    intro c d left right
    rw [((law _ _ _).mp left).2,((law _ _ _).mp right).2,same,eq]
  exact fun _ => ⟨fun ⟨c,left,yes⟩ => ⟨b,bv,(agree _ _ left bv).symm.trans yes⟩,
    fun ⟨d,right,yes⟩ => ⟨a,aw,(agree _ _ aw right).trans yes⟩⟩

theorem earlier {w v : H} {g : X} (law : Governed t m) (same : t.source w = t.source v)
    (localActs : ∀ u x, Settled t g u x) {i : X × K} (diff : Varies t m w v i) :
    ∃ j, m.uses j i ∧ Varies t m w v j := by
  obtain ⟨a,aw,_⟩ := (localActs w i.1).2
  obtain ⟨b,bv,_⟩ := (localActs v i.1).2
  exact earlierActive law same ⟨a,aw.1⟩ ⟨b,bv.1⟩ diff

namespace Cancellation

/-- Hold fixed the reported answers at the external positions the
actor actually consults. Its own answers have not been fixed. -/
def Outside (t : History f H Act) (m : Mechanism f Act K V) (w v : H) (x : X) :=
  ∀ k y j, m.uses (y,j) (x,k) → y ≠ x →
    ∀ z, Readout t m w y j z ↔ Readout t m v y j z

def erased (t : History f H Act) (m : Mechanism f Act K V) (w : H) (x y : X) (j : K) (z : V) :=
  y ≠ x ∧ Readout t m w y j z

/-- Can one action meet the rule's demands on the table with
the actor's own reports removed? This table need never occur. -/
def Ready (t : History f H Act) (m : Mechanism f Act K V) (w : H) (x : X) :=
  ∃ b, ∀ k, m.test b k = m.answer (t.source w) x k (erased t m w x)

/-- Only paths entirely inside x are tested. -/
def Terminates (uses : X × K → X × K → Prop) (x : X) :=
  ¬ ∃ c : Nat → K, ∀ n, uses (x,c (n+1)) (x,c n)

def Drift (t : History f H Act) (m : Mechanism f Act K V) (w v : H) (x : X) :=
  ∃ c : Nat → K, ∀ n, m.uses (x,c (n+1)) (x,c n) ∧ Varies t m w v (x,c n)

variable {w v : H} {x g : X} {a : Act}

/-- Substitute a proposed set of actions at x and leave the rest
of the record intact. Test the equation at x only. -/
def LocalSolution (t : History f H Act) (m : Mechanism f Act K V)
    (w : H) (x : X) (acts : Act → Prop) :=
  let table := fun y j z =>
    (y = x ∧ ∃ a, acts a ∧ m.test a j = z) ∨ erased t m w x y j z
  ∀ a, acts a ↔ m.enabled (t.source w) x ∧
    ∀ k, m.test a k = m.answer (t.source w) x k table

/-- A local solution need not extend to a second global history. -/
theorem silentIff (enabled : m.enabled (t.source w) x) :
    LocalSolution t m w x (fun _ => False) ↔ ¬ Ready t m w x := by
  simp only [LocalSolution, false_and, exists_false, and_false, false_or]
  exact ⟨fun law ⟨b,ok⟩ => (law b).mpr ⟨enabled,ok⟩,
    fun none b => ⟨False.elim,fun ok => none ⟨b,ok.2⟩⟩⟩

/-- Without a causal edge back to the actor the two tests
are automatic. The original act answers even the erased table. -/
theorem withoutSelf (law : Governed t m) (given : t.acts w x a)
    (external : ¬ f.cause x x) : Ready t m w x ∧ Terminates m.uses x := by
  constructor
  · refine ⟨a,fun k => (((law w x a).mp given).2 k).trans ?_⟩
    apply m.localAnswer
    intro y j edge z
    have other : y ≠ x := by
      rintro rfl
      exact external (m.causal _ _ edge)
    exact ⟨fun hit => ⟨other,hit⟩,And.right⟩
  · rintro ⟨c,steps⟩
    exact external (m.causal _ _ (steps 0))

theorem stillActs (law : Governed t m) (given : t.acts w x a)
    (same : t.source w = t.source v) (outside : Outside t m w v x)
    (ready : Ready t m w x) : ∃ b, t.acts v x b := by
  apply Classical.byContradiction
  intro gone
  obtain ⟨b,ok⟩ := ready
  have en := ((law w x a).mp given).1
  refine gone ⟨b,(law v x b).mpr ⟨same ▸ en,fun k => ?_⟩⟩
  rw [ok k,same]
  apply m.localAnswer
  intro y j edge z
  constructor
  · exact fun yes => (outside k y j edge yes.1 z).mp yes.2
  · intro hit
    have other : y ≠ x := by
      rintro rfl
      obtain ⟨d,act,_⟩ := hit
      exact gone ⟨d,act⟩
    exact ⟨other,(outside k y j edge other z).mpr hit⟩

/-- When the actor continues to act, losing the old determination
is exactly a regress of changed answers inside the actor. We do
not assume that distinct actions have different test results. -/
theorem lossIff (law : Governed t m) (given : Determines t w g x a)
    (same : t.source w = t.source v) (outside : Outside t m w v x)
    (active : ∃ b, t.acts v x b) :
    ¬ Determines t v g x a ↔ Drift t m w v x := by
  have back (k : K) (changed : Varies t m w v (x,k)) :
      ∃ j, m.uses (x,j) (x,k) ∧ Varies t m w v (x,j) := by
    obtain ⟨⟨y,j⟩,edge,diff⟩ := earlierActive law same (i := (x,k))
      ⟨a,given.1⟩ active changed
    have eq : y = x := Classical.byContradiction fun ne => diff (outside k y j edge ne)
    subst y
    exact ⟨j,edge,diff⟩
  constructor
  · intro lost
    have first : ∃ j, Varies t m w v (x,j) := by
      apply Classical.byContradiction
      intro none
      apply lost
      apply completeCause law given v same
      intro k y j edge
      by_cases eq : y = x
      · subst y
        exact Classical.byContradiction fun diff => none ⟨j,diff⟩
      exact outside k y j edge eq
    obtain ⟨j,start⟩ := first
    let D := {k // Varies t m w v (x,k)}
    have step (k : D) : ∃ l : D, m.uses (x,l.val) (x,k.val) := by
      obtain ⟨l,edge,diff⟩ := back k.val k.property
      exact ⟨⟨l,diff⟩,edge⟩
    let c := Nat.rec (motive := fun _ => D) ⟨j,start⟩ (fun _ k => Classical.choose (step k))
    exact ⟨fun n => (c n).val,fun n => ⟨Classical.choose_spec (step (c n)),(c n).property⟩⟩
  · rintro ⟨c,steps⟩ remains
    apply (steps 0).2
    intro z
    have agrees (u : H) (does : t.acts u x a) (b : Act) (act : t.acts u x b) :
        m.test a (c 0) = m.test b (c 0) :=
      (((law u x a).mp does).2 _).trans (((law u x b).mp act).2 _).symm
    exact ⟨fun ⟨b,act,eq⟩ => ⟨a,remains.1,(agrees w given.1 b act).trans eq⟩,
      fun ⟨b,act,eq⟩ => ⟨a,given.1,(agrees v remains.1 b act).trans eq⟩⟩

end Cancellation

/-- I.27. Changing only the actor's own contribution cannot erase
or replace the given act under these two independent local tests. -/
theorem p27 (law : Governed t m) {g x : X} {w v : H} {a : Act}
    (given : Determines t w g x a) (same : t.source w = t.source v)
    (outside : Cancellation.Outside t m w v x) (ready : Cancellation.Ready t m w x)
    (stop : Cancellation.Terminates m.uses x) : Determines t v g x a := by
  have active := Cancellation.stillActs law given.1 same outside ready
  apply Classical.byContradiction
  intro lost
  obtain ⟨c,chain⟩ := (Cancellation.lossIff law given same outside active).mp lost
  exact stop ⟨c,fun n => (chain n).1⟩

def Descent (t : History f H Act) (m : Mechanism f Act K V) (w v : H) :=
  ∃ chain : Nat → X × K, ∀ n, m.uses (chain (n+1)) (chain n) ∧ Varies t m w v (chain n)

theorem traceFrom {w v : H} {g : X} (law : Governed t m) (same : t.source w = t.source v)
    (localActs : ∀ u x, Settled t g u x) {i : X × K} (diff : Varies t m w v i) :
    ∃ chain : Nat → X × K, chain 0 = i ∧ ∀ n, m.uses (chain (n+1)) (chain n) ∧
      Varies t m w v (chain n) := by
  let D := {j // Varies t m w v j}
  have step (j : D) : ∃ k : D, m.uses k.val j.val := by
    obtain ⟨k,edge,yes⟩ := earlier law same localActs j.property
    exact ⟨⟨k,yes⟩,edge⟩
  let chain : Nat → D := Nat.rec (motive := fun _ => D) ⟨i,diff⟩
    (fun _ j => Classical.choose (step j))
  exact ⟨fun n => (chain n).val,rfl,fun n => ⟨Classical.choose_spec (step (chain n)),(chain n).property⟩⟩

theorem traceVariation {w v : H} {g : X} (law : Governed t m) (same : t.source w = t.source v)
    (localActs : ∀ u x, Settled t g u x) {i : X × K} (diff : Varies t m w v i) :
    Descent t m w v := by
  obtain ⟨chain,_,steps⟩ := traceFrom law same localActs diff
  exact ⟨chain,steps⟩

/-- A sufficient structural criterion on tests alone. The relation
on things may still admit arbitrarily long or infinite causal chains. -/
def GroundedTests (m : Mechanism f Act K V) :=
  ¬ ∃ chain : Nat → X × K, ∀ n, m.uses (chain (n+1)) (chain n)

theorem noDrift (base : GroundedTests m) (w v : H) : ¬ Descent t m w v :=
  fun ⟨chain,all⟩ => base ⟨chain,fun n => (all n).1⟩

/-- Read the order of production from paths through the actual events.
An event of x is an immediate input to y if it causes y. -/
inductive EventOrder (f : Frame X A W) (event : X → Act → X) (acts : X → Act → Prop) :
    X → X → Prop where
  | step {x y a} : acts x a → f.cause (event x a) y → EventOrder f event acts x y
  | join {x y z} : EventOrder f event acts x y → EventOrder f event acts y z →
      EventOrder f event acts x z

def TracksOrder (t : History f H Act) :=
  ∀ w, t.precedes w = EventOrder f t.event (t.acts w)

def Invariable (t : History f H Act) (g : X) :=
  (∀ x, ∃ a, ∀ w, Determines t w g x a ∧ ∀ b, t.acts w x b → b = a) ∧
  (∀ w x, t.present w x) ∧ ∀ w v, t.precedes w = t.precedes v

def GroundedAt (m : Mechanism f Act K V) (x : X) :=
  ¬ ∃ chain : Nat → X × K, (chain 0).1 = x ∧ ∀ n, m.uses (chain (n+1)) (chain n)

theorem groundedAt (base : GroundedTests m) (x : X) : GroundedAt m x :=
  fun ⟨chain,_,edges⟩ => base ⟨chain,edges⟩

def Stable (t : History f H Act) (g x : X) :=
  ∃ a, ∀ w, Determines t w g x a ∧ ∀ b, t.acts w x b → b = a

/-- The pointwise conclusion needs no restriction on causes outside
the ancestry of x. Only the final clause compares production orders. -/
theorem stableHistories (h : Ground f) (p : Production f) (op : Operation p t m) :
    ∃ g, Root f g ∧ (∀ x, GroundedAt m x → Stable t g x) ∧
      (GroundedTests m → TracksOrder t → Invariable t g) := by
  obtain ⟨g,r,all⟩ := totalOperation h p op
  have same (w v) := (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  have point (x) (base : GroundedAt m x) : Stable t g x := by
    obtain ⟨a,det,_⟩ := (all t.initial x).2
    refine ⟨a,fun w => ?_⟩
    have inputs : Cancellation.Outside t m t.initial w x := by
      intro k y j edge _
      apply Classical.byContradiction
      intro no
      obtain ⟨path,start,steps⟩ := traceFrom op.law (same t.initial w) all (i := (y,j)) no
      let seq : Nat → X × K := fun n => Nat.casesOn (motive := fun _ => X × K) n (x,k) path
      apply base
      refine ⟨seq,rfl,?_⟩
      intro n
      cases n with
      | zero => change m.uses (path 0) (x,k); rw [start]; exact edge
      | succ n => exact (steps n).1
    have en := ((op.law _ _ _).mp det.1).1
    have ready : Cancellation.Ready t m t.initial x := op.represent _ _ en _
    have stop : Cancellation.Terminates m.uses x := by
      rintro ⟨c,steps⟩
      exact base ⟨fun n => (x,c n),rfl,steps⟩
    have fixed := p27 op.law det (same _ _) inputs ready stop
    obtain ⟨_,_,unique⟩ := (all w x).2
    exact ⟨fixed,fun c act => (unique c act).trans (unique a fixed.1).symm⟩
  refine ⟨g,r,point,fun base order =>
    ⟨fun x => point x (groundedAt base x),fun w x => (all w x).1,?_⟩⟩
  intro w v
  have eq : t.acts w = t.acts v := by
    funext x a
    obtain ⟨b,only⟩ := point x (groundedAt base x)
    exact propext ⟨fun act => ((only w).2 a act).symm ▸ (only v).1.1,
      fun act => ((only v).2 a act).symm ▸ (only w).1.1⟩
  rw [order,order,eq]

theorem pointwiseAction (h : Ground f) (p : Production f) (op : Operation p t m)
    {x : X} (base : GroundedAt m x) : ∃ g, Root f g ∧ Stable t g x := by
  obtain ⟨g,r,point,_⟩ := stableHistories h p op
  exact ⟨g,r,point x base⟩

theorem globalOrder (h : Ground f) (p : Production f) (op : Operation p t m)
    (base : GroundedTests m) (order : TracksOrder t) : ∃ g, Root f g ∧ Invariable t g := by
  obtain ⟨g,r,_,global⟩ := stableHistories h p op
  exact ⟨g,r,global base order⟩

end Ethica.Proofs.I
