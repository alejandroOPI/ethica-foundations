import Ethica.Proofs.SharedKnowledge

namespace Ethica.Proofs.II

open I PartII CommonFeatures

variable {X A W C T O K : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {q : Scope f T} {concepts : Concepts f p.express C}

namespace EssentialKnowledge

/-- Read the basic prerequisites of an idea and the attributes of
their bearers. No divine name or privileged idea is built in. -/
def profile (i : Ideas f) (y : X) (z : X) (a : A) :=
  IdeaOrder f i (i.idea z) y ∧ Basic f z ∧ f.has z a

/-- Thinking of a mode under a second attribute can leave the
individual unchanged. Only the decoding equation matters here. -/
def sourceProfile (r : ModeIdentity.Reading f) (y z : X) (a : A) :=
  ModeIdentity.order r (r.idea z) y ∧ Basic f z ∧ f.has z a

theorem sourceFor (h : Ground f) (p : Production f) (i : ModeIdentity.Reading f) {g : X}
    (rooted : Root f g) (y z : X) (a : A) :
    sourceProfile i y z a ↔ z = g ∧ f.has g a := by
  obtain ⟨s,r,produces⟩ := I.p18 h p
  rw [rooted.1.2 s r.1.1.1] at produces
  constructor
  · rintro ⟨_,basic,has⟩
    have eq := basic g (h.cognition _ _ (produces z).1)
    exact ⟨eq.symm,eq.symm ▸ has⟩
  · rintro ⟨rfl,has⟩
    refine ⟨?_,rooted.1.1.1.2,has⟩
    simpa only [ModeIdentity.order,i.faithful] using h.cognition _ _ (produces (i.object y)).1

/-- The formal aspect of II.45. Use the same underlying cause
also for ideas whose names need not be in the canonical image. -/
theorem basicSource (h : Ground f) (p : Production f) (i : Ideas f) {g : X}
    (rooted : Root f g) (y z : X) (a : A) :
    profile i y z a ↔ z = g ∧ f.has g a :=
  sourceFor h p (ModeIdentity.named i) rooted y z a

/-- Explanatory roles and requirements refer to the particular
attribute under which this mode follows. The whole divine profile
involves the same subject under every attribute. -/
structure Singular (d : Dating i q) (explain : ExplanationBy concepts)
    (g x : X) (w : W) (t : T) : Prop where
  included : Included p i g x
  present : d.dated (i.idea x) w t
  dates : ∀ v u, d.dated (i.idea x) v u ↔ q.present x v u
  inside : f.inside x g
  dependent : ¬ FromItself f x
  cause : f.cause g x
  order : Path (IdeaOrder f i) (i.idea g) (i.idea x)
  concept : Involves f (i.object (i.idea x)) g
  aspect : ∃ a, p.express x a ∧ ExpressedIdeas p i (i.idea g) (i.idea x) a ∧
    (∀ role, explain.via role x ↔ role = .inl a) ∧
    Requires concepts x (key concepts a) ∧ EternalAspect f g a
  all : ∀ a, profile i (i.idea x) g a

end EssentialKnowledge

open EssentialKnowledge

/-- II.45. The same formal source occurs in all ideas. For an actual
singular thing II.8 supplies formal inclusion and the dated idea,
II.6 specifies the explanatory attribute, and the role version of
I.A4 requires precisely its concept. I.24 separates the ground's
own existence from the dependent existence of this mode. -/
theorem p45 (h : Ground f) (p : Production f) (i : Ideas f) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∀ a, EternalAspect f g a) ∧
      (∀ y z a, profile i y z a ↔ z = g ∧ f.has g a) ∧
      ∀ {T C : Type} {q : Scope f T} (d : Dating i q)
        {concepts : Concepts f p.express C} (explain : ExplanationBy concepts),
        Passage concepts → ∀ x w t, ¬ Substance f x → q.present x w t →
          Singular d explain g x w t := by
  obtain ⟨g,rt,always,eternal⟩ := I.p19 h
  have basic := basicSource h p i rt
  refine ⟨g,rt,always,rt.1.1.2.2.2,eternal,basic,?_⟩
  intro T C q d concepts explain pass x w t mode here
  obtain ⟨s,r,_,_,all,_⟩ := II.byExpression h p i q d.dated
  rw [rt.1.2 s r.1.1.1] at all
  obtain ⟨u,ru,via⟩ := II.fromRoles h p.articulate p.efficacy concepts pass explain
  rw [rt.1.2 u ru.1.1.1] at via
  obtain ⟨a,has,expr⟩ := (all x).1
  obtain ⟨cause,only⟩ := via x a mode expr
  have chain := p7Forward h.cognition i (.edge cause)
  refine ⟨all x,d.complete _ _ _ here,fun w t => ⟨?_,d.complete _ _ _⟩,(rt.2 x).1,
    I.directProduct24 w h.cognition cause (fun eq => mode (eq ▸ rt.1.1.1)),cause,chain,?_,
    ⟨a,expr,((all x).2.2.1 a).mpr ⟨has,expr⟩,only,
      explain.a4 _ _ ((only _).mpr rfl),eternal a⟩,
    fun b => (basic _ _ _).mpr ⟨rfl,rt.1.1.2.1 b⟩⟩
  · intro date
    simpa only [i.faithful] using d.sound _ _ _ date
  · exact ideaInvolves i chain g (by rw [i.faithful]; exact .self _)

namespace EssentialKnowledge

/-- II.45 scholium. At any point of its existence a bounded thing
can have a different singular cause, recursively. The same ground
remains involved at each step and at every such point. Nothing
here supplies an end date or asserts that the mode is unbounded. -/
theorem scholium (h : Ground f) (p : Production f) (i : Ideas f) (d : Dating i q)
    {concepts : Concepts f p.express C} (explain : ExplanationBy concepts)
    (pass : Passage concepts) (laws : DatedLaws q)
    (live : ∀ v u, LiveAt q v u) {x : X} (finite : ModeWithGap q x) :
    ∃ g, Root f g ∧ Necessary f g ∧ ∀ w t, q.present x w t →
      ∃ chain : Nat → X, chain 0 = x ∧ ∀ n,
        Link q (chain (n+1)) (chain n) ∧ Singular d explain g (chain n) w t := by
  obtain ⟨g,rt,necessary,_,_,_,all⟩ := p45 h p i
  refine ⟨g,rt,necessary,fun w t here => ?_⟩
  obtain ⟨chain,start,now,links,_⟩ := I.regressFromOrigin h q laws (live w t) finite here
  exact ⟨chain,start,fun n => ⟨(links n).2,all d explain pass _ _ _ (links n).1.1 (now n)⟩⟩

def feature (i : Ideas f) (_ : W) (x : X) := profile i (i.idea x)

theorem uniform (h : Ground f) (p : Production f) (i : Ideas f) (y z : X) :
    profile i y = profile i z := by
  obtain ⟨g,_,_,_,_,same,_⟩ := p45 h p i
  exact funext fun u => funext fun a => propext ((same y u a).trans (same z u a).symm)

theorem common (h : Ground f) (p : Production f) (i : Ideas f) (part : X → X → Prop) :
    Common f part (fun _ y => i.aspect y = i.extension) (feature i) :=
  ⟨fun _ _ _ _ _ _ _ => uniform h p i _ _,fun _ _ _ _ _ _ => uniform h p i _ _⟩

/-- Two successive levels of objective dependence. Record the
prerequisites of this idea and what those prerequisites require.
The test does not ask which thing is basic or what it possesses. -/
def graph (i : Ideas f) (y z u : X) :=
  IdeaOrder f i (i.idea z) y ∧ IdeaOrder f i (i.idea u) (i.idea z)

/-- Read the sources on a self-loop with no distinct prerequisite.
An affirmative result for such a source is returned at every
attribute. Its correctness uses the full divine profile of I.D6. -/
def recover (relation : X → X → Prop) (z : X) (_ : A) :=
  relation z z ∧ ∀ u, relation z u → u = z

def sourceGraph (r : ModeIdentity.Reading f) (y z u : X) :=
  ModeIdentity.order r (r.idea z) y ∧ ModeIdentity.order r (r.idea u) (r.idea z)

/-- The same decoder reads both presentations of the idea order.
No inequality between the object, its idea and the next idea enters. -/
theorem recoverFor (i : ModeIdentity.Reading f) {g : X} (rt : Root f g)
    (basic : ∀ y z a, sourceProfile i y z a ↔ z = g ∧ f.has g a) (y : X) :
    recover (A := A) (sourceGraph i y) = sourceProfile i y := by
  funext z a
  apply propext
  rw [basic]
  constructor
  · rintro ⟨loop,only⟩
    have fromRoot := ((basic (i.idea z) g a).mpr ⟨rfl,rt.1.1.2.1 a⟩).1
    exact ⟨(only g ⟨loop.1,fromRoot⟩).symm,rt.1.1.2.1 a⟩
  · rintro ⟨rfl,has⟩
    refine ⟨⟨((basic y _ _).mpr ⟨rfl,has⟩).1,((basic (i.idea z) _ _).mpr ⟨rfl,has⟩).1⟩,?_⟩
    exact fun u edge => rt.1.1.1.2 u (by simpa only [ModeIdentity.order,i.faithful] using edge.2)

/-- Two successive inputs identify the very same source for a
part and its whole, including when either is its own idea. -/
theorem sharedSource (r : ModeIdentity.Reading f) {g : X} (rt : Root f g)
    (basic : ∀ y z a, sourceProfile r y z a ↔ z = g ∧ f.has g a)
    (x y : X) :
    recover (A := A) (sourceGraph r x) = sourceProfile r y := by
  rw [recoverFor r rt basic]
  exact funext fun z => funext fun a => propext ((basic x z a).trans (basic y z a).symm)

theorem recovered (h : Ground f) (p : Production f) (i : Ideas f) (y : X) :
    recover (A := A) (graph i y) = profile i y := by
  obtain ⟨g,rt,_,_,_,basic,_⟩ := p45 h p i
  exact recoverFor (ModeIdentity.named i) rt basic y

/-- A stronger test than comparing ideas in a fixed frame. The
ordering, object map and even the identity of the ground may vary
with the interpretation. The same decoder works throughout. -/
theorem across {S : Type} {frames : S → Frame X A W} (h : ∀ s, Ground (frames s))
    (powers : ∀ s, Production (frames s)) (ideas : ∀ s, Ideas (frames s)) (name : S → X) :
    ∃ j : Judgment S (X → X → Prop) (X → A → Prop),
      j.signal = (fun s => graph (ideas s) (name s)) ∧
      j.reality = (fun s => profile (ideas s) (name s)) ∧ j.interpret = recover ∧
      Adequate j ∧ ∀ s, Accurate j s := by
  have exactAt (s) := recovered (h s) (powers s) (ideas s) (name s)
  refine ⟨⟨_,_,recover,fun s => ⟨s,rfl,exactAt s⟩⟩,rfl,rfl,rfl,?_,exactAt⟩
  exact fun s t same => (exactAt s).symm.trans ((congrArg recover same).trans (exactAt t))

/-- In the formal reading the mark is the basic content recoverable
from the event's own idea. No mark of an unrelated property can
be obtained in this way without the universal argument of II.45. -/
def response (h : Ground f) (p : Production f) (i : Ideas f) (part : X → X → Prop)
    (body x e : X) (r : CausalAccount f) :
    Response r body x e part (feature i) (X → A → Prop) where
  left := body
  right := x
  first := .inl rfl
  second := .inl rfl
  mix left _ := left
  mark z := recover (graph i (i.idea z))
  law _ _ := (recovered h p i _).trans (uniform h p i _ _)

end EssentialKnowledge

/-- II.46. Extract a complete account of the source and its attributes
from any idea, including an idea of a part. In a single frame this
content agrees everywhere, before any claim of explicit awareness. -/
theorem p46 (h : Ground f) (p : Production f) (i : Ideas f) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∀ a, EternalAspect f g a) ∧
      (∀ y z a, profile i y z a ↔ z = g ∧ f.has g a) ∧
      (∀ y, recover (graph i y) = profile i y) ∧
      (∀ y z, profile i y = profile i z) ∧
      ∀ part, Common f part (fun _ y => i.aspect y = i.extension) (feature i) := by
  obtain ⟨g,rt,nec,inf,eternal,basic,_⟩ := p45 h p i
  exact ⟨g,rt,nec,inf,eternal,basic,recovered h p i,uniform h p i,common h p i⟩

namespace EssentialKnowledge

/-- Apply II.38 at a known external body. The encounter and its
registered perception are additional to the formal agreement. -/
theorem atContact {o : Observer i O} (d : Trials o Nat) (h : Ground f)
    (p : Production f) {r : CausalAccount f} {body x : X} {n : Nat}
    (ev : BodyEvidence o p r body K) (reg : d.Registered r body)
    (ne : body ≠ x) (test : ExternalPresence.Test d r body n x)
    (known : ExternalPresence.knows d n x) (extended : i.aspect x = i.extension)
    (part : X → X → Prop) :
    (∃ e, Perceived d r body n x e (feature i)) ∧
    (∀ (a : Form.Display o) depth, Profiles.Settled (a.atLevel depth)
      (fun v => feature i v body) (d.date n)) ∧
    ∀ y, ExternalPresence.knows d n y → i.aspect y = i.extension →
      ∀ z, z = y ∨ part y z → Profiles.Settled (o.view (i.idea o.subject))
        (fun v => feature i v z) (d.date n) := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := p46 h p i
  exact II.p38 d h p ev reg ne test known extended (all part)
    (fun e _ => ⟨response h p i part body x e r,fun {_ _} eq => eq⟩)

end EssentialKnowledge

end Ethica.Proofs.II
