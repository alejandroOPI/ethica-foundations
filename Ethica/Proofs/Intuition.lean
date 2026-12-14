import Ethica.Proofs.Remedies

namespace Ethica.Proofs.V

open PartIII Affect

variable {X A W S O V T H Rule Act N K : Type} {world : World X}
  {f : I.Frame X A W} {o : I.Order f H Rule} {l : III.Life world T Act}
  {p : I.Production f} (d : III.Dynamics l o N) (topic : K → S → X)

/-- Knowledge of the actual essence of a particular, tested over
situations compatible with the evidence. -/
def particular (view : S → O) (k : K) :=
  PartII.Determines view (fun s => d.essence (topic k s))

def expression (g : X) (s : S) (k : K) := d.perform (o.law g (topic k s))

def natures (s : S) (k : K) := d.essence (topic k s)

/-- I.18 supplies the cause of existence, hence the requirement by
A4. The last equality is an explicit commitment of Dynamics. -/
theorem sourceLaw (h : I.Ground f) (p : I.Production f) {g : X} (root : I.Root f g) :
    ∀ x, f.cause g x ∧ f.needs x g ∧ d.response (d.essence x) = d.perform (o.law g x) := by
  obtain ⟨z,rz,all⟩ := I.p18 h p
  rw [root.1.2 z rz.1.1.1] at all
  exact fun x => ⟨(all x).1,h.cognition _ _ (all x).1,d.nature g x root.1.1⟩

/-- The intuition case of II.41 and the comparison in V.24 use
only the responses tested on this question. No claim about
efficient production of the essence is used. -/
theorem readNature {g : X} (divine : I.Divine f g) (subject : S → X)
    (view : S → O) (tests : Option X → Prop)
    (read : ∀ s t, view s = view t → ∀ c, tests c →
      d.perform (o.law g (subject s)) c = d.perform (o.law g (subject t)) c)
    (separate : ∀ s t, (∀ c, tests c →
      d.response (d.essence (subject s)) c = d.response (d.essence (subject t)) c) →
      d.essence (subject s) = d.essence (subject t)) :
    PartII.Determines view (fun s => d.essence (subject s)) := by
  intro s t same
  apply separate s t
  rw [d.nature g _ divine,d.nature g _ divine]
  exact read s t same

def separatesActual :=
  ∀ x y, d.response (d.essence x) = d.response (d.essence y) → d.essence x = d.essence y

/-- Compare subjects only when they are alternatives for one question. -/
def separatesOn :=
  ∀ k s t, d.response (d.essence (topic k s)) = d.response (d.essence (topic k t)) →
    d.essence (topic k s) = d.essence (topic k t)

theorem separatesActual.onTopics (all : separatesActual d) : separatesOn d topic :=
  fun _ _ _ => all _ _

theorem expressionIff (unique : separatesOn d topic) {g : X} (divine : I.Divine f g)
    (view : S → O) :
    particular d topic view = IV.manifestation d g topic view := by
  funext k
  apply propext
  constructor
  · intro known s t same
    dsimp only
    rw [← d.nature g _ divine,← d.nature g _ divine]
    exact congrArg d.response (known s t same)
  · intro seen
    exact readNature d divine (topic k) view (fun _ => True)
      (fun s t same c _ => congrFun (seen s t same) c)
      (fun s t agree => unique k s t (funext fun c => agree c trivial))

/-- Test necessity using the complete response on the very question
at issue. This concerns recovery of each answer, not a count of gains. -/
theorem topicCost {g : X} (divine : I.Divine f g) :
    separatesOn d topic ↔ ∀ (view : S → Option X → Act) k,
      IV.manifestation d g topic view k → particular d topic view k := by
  constructor
  · intro sep view
    rw [expressionIff d topic sep divine]
    exact fun _ => id
  intro recover k s t same
  let view := fun u => d.perform (o.law g (topic k u))
  apply recover view k (fun _ _ eq => eq) s t
  unfold view
  rwa [← d.nature g _ divine,← d.nature g _ divine]

/-- Count determinate expressions of divine power. The set of
attributes of the source itself need not grow. -/
theorem p24 (unique : separatesOn d topic) {g : X} (divine : I.Divine f g)
    (old : S → O) (view : S → V) :
    IV.extendsPower (particular d topic old) (particular d topic view) ↔
      IV.extendsPower (IV.manifestation d g topic old) (IV.manifestation d g topic view) := by
  rw [expressionIff d topic unique divine old,expressionIff d topic unique divine view]

/-- Across arbitrary topics even a single two-subject question
can require the stronger condition on all actual bearers. -/
theorem binaryGrowthIff {g : X} (divine : I.Divine f g) :
    separatesActual d ↔ ∀ question : Unit → Bool → X,
      IV.extendsPower (particular d question III.blank) (particular d question id) →
      IV.extendsPower (IV.manifestation d g question III.blank) (IV.manifestation d g question id) := by
  refine ⟨fun yes q => (p24 d q (yes.onTopics d q) divine _ _).mp,?_⟩
  intro grows x y same
  apply Classical.byContradiction
  intro diff
  let q := fun (_ : Unit) (u : Bool) => if u then x else y
  have revealed (k) : particular d q id k := fun _ _ eq => congrArg (fun u => d.essence (q k u)) eq
  have gain : IV.extendsPower (particular d q III.blank) (particular d q id) :=
    ⟨fun k _ => revealed k,(),revealed (),fun knows => diff (knows true false rfl)⟩
  obtain ⟨_,k,_,missed⟩ := grows q gain
  apply missed
  intro s t _
  dsimp only
  rw [← d.nature g _ divine,← d.nature g _ divine]
  cases s <;> cases t
  · rfl
  · exact same.symm
  · exact same
  · rfl

/-- In a specified history, knowing the exercised contribution
requires a divinely determined act in each case. Compare the
contributions of actual rules across indistinguishable cases. -/
def exercisedAnswer (g : X) (w : H) (view : S → O) (k : K) :=
  ∀ s, ∃ a, I.Determines o.history w g (topic k s) a ∧
    ∀ t, view s = view t → ∀ b, I.Determines o.history w g (topic k t) b →
      d.perform a = d.perform b

/-- The exact additional cost for a question is occurrence of
the determinations it concerns. Test necessity with full information. -/
theorem exerciseCost {g : X} (r : I.Root f g) (w : H) (k : K) :
    (∀ s, ∃ a, I.Determines o.history w g (topic k s) a) ↔
    ∀ {D : Type} (view : S → D),
      IV.manifestation d g topic view k ↔ exercisedAnswer d topic g w view k := by
  have rule {x a} (act : I.Determines o.history w g x a) : a = o.law g x := by
    rw [((o.rule w x a).mp act.1).2,r.1.2 _ (o.divine w).1]
  constructor
  · intro occurs D view
    constructor
    · intro known s
      obtain ⟨a,here⟩ := occurs s
      refine ⟨a,here,fun t same b there => ?_⟩
      rw [rule here,rule there]
      exact known s t same
    intro answer s t same
    obtain ⟨a,here,all⟩ := answer s
    obtain ⟨b,there⟩ := occurs t
    have eq := all t same b there
    rwa [rule here,rule there] at eq
  intro all s
  have known : IV.manifestation d g topic id k :=
    fun _ _ eq => congrArg (fun u => d.perform (o.law g (topic k u))) eq
  obtain ⟨a,here,_⟩ := (all id).mp known s
  exact ⟨a,here⟩

/-- I.29 (total) supplies the occurrences on the functional reading of
action. The comparison now concerns exercises in every lawful history. -/
theorem exercisedGrowth (h : I.Ground f) (real : I.Realizes p o)
    (unique : separatesOn d topic) {g : X} (r : I.Root f g)
    (old : S → O) (view : S → V) (w : H) :
    IV.extendsPower (particular d topic old) (particular d topic view) ↔
      IV.extendsPower (exercisedAnswer d topic g w old) (exercisedAnswer d topic g w view) := by
  obtain ⟨z,rz,all⟩ := I.uniqueActions h p o real
  rw [r.1.2 _ rz.1.1.1] at all
  have matchView {D : Type} (report : S → D) :
      IV.manifestation d g topic report = exercisedAnswer d topic g w report := by
    funext k
    apply propext
    exact (exerciseCost d topic r w k).mp
      (fun s => (all w (topic k s)).imp fun _ hit => hit.1) report
  rw [p24 d topic unique r.1.1 old view,matchView old,matchView view]

/-- Study a specified family of singular things under specified
attributes. The presentation is how the attribute is expressed in
each case, including the responses to possible partners. -/
structure Aspects (p : I.Production f) (topic : K → S → X) where
  aspect : K → A
  mode : ∀ k s, ¬ I.Substance f (topic k s)
  expressed : ∀ k s, p.express (topic k s) (aspect k)

def insight (i : II.Ideas f) (a : Aspects p topic) (g : X) (view : S → O) (k : K) :=
  III.Active (II.essenceView i) ∧ (II.essenceView i).interpret (i.idea g) (a.aspect k) ∧
  (∀ s, ¬ I.Substance f (topic k s) ∧ p.express (topic k s) (a.aspect k) ∧ f.cause g (topic k s)) ∧
  IV.manifestation d g topic view k ∧ particular d topic view k

/-- Compare the rational tasks about these essences only. -/
def supreme (view : S → O) :=
  PartII.Determines (natures d topic) view ∧
  ∀ q : S → Prop, PartII.Determines (natures d topic) q → IV.exercises view q

theorem p25 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (i : II.Ideas f) (a : Aspects p topic) {g : X} (root : I.Root f g) :
    IV.Highest f g ∧ (∀ k, insight d topic i a g (expression d topic g) k) ∧
    supreme d topic (expression d topic g) ∧
    (∀ {D : Type} (other : S → D), ¬ IV.extendsPower (particular d topic (expression d topic g))
      (particular d topic other)) ∧
    ∀ k s n, III.Striving d (topic k s) n ↔ d.response n = expression d topic g s k := by
  obtain ⟨z,rz,active,read,highest,_⟩ := IV.highestProfile b.ground i
  have eq := root.1.2 z rz.1.1.1
  subst z
  have law := sourceLaw d b.ground p root
  have sees (k) : IV.manifestation d g topic (expression d topic g) k :=
    fun _ _ same => congrFun same k
  have knows (k) : particular d topic (expression d topic g) k := by
    rw [expressionIff d topic unique root.1.1]
    exact sees k
  refine ⟨highest,fun k => ⟨active,?_,fun s => ⟨a.mode _ _,a.expressed _ _,(law _).1⟩,sees k,knows k⟩,
    ⟨?_,?_⟩,?_,fun k s n => ?_⟩
  · rw [read]
    exact root.1.1.2.1 _
  · intro s t same
    funext k
    unfold expression
    rw [← (law _).2.2,← (law _).2.2]
    exact congrArg d.response (congrFun same k)
  · intro q about
    apply (IV.exerciseIff _ _).mpr
    apply (IV.executable _ _).mpr
    exact fun s t same => about s t (funext fun k => knows k s t same)
  · intro D other larger
    obtain ⟨_,k,_,missed⟩ := (p24 d topic unique root.1.1 _ _).mp larger
    exact missed (sees k)
  · rw [III.strivingProfile d b, (law _).2.2]
    rfl

/-- The same motive is activated once per available insight. -/
def interest (motive : Affect) (count : Nat) := (III.scale count motive).desire

theorem p26 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (i : II.Ideas f) (a : Aspects p topic) {g : X} (root : I.Root f g)
    (old : S → O) (view : S → V) (motive : Affect) (pleasant : seeks motive)
    {low high : Nat} (before : III.Capacity (insight d topic i a g old) low)
    (after : III.Capacity (insight d topic i a g view) high)
    (more : IV.extendsPower (particular d topic old) (particular d topic view)) :
    interest motive low < interest motive high := by
  have all := (p25 d topic b unique i a root).2.1
  have same {D : Type} (v : S → D) :
      insight d topic i a g v = IV.manifestation d g topic v := by
    funext k
    apply propext
    refine ⟨fun got => got.2.2.2.1,fun seen =>
      ⟨(all k).1,(all k).2.1,(all k).2.2.1,seen,?_⟩⟩
    rw [expressionIff d topic unique root.1.1]
    exact seen
  rw [same] at before after
  exact III.scaledComparison motive (Or.inl pleasant)
    (IV.larger before after ((p24 d topic unique root.1.1 old view).mp more))

/-- Peace here is a gain the mind can itself judge. Compare gains
by inclusion of newly settled questions at this situation. -/
def contentment (old : S → O) (view : S → V) (s : S) :=
  III.activeAffect old view s (III.growth old view)

theorem p27 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (i : II.Ideas f) (a : Aspects p topic) {g : X} (root : I.Root f g)
    (old : S → O) (s : S) (about : PartII.Determines (natures d topic) old)
    (learning : ∃ t, old s = old t ∧ natures d topic s ≠ natures d topic t) :
    contentment old (expression d topic g) s ∧
    ∀ {D : Type} (other : S → D), PartII.Determines (natures d topic) other →
      ∀ q, III.learned old other s q → III.learned old (expression d topic g) s q := by
  have knows := (p25 d topic b unique i a root).2.1
  have enough : PartII.Determines (expression d topic g) (natures d topic) :=
    fun u v same => funext fun k => (knows k).2.2.2.2 u v same
  have preserves {D : Type} (other : S → D) (uses : PartII.Determines (natures d topic) other) :
      PartII.Determines (expression d topic g) other :=
    fun _ _ same => uses _ _ (enough _ _ same)
  have keeps := preserves _ about
  obtain ⟨t,same,diff⟩ := learning
  have gain : III.growth old (expression d topic g) s :=
    ⟨III.preserves keeps _,fun v => natures d topic s = natures d topic v,
      enough s,fun prior => diff (prior t same)⟩
  exact ⟨(III.activeAffectIff _ _ _ _).mpr
    ⟨(III.judgedIff _ _ _).mpr ⟨gain,III.growthDetermined keeps⟩,keeps⟩,
    fun other uses q learned => ⟨III.preserves (preserves other uses) s q learned.1,learned.2⟩⟩

/-- Joy is accompanied by a judgment that this very essence is an
expression of the source's power. The situation can still have
features unrelated to this insight that remain unknown. -/
def creditedInsight (g : X) (k : K) (s t : S) :=
  f.cause g (topic k t) ∧ d.response (d.essence (topic k s)) = expression d topic g t k

theorem p32 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (i : II.Ideas f) (a : Aspects p topic) {g : X} (root : I.Root f g)
    (old : S → O) (s : S) (about : PartII.Determines (natures d topic) old)
    (k : K) (learning : ∃ t, old s = old t ∧ d.essence (topic k s) ≠ d.essence (topic k t)) :
    contentment old (expression d topic g) s ∧
    III.learned old (expression d topic g) s (creditedInsight d topic g k s) ∧
    III.judged (expression d topic g) s (creditedInsight d topic g k s) := by
  obtain ⟨t,prior,missed⟩ := learning
  have gain := (p27 d topic b unique i a root old s about
    ⟨t,prior,fun eq => missed (congrFun eq k)⟩).1
  have law := sourceLaw d b.ground p root
  have actual : creditedInsight d topic g k s s := ⟨(law _).1,(law _).2.2⟩
  have stable : PartII.Determines (expression d topic g) (creditedInsight d topic g k s) := by
    intro u v eq
    unfold creditedInsight
    rw [and_iff_right (law _).1,and_iff_right (law _).1,eq]
  refine ⟨gain,⟨fun u eq => Eq.mp (stable _ _ eq) actual,fun known => ?_⟩,
    (III.judgedIff _ _ _).mpr ⟨actual,stable⟩⟩
  have same := (known t prior).2
  unfold expression at same
  rw [← (law _).2.2] at same
  exact missed (unique k s t same)

end Ethica.Proofs.V
