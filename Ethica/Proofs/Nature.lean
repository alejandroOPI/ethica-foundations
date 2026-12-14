import Ethica.Proofs.Divinity

namespace Ethica.Proofs.I

variable {X A W : Type} {f : Frame X A W}

structure Ground (f : Frame X A W) : Prop where
  classification : A1 f
  cognition : A4 f
  existing : ExistingThing f
  /-- I.7 is applied only to substances. No explanation for a varying mode is supplied. -/
  reasons : Nonempty (SubstanceReasons f)
  distinction : DiscernibleOn f (Substance f)
  unity : AttributeUnity f
  fixed : FixedModes f
  abundant : Abundant A
  joint : Pairwise f
  endowed : Endowed f

def Root (f : Frame X A W) (g : X) :=
  Sole f g ∧ ∀ x, f.inside x g ∧ (x = g ∨ f.needs x g) ∧
    ∀ w, f.holds w x → f.holds w g

theorem root (h : Ground f) : ∃ g, Root f g := by
  obtain ⟨r⟩ := h.reasons
  exact p15 f h.classification h.cognition h.existing r h.distinction
    h.unity h.fixed h.abundant h.joint h.endowed

theorem Ground.realized (h : Ground f) {s : X} (sub : Substance f s) :
    ∃ w, f.holds w s := by
  obtain ⟨g,r⟩ := root h
  obtain ⟨w,x,here,_⟩ := h.existing
  rw [r.1.2 _ sub]
  exact ⟨w,(r.2 x).2.2 w here⟩

def Effects (express : X → A → Prop) (profile : A → Prop) (x : X) :=
  ∃ a, profile a ∧ express x a

def Articulate (f : Frame X A W) (express : X → A → Prop) :=
  ∀ x s, Substance f s → f.inside x s → ∃ a, express x a

def Efficacy (f : Frame X A W) (express : X → A → Prop) :=
  ∀ s x a, Substance f s → f.has s a → express x a → f.cause s x

structure Production (f : Frame X A W) where
  express : X → A → Prop
  articulate : Articulate f express
  efficacy : Efficacy f express

def Follows (p : Production f) (s : X) := Effects p.express (f.has s)

/-- Read "the more ... the more" in the demonstration of I.16
on finite descriptions. Adding an attribute yields a consequence
outside the previous range. It can also follow in other ways. -/
def FiniteGrowth (express : X → A → Prop) :=
  ∀ (prior : List A) a, a ∉ prior →
    PartI.Reality.Enriches (Effects express (· ∈ prior)) (Effects express (· ∈ a :: prior))

theorem freshIff (express : X → A → Prop) :
    FiniteGrowth express ↔ ∀ (prior : List A) a, a ∉ prior →
      ∃ x, express x a ∧ ∀ b ∈ prior, ¬ express x b := by
  constructor
  · intro growth prior a new
    obtain ⟨_,x,⟨b,mem,yes⟩,no⟩ := growth prior a new
    have eq := (List.mem_cons.mp mem).resolve_right (fun old => no ⟨b,old,yes⟩)
    exact ⟨x,eq ▸ yes,fun c old h => no ⟨c,old,h⟩⟩
  · intro fresh prior a new
    obtain ⟨x,yes,no⟩ := fresh prior a new
    exact ⟨fun _ ⟨b,mem,h⟩ => ⟨b,List.mem_cons_of_mem a mem,h⟩,
      x,⟨a,by simp,yes⟩,fun ⟨b,mem,h⟩ => no b mem h⟩

theorem growthOfDistinctive {express : X → A → Prop} (unique : Distinctive express) :
    FiniteGrowth express := by
  apply (freshIff express).mpr
  intro prior a new
  obtain ⟨x,yes,only⟩ := unique a
  exact ⟨x,yes,fun b old h => new ((only b h).symm ▸ old)⟩

def ManyWays (express : X → A → Prop) (profile : A → Prop) :=
  ∃ ways : Nat → A, ∃ effects : Nat → X,
    (∀ i j, ways i = ways j → i = j) ∧ (∀ i j, effects i = effects j → i = j) ∧
    (∀ i, profile (ways i) ∧ express (effects i) (ways i)) ∧
    ∀ i j, i < j → ¬ express (effects j) (ways i)

theorem increasingEffects {express : X → A → Prop} (growth : FiniteGrowth express)
    (ways : Nat → A) (inj : ∀ i j, ways i = ways j → i = j)
    (profile : A → Prop) (has : ∀ i, profile (ways i)) : ManyWays express profile := by
  let prior := fun n => (List.range n).map ways
  have fresh (n) : ways n ∉ prior n := by
    intro old
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp old
    exact (Nat.ne_of_lt (List.mem_range.mp mem)) (inj _ _ eq)
  have step (n) := (freshIff _).mp growth (prior n) (ways n) (fresh n)
  let xs := fun i => Classical.choose (step i)
  have spec (i) : express (xs i) (ways i) ∧ ∀ b ∈ prior i, ¬ express (xs i) b :=
    Classical.choose_spec (step i)
  have later (i j) (lt : i < j) : ¬ express (xs j) (ways i) :=
    (spec j).2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)
  have diff (i j) (lt : i < j) (eq : xs i = xs j) : False :=
    later i j lt (eq ▸ (spec i).1)
  refine ⟨ways,xs,inj,?_,fun i => ⟨has i,(spec i).1⟩,later⟩
  intro i j eq
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt => diff j i gt eq.symm))
    (Nat.le_of_not_gt (fun gt => diff i j gt eq))

/-- Separate the universal and infinite clauses. The first is
equivalent to articulation after I.15. Only the second uses
growth. Neither infers causal efficacy or occurrence of modes. -/
theorem p16 (h : Ground f) (express : X → A → Prop) :
    ∃ g, Root f g ∧ Necessary f g ∧
      (Articulate f express ↔ ∀ x, Effects express (f.has g) x) ∧
      (FiniteGrowth express → ManyWays express (f.has g)) := by
  obtain ⟨g,r⟩ := root h
  obtain ⟨rules⟩ := h.reasons
  have always := (p7 f h.cognition rules r.1.1.1 (h.realized r.1.1.1)).2
  obtain ⟨ways,inj,has⟩ := r.1.1.2.2.1
  refine ⟨g,r,always,⟨?_,?_⟩,fun growth => increasingEffects growth ways inj _ has⟩
  · intro art x
    obtain ⟨a,yes⟩ := art x g r.1.1.1 (r.2 x).1
    exact ⟨a,r.1.1.2.1 a,yes⟩
  · intro all x _ _ _
    obtain ⟨a,_,yes⟩ := all x
    exact ⟨a,yes⟩

/-- The coverage clause alone, independent of growth and causal efficacy. -/
theorem coverageOnly (h : Ground f) (express : X → A → Prop) (art : Articulate f express) :
    ∃ g, Root f g ∧ Necessary f g ∧ ∀ x, Effects express (f.has g) x := by
  obtain ⟨g,r,always,range,_⟩ := p16 h express
  exact ⟨g,r,always,range.mp art⟩

def Plenitude (express : X → A → Prop) (profile : A → Prop) :=
  (∀ x, Effects express profile x) ∧ ManyWays express profile

theorem p16Full (h : Ground f) (express : X → A → Prop)
    (art : Articulate f express) (growth : FiniteGrowth express) :
    ∃ g, Root f g ∧ Necessary f g ∧ Plenitude express (f.has g) := by
  obtain ⟨g,r,always,range,many⟩ := p16 h express
  exact ⟨g,r,always,range.mp art,many growth⟩

theorem p17 (h : Ground f) (express : X → A → Prop) (art : Articulate f express) :
    ∃ g, Root f g ∧ (∀ x, f.cause g x → Effects express (f.has g) x) ∧
      ∀ y, f.cause y g → y = g := by
  obtain ⟨g,r,_,all⟩ := coverageOnly h express art
  exact ⟨g,r,fun x _ => all x,fun y cause => r.1.1.1.2 y (h.cognition y g cause)⟩

theorem p16Cor (h : Ground f) (express : X → A → Prop) (art : Articulate f express) :
    Efficacy f express ↔ ∃ g, Root f g ∧ ∀ x, f.cause g x := by
  obtain ⟨g,r,_,all⟩ := coverageOnly h express art
  constructor
  · intro law
    refine ⟨g,r,fun x => ?_⟩
    obtain ⟨a,feature,expression⟩ := all x
    exact law g x a r.1.1.1 feature expression
  · rintro ⟨s,rs,causes⟩ y x _ sub _ _
    exact (rs.1.2 _ sub).symm ▸ causes x

theorem p18 (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ f.inside x g := by
  obtain ⟨g,r,all⟩ := (p16Cor h p.express p.articulate).mp p.efficacy
  exact ⟨g,r,fun x => ⟨all x,(r.2 x).1⟩⟩

def EternalAspect (f : Frame X A W) (g : X) (a : A) := ∀ w, f.holds w g ∧ f.has g a

theorem p19 (h : Ground f) : ∃ g, Root f g ∧ Necessary f g ∧ ∀ a, EternalAspect f g a := by
  obtain ⟨g, r⟩ := root h
  obtain ⟨book⟩ := h.reasons
  have always := (p7 f h.cognition book r.1.1.1 (h.realized r.1.1.1)).2
  exact ⟨g, r, always, fun a w => ⟨always w, r.1.1.2.1 a⟩⟩

theorem eternalProfile (h : Ground f) : ∃ g, Root f g ∧ f.has g = EternalAspect f g := by
  obtain ⟨g, r, _, eternal⟩ := p19 h
  exact ⟨g, r, funext fun a => propext ⟨fun _ => eternal a, fun _ => r.1.1.2.1 a⟩⟩

structure Constitution (f : Frame X A W) (N : Type) where
  components : N → A → Prop
  essence : X → N
  existence : X → N
  d4 : ∀ s, Substance f s → components (essence s) = f.has s
  d8 : ∀ s, Substance f s → components (existence s) = EternalAspect f s

def Individuates {N : Type} (c : Constitution f N) := Function.Injective c.components

theorem p20 {N : Type} (h : Ground f) (c : Constitution f N) (unique : Individuates c) :
    ∃ g, Root f g ∧ c.essence g = c.existence g := by
  obtain ⟨g, r, same⟩ := eternalProfile h
  exact ⟨g, r, unique ((c.d4 g r.1.1.1).trans (same.trans (c.d8 g r.1.1.1).symm))⟩

/-- Read “in se ... considerata” in the demonstration of I.24 as
requiring both necessary existence and conceptual independence. -/
def Intrinsic (f : Frame X A W) (x : X) :=
  Necessary f x ∧ ∀ y, f.needs x y → y = x

theorem extrinsic (a4 : A4 f) {x g : X} (produced : f.cause g x) (distinct : g ≠ x) :
    ¬ Intrinsic f x :=
  fun own => distinct (own.2 g (a4 g x produced))

def Admissible (f : Frame X A W) (w : W) (available : X → Prop) (x : X) :=
  f.holds w x ∧ ∀ y, f.needs x y → available y

def FromItself (f : Frame X A W) (x : X) :=
  ∀ w available, available x → Admissible f w available x

theorem intrinsicIff {x : X} (w : W) :
    FromItself f x ↔ Intrinsic f x := by
  exact ⟨fun own => ⟨fun v => (own v (fun _ => True) trivial).1,
    (own w (fun y => y = x) rfl).2⟩,
    fun own v available here => ⟨own.1 v, fun y need => (own.2 y need).symm ▸ here⟩⟩

/-- I.24. A4 names the missing concept in any attempt to understand
the product alone. The argument applies to every distinct producer,
including God. Neither the existence of a state nor I.18 is needed. -/
theorem p24 (a4 : A4 f) {g x : X} (produced : f.cause g x) (distinct : g ≠ x) :
    ¬ Intrinsic f x ∧ ∀ w available, Admissible f w available x → available g :=
  ⟨extrinsic a4 produced distinct,fun _ _ test => test.2 g (a4 g x produced)⟩

/-- The quantified test of admission needs at least one state. -/
theorem directProduct24 (w : W) (a4 : A4 f) {g x : X}
    (produced : f.cause g x) (distinct : g ≠ x) : ¬ FromItself f x :=
  fun own => (p24 a4 produced distinct).1 ((intrinsicIff w).mp own)

/-- The source's positive standing is a consequence of I.7 and
the definition of substance. It needs no production law. -/
theorem substanceFromItself (a4 : A4 f) (book : SubstanceReasons f) {s : X}
    (sub : Substance f s) (actual : ∃ w, f.holds w s) : FromItself f s :=
  fun w _ here => ⟨(p7 f a4 book sub actual).2 w,fun y need => (sub.2 y need).symm ▸ here⟩

/-- The converse requires coverage by the source. Keep it separate
from the forward inference in the text. -/
theorem productsIff (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ FromItself f g ∧
      ∀ x, (f.cause g x ∧ g ≠ x) ↔ ¬ FromItself f x := by
  obtain ⟨g, r, caused⟩ := p18 h p
  obtain ⟨book⟩ := h.reasons
  have actual := h.realized r.1.1.1
  have alone := substanceFromItself h.cognition book r.1.1.1 actual
  obtain ⟨w,_⟩ := actual
  exact ⟨g, r, alone, fun x =>
    ⟨fun ⟨cause, ne⟩ => directProduct24 w h.cognition cause ne,
     fun dependent => ⟨(caused x).1, fun same => dependent (same ▸ alone)⟩⟩⟩

end Ethica.Proofs.I
