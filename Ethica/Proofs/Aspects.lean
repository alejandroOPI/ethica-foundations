import Ethica.Proofs.Power

namespace Ethica.Proofs.II

open I

variable {X A W C : Type} {f : Frame X A W} {expr : X → A → Prop}

abbrev Referent (X A : Type) := X ⊕ A

/-- Names can coincide. Some basic concepts may name no attribute. A reference to a particular
object is a different resource from a concept of an attribute. -/
structure Concepts (f : Frame X A W) (expr : X → A → Prop) (C : Type) where
  name : A → C
  conceive : A → (C ⊕ Referent X A → Prop) → Prop
  form : X → (C ⊕ Referent X A → Prop) → Prop

def Transfer (d : Concepts f expr C) :=
  ∀ x a, ¬ Substance f x → expr x a →
    ∀ available, d.conceive a available → d.form x available

def Requires (d : Concepts f expr C) (x : X) (c : C ⊕ Referent X A) :=
  ∀ available, d.form x available → available c

def Particulars (d : Concepts f expr C) (kind : X → Prop) (c : C) :=
  (∃ x, kind x) ∧ ∀ x, kind x → ¬ Substance f x ∧ Requires d x (.inl c)

def AttributeOf (d : Concepts f expr C) (g : X) (kind : X → Prop) (c : C) (a : A) :=
  f.has g a ∧ d.name a = c ∧ EternalAspect f g a ∧ InfiniteInKind f g ∧
  ∀ x, kind x → ModeOf f x g ∧ ∀ b, expr x b ↔ b = a

def key (d : Concepts f expr C) (a : A) : C ⊕ Referent X A := .inl (d.name a)

/-- Preserve only indispensable resources. A different successful
inventory may be used to omit each dispensable resource. -/
def Inherits (d : Concepts f expr C) :=
  ∀ x a, ¬ Substance f x → expr x a → ∀ c,
    Requires d x c → Indispensable (d.conceive a) c

/-- Only the names of attributes expressed by a mode must identify
their attributes among all possible explanatory roles. -/
def Recognizes (d : Concepts f expr C) :=
  ∀ x a, ¬ Substance f x → expr x a → ∀ b, d.name b = d.name a → b = a

/-- A family of presentations may be a proper part of all the ways
of conceiving an attribute. This allows incidental asymmetric choices.
Apply the argument of I.10 to the selected family. -/
def Presentations (d : Concepts f expr C) :=
  ∃ family : A → (C ⊕ Referent X A → Prop) → Prop,
    (∀ a u, family a u → d.conceive a u) ∧
    Exchangeable f (key d) family ∧ Omission f (key d) family

structure Passage (d : Concepts f expr C) : Prop where
  presentations : Presentations d
  inherits : Inherits d
  recognizes : Recognizes d

theorem inheritsOfTransfer (d : Concepts f expr C) (transfer : Transfer d) : Inherits d :=
  fun x a mode expr _ req _ formed => req _ (transfer x a mode expr _ formed)

/-- The previous hypotheses give the new ones. Choose the family of
inventories containing exactly the name, for attributes with a bearer. -/
theorem formerPassage (d : Concepts f expr C) (transfer : Transfer d)
    (a2 : AttributeA2 f (fun a => d.conceive a (fun c => c = key d a)))
    (distinct : Function.Injective d.name) : Passage d := by
  refine ⟨?_,inheritsOfTransfer _ transfer,fun _ _ _ _ _ h => distinct h⟩
  let family := fun a (u : C ⊕ Referent X A → Prop) =>
    (∃ s, Substance f s ∧ f.has s a) ∧ (∀ c, u c ↔ c = key d a)
  refine ⟨family,?_,?_,?_⟩
  · rintro a u ⟨⟨s,sub,has⟩,eq⟩
    have same : u = (fun c => c = key d a) := funext fun c => propext (eq c)
    rw [same]
    exact viaAttributeA2 f _ a2 s a sub has
  · rintro s a sub has _ perm inv fixed u ⟨_,only⟩
    refine ⟨⟨s,sub,has⟩,fun c => (only _).trans ?_⟩
    constructor
    · intro eq
      exact (inv c).symm.trans ((congrArg perm eq).trans fixed)
    · rintro rfl
      exact fixed
  · intro s a sub has
    exact ⟨_,⟨⟨s,sub,has⟩,fun _ => Iff.rfl⟩,.inr (.inr a),by simp [key],by simp [key]⟩

theorem omissionIff (d : Concepts f expr C) : Inherits d ↔
    ∀ x a, ¬ Substance f x → expr x a → ∀ c,
      (∃ u, d.conceive a u ∧ ¬ u c) → ∃ v, d.form x v ∧ ¬ v c := by
  constructor
  · intro h x a mode expr c absent
    obtain ⟨u,formed,missing⟩ := absent
    apply Classical.byContradiction
    intro none
    exact missing (h x a mode expr c (fun v yes => Classical.byContradiction fun no =>
      none ⟨v,yes,no⟩) u formed)
  · intro h x a mode expr c req u yes
    apply Classical.byContradiction
    intro no
    obtain ⟨v,formed,missing⟩ := h x a mode expr c ⟨u,yes,no⟩
    exact missing (req v formed)

theorem singleResource (h : Ground f) (d : Concepts f expr C) (transfer : Transfer d)
    (a2 : AttributeA2 f (fun a => d.conceive a (fun c => c = key d a))) {x : X} {a : A}
    (mode : ¬ Substance f x) (expr : expr x a) :
    d.form x (fun c => c = key d a) := by
  obtain ⟨g, r⟩ := root h
  exact transfer x a mode expr _ (viaAttributeA2 f _ a2 g a r.1.1.1 (r.1.1.2.1 a))

theorem keyOfNeed (h : Ground f) (d : Concepts f expr C)
    (present : Presentations d) (inheritance : Inherits d) {x : X} {a : A}
    (mode : ¬ Substance f x) (expr : expr x a) {c} (need : Requires d x c) :
    c = key d a := by
  obtain ⟨g,r⟩ := root h
  obtain ⟨family,admissible,exchange,omits⟩ := present
  exact (I.p10 f _ family exchange omits r.1.1.1 (r.1.1.2.1 a)).1 c
    (fun u formed => inheritance x a mode expr c need u (admissible a u formed))

theorem requiredKey (h : Ground f) (d : Concepts f expr C) (pass : Passage d) {x : X} {a : A}
    (mode : ¬ Substance f x) (expr : expr x a) {c} (need : Requires d x c) :
    c = key d a :=
  keyOfNeed h d pass.presentations pass.inherits mode expr need

/-- The argument of II.1 works for any nonempty family with a common
indispensable basic concept, even if some members of C name no attribute. -/
theorem byRecognition (h : Ground f) (art : Articulate f expr)
    (d : Concepts f expr C) (pass : Passage d) {thoughts : X → Prop} {thought : C}
    (instances : Particulars d thoughts thought) :
    ∃ g a, Root f g ∧ AttributeOf d g thoughts thought a := by
  obtain ⟨g,r,always,all⟩ := coverageOnly h expr art
  have identify (x) (hx : thoughts x) :
      ∃ a, d.name a = thought ∧ ModeOf f x g ∧ expr x a := by
    obtain ⟨mode, required⟩ := instances.2 x hx
    obtain ⟨a, _, expr⟩ := all x
    have same := requiredKey h d pass mode expr required
    have ne : x ≠ g := fun eq => mode (eq.symm ▸ r.1.1.1)
    exact ⟨a, (Sum.inl.inj same).symm, ⟨r.1.1.1, ne, (r.2 x).1,
      (r.2 x).2.1.resolve_left ne⟩, expr⟩
  obtain ⟨y, hy⟩ := instances.1
  obtain ⟨a, label, _⟩ := identify y hy
  refine ⟨g, a, r, r.1.1.2.1 a, label,fun w => ⟨always w,r.1.1.2.1 a⟩,r.1.1.2.2.2,?_⟩
  intro x hx
  obtain ⟨b, matchName, rest⟩ := identify x hx
  have equal := pass.recognizes x b (instances.2 x hx).1 rest.2 a (label.trans matchName.symm)
  refine ⟨rest.1,fun c => ⟨?_,fun eq => (eq.trans equal).symm ▸ rest.2⟩⟩
  intro via
  obtain ⟨mode,need⟩ := instances.2 x hx
  have same : thought = d.name c := Sum.inl.inj (requiredKey h d pass mode via need)
  exact (pass.recognizes x c mode via a (label.trans same)).symm

theorem twoByRecognition (h : Ground f) (art : Articulate f expr)
    (d : Concepts f expr C) (pass : Passage d) {thoughts bodies : X → Prop}
    {thought extension : C} (mental : Particulars d thoughts thought)
    (physical : Particulars d bodies extension) (different : thought ≠ extension) :
    ∃ g a b, Root f g ∧ AttributeOf d g thoughts thought a ∧
      AttributeOf d g bodies extension b ∧ a ≠ b := by
  obtain ⟨g, a, r, mind⟩ := byRecognition h art d pass mental
  obtain ⟨s, b, rs, body⟩ := byRecognition h art d pass physical
  rw [r.1.2 s rs.1.1.1] at body
  exact ⟨g, a, b, r, mind, body, fun eq =>
    different (mind.2.1.symm.trans ((congrArg d.name eq).trans body.2.1))⟩

/-- 'As cause' is indexed by explanatory role. The left summand names an
attribute, the right a thing or attribute as the object of representation. -/
def resource (d : Concepts f expr C) : A ⊕ Referent X A → C ⊕ Referent X A := Sum.map d.name id

structure Roles (d : Concepts f expr C) where
  via : A ⊕ Referent X A → X → Prop
  a4 : ∀ role x, via role x → Requires d x (resource d role)

structure ExplanationBy (d : Concepts f expr C) extends Roles d where
  coverage : ∀ s x, Substance f s → f.cause s x → ¬ Substance f x → ∃ role, via role x

/-- If there is at least one explanation satisfying coverage and A4,
the largest such relation makes every required role explanatory. -/
theorem possibleRole (d : Concepts f expr C) (base : ExplanationBy d) (x : X)
    (role : A ⊕ Referent X A) :
    (∃ e : ExplanationBy d, e.via role x) ↔ Requires d x (resource d role) := by
  constructor
  · rintro ⟨e, via⟩
    exact e.a4 role x via
  · intro need
    let maximal : ExplanationBy d := {
      via := fun r y => Requires d y (resource d r)
      coverage := by
        intro s y sub cause mode
        obtain ⟨r, via⟩ := base.coverage s y sub cause mode
        exact ⟨r, base.a4 _ _ via⟩
      a4 := fun _ _ h => h }
    exact ⟨maximal, need⟩

theorem exclusionIff (d : Concepts f expr C) (base : ExplanationBy d) (x : X)
    (role : A ⊕ Referent X A) :
    (∀ e : ExplanationBy d, ¬ e.via role x) ↔
      ∃ available, d.form x available ∧ ¬ available (resource d role) := by
  rw [← not_exists, possibleRole d base]
  simp only [Requires, Classical.not_forall, exists_prop]

/-- Negative clause of II.6. Restrict possible roles without presupposing
that an explanation exists for this or any other mode. -/
theorem roleExclusion (h : Ground f) (d : Concepts f expr C) (pass : Passage d) (e : Roles d)
    {x a} (mode : ¬ Substance f x) (via : expr x a) :
    ∀ role, e.via role x → role = .inl a := by
  intro role used
  have same := requiredKey h d pass mode via (e.a4 role x used)
  cases role with
  | inl b => exact congrArg Sum.inl (pass.recognizes x a mode via b (Sum.inl.inj same))
  | inr y => cases same

theorem fromRoles (h : Ground f) (art : Articulate f expr) (eff : Efficacy f expr)
    (d : Concepts f expr C) (pass : Passage d) (e : ExplanationBy d) :
    ∃ g, Root f g ∧ ∀ x a, ¬ Substance f x → expr x a →
      f.cause g x ∧ ∀ role, e.via role x ↔ role = .inl a := by
  obtain ⟨g, r, caused⟩ := p18 h ⟨expr,art,eff⟩
  refine ⟨g, r, fun x a mode expr => ⟨(caused x).1, ?_⟩⟩
  have only := roleExclusion h d pass e.toRoles mode expr
  obtain ⟨role, via⟩ := e.coverage g x r.1.1.1 (caused x).1 mode
  exact fun b => ⟨only b, fun eq => (eq.trans (only role via).symm).symm ▸ via⟩

/-- A thought can be about either a thing or an attribute. The formal
existence of each such idea is explained through the same attribute. -/
theorem fromRepresentations (h : Ground f) (art : Articulate f expr) (eff : Efficacy f expr)
    (d : Concepts f expr C) (pass : Passage d) (e : ExplanationBy d)
    (represents : X → Referent X A → Prop) (thought : C)
    (total : ∀ obj, ∃ y, represents y obj)
    (mental : ∀ y obj, represents y obj → ¬ Substance f y ∧ Requires d y (.inl thought)) :
    ∃ g a, Root f g ∧ f.has g a ∧ d.name a = thought ∧
      ∀ y obj, represents y obj → f.cause g y ∧
        (∀ role, e.via role y ↔ role = .inl a) ∧ ¬ e.via (.inr obj) y := by
  obtain ⟨s, rs, all⟩ := fromRoles h art eff d pass e
  obtain ⟨y, idea⟩ := total (.inl s)
  have acts : Particulars d (fun z => ∃ obj, represents z obj) thought :=
    ⟨⟨y, _, idea⟩, fun z ⟨obj, about⟩ => mental z obj about⟩
  obtain ⟨g, a, r, has, label, _, _, expressed⟩ := byRecognition h art d pass acts
  rw [r.1.2 _ rs.1.1.1] at all
  refine ⟨g, a, r, has, label, fun z obj about => ?_⟩
  obtain ⟨caused, exactly⟩ := all z a (mental z obj about).1 (((expressed z ⟨obj, about⟩).2 a).mpr rfl)
  exact ⟨caused, exactly, fun via => by cases (exactly _).mp via⟩

theorem divineReferent (h : Ground f) (art : Articulate f expr) (eff : Efficacy f expr)
    (d : Concepts f expr C) (pass : Passage d)
    (e : ExplanationBy d) (represents : X → Referent X A → Prop) (thought : C)
    (total : ∀ obj, ∃ y, represents y obj)
    (mental : ∀ y obj, represents y obj → ¬ Substance f y ∧ Requires d y (.inl thought)) :
    ∃ g y, Root f g ∧ represents y (.inl g) ∧ f.cause g y ∧ ¬ e.via (.inr (.inl g)) y := by
  obtain ⟨g, _, r, _, _, explains⟩ := fromRepresentations h art eff d pass e represents thought total mental
  obtain ⟨y, about⟩ := total (.inl g)
  obtain ⟨cause, _, no⟩ := explains y _ about
  exact ⟨g, y, r, about, cause, no⟩

end Ethica.Proofs.II
