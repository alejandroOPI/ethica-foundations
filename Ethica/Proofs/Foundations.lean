import Ethica.PartI.Monism

namespace Ethica.Proofs.I

structure Frame (X A W : Type) where
  inside : X → X → Prop
  needs : X → X → Prop
  cause : X → X → Prop
  common : X → X → Prop
  holds : W → X → Prop
  has : X → A → Prop
  limitedBy : X → X → Prop

variable {X A W : Type} (f : Frame X A W)

def Substance (x : X) := f.inside x x ∧ ∀ y, f.needs x y → y = x

def ModeOf (x s : X) := Substance f s ∧ x ≠ s ∧ f.inside x s ∧ f.needs x s

def Necessary (x : X) := ∀ w, f.holds w x

def A1 := ∀ x, Substance f x ∨ ∃ s, ModeOf f x s

def A4 := ∀ x y, f.cause x y → f.needs y x

def A5 := ∀ x y, ¬ f.common x y → ¬ f.needs y x

theorem p1 {x s : X} (mode : ModeOf f x s) : PartI.Prior f.needs s x :=
  PartI.e1p1 f.needs s x (Ne.symm mode.2.1)
    (fun y h => (mode.1.2 y h).symm) mode.2.2.2

def CommonGround := ∀ x y, Substance f x → Substance f y →
  f.common x y → PartI.Shares f.has x y

/-- Positive conceptual content follows finite chains of requirements.
An occurrence of a thing and an occurrence of an attribute have different types. -/
inductive Involves : X → X → Prop
  | self (x) : Involves x x
  | via {x y z} : f.needs x y → Involves y z → Involves x z

theorem Involves.trans {f : Frame X A W} {x y z : X} (left : Involves f x y) (right : Involves f y z) :
    Involves f x z := by
  induction left with
  | self => exact right
  | via edge _ rec => exact .via edge (rec right)

def Content (x : X) : X ⊕ A → Prop
  | .inl y => Involves f x y
  | .inr a => ∃ y, Involves f x y ∧ f.has y a

def Overlap := PartI.Shares (Content f)

theorem involvesSelf {x y : X} (sx : Substance f x) (path : Involves f x y) : y = x := by
  induction path with
  | self => rfl
  | via step _ ih =>
    have eq := sx.2 _ step
    subst_vars
    exact ih sx

theorem overlapIff {x y : X} (sx : Substance f x) (sy : Substance f y) :
    Overlap f x y ↔ x = y ∨ PartI.Shares f.has x y := by
  constructor
  · rintro ⟨z, left, right⟩
    cases z with
    | inl z => exact Or.inl ((involvesSelf f sx left).symm.trans (involvesSelf f sy right))
    | inr a =>
      obtain ⟨s,p,h⟩ := left
      obtain ⟨t,q,k⟩ := right
      exact Or.inr ⟨a,involvesSelf f sx p ▸ h,involvesSelf f sy q ▸ k⟩
  · rintro (rfl | ⟨a,h,k⟩)
    · exact ⟨.inl _,Involves.self _,Involves.self _⟩
    · exact ⟨.inr a,⟨x,.self _,h⟩,⟨y,.self _,k⟩⟩

theorem p2 {x y : X} (sx : Substance f x) (sy : Substance f y) (two : x ≠ y)
    (different : ¬ PartI.Shares f.has x y) : ¬ Overlap f x y :=
  fun shared => ((overlapIff f sx sy).mp shared).elim two different

def conceptual := { f with common := Overlap f }

theorem conceptualA5 : A5 (conceptual f) :=
  fun x _ apart step => apart ⟨.inl x, Involves.self x, Involves.via step (.self x)⟩

theorem primitiveCost :
    (∀ x y, Substance f x → Substance f y → ¬ PartI.Shares f.has x y → ¬ f.common x y) ↔
      CommonGround f := by
  constructor
  · exact fun law x y sx sy h => Classical.byContradiction fun no => law x y sx sy no h
  · exact fun ground _ _ sx sy no h => no (ground _ _ sx sy h)

theorem fromCommonGround (ground : CommonGround f) {x y : X} (sx : Substance f x)
    (sy : Substance f y) (different : ¬ PartI.Shares f.has x y) : ¬ f.common x y :=
  fun h => different (ground x y sx sy h)

theorem p3 (a4 : A4 f) (a5 : A5 f) {x y : X} (apart : ¬ f.common x y) :
    ¬ f.cause x y :=
  PartI.e1p3 f.cause f.needs f.common a4 a5 apart

inductive Test (A X : Type) where
  | feature (a : A)
  | affection (x : X)
  | negate (test : Test A X)
  | both (left right : Test A X)

def evaluate (x : X) : Test A X → Prop
  | .feature a => f.has x a
  | .affection m => f.inside m x ∧ m ≠ x
  | .negate t => ¬ evaluate x t
  | .both l r => evaluate x l ∧ evaluate x r

def Modifications (x m : X) := f.inside m x ∧ m ≠ x

def Discernible := ∀ x y, x ≠ y → ∃ t, evaluate f x t ∧ ¬ evaluate f y t

/-- Restrict the things being compared, leaving the language of tests
unchanged. A test of a substance may still mention any of its modes. -/
def DiscernibleOn (P : X → Prop) := ∀ x y, P x → P y → x ≠ y →
  ∃ t, evaluate f x t ∧ ¬ evaluate f y t

theorem Discernible.substances {f : Frame X A W} (d : Discernible f) :
    DiscernibleOn f (Substance f) := fun x y _ _ => d x y

theorem p4 {P : X → Prop} (separate : DiscernibleOn f P) :
    ∀ x y, P x → P y → x ≠ y →
      ¬ (PartI.SameProfile f.has x y ∧ PartI.SameProfile (Modifications f) x y) := by
  rintro x y hx hy different ⟨features, modes⟩
  obtain ⟨t, yes, no⟩ := separate x y hx hy different
  have agree : evaluate f x t ↔ evaluate f y t := by
    clear yes no
    induction t with
    | feature a => exact features a
    | affection m => exact modes m
    | negate t ih => exact not_congr ih
    | both l r ih ik => exact and_congr ih ik
  exact no (agree.mp yes)

theorem allThings (separate : Discernible f) :
    PartI.Distinguishable f.has (Modifications f) :=
  fun x y => p4 f (P := fun _ => True) (fun a b _ _ => separate a b) x y trivial trivial

/-- A primitive difference supplies a separating test, negated when
the witness belongs to the second object. Boolean closure adds no
power to distinguish identical profiles. -/
theorem discernibilityCost :
    Discernible f ↔ PartI.Distinguishable f.has (Modifications f) := by
  refine ⟨allThings f,?_⟩
  intro distinct x y ne
  apply Classical.byContradiction
  intro none
  have agree (t : Test A X) : evaluate f x t ↔ evaluate f y t := by
    constructor
    · exact fun yes => Classical.byContradiction fun no => none ⟨t,yes,no⟩
    · exact fun yes => Classical.byContradiction fun no => none ⟨.negate t,no,fun h => h yes⟩
  exact distinct x y ne ⟨fun a => agree (.feature a),fun m => agree (.affection m)⟩

def AttributeUnity := ∀ x y, Substance f x → Substance f y →
  PartI.Shares f.has x y → PartI.SameProfile f.has x y

def FixedModes := ∀ x y, Substance f x → Substance f y →
  PartI.SameProfile f.has x y → PartI.SameProfile (Modifications f) x y

theorem p5 (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {x y : X} (sx : Substance f x) (sy : Substance f y) (share : PartI.Shares f.has x y) :
    x = y := by
  have same := unity x y sx sy share
  exact Classical.byContradiction fun ne => p4 f separate x y sx sy ne ⟨same, fix x y sx sy same⟩

theorem p6 (a4 : A4 f) {source target : X} (s : Substance f target)
    (distinct : source ≠ target) : ¬ f.cause source target :=
  fun causes => distinct (s.2 source (a4 source target causes))

theorem viaPrimitive (a4 : A4 f) (a5 : A5 f) (ground : CommonGround f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {x y : X} (sx : Substance f x) (sy : Substance f y) (ne : x ≠ y) : ¬ f.cause x y :=
  p3 f a4 a5 (fromCommonGround f ground sx sy (fun share => ne (p5 f separate unity fix sx sy share)))

theorem p6Text (a4 : A4 f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {x y : X} (sx : Substance f x) (sy : Substance f y) (ne : x ≠ y) : ¬ f.cause x y :=
  p3 (conceptual f) a4 (conceptualA5 f)
    (p2 f sx sy ne (fun share => ne (p5 f separate unity fix sx sy share)))

def Possible := ∀ x, ∃ w, f.holds w x

def Explanation := ∀ x w v, f.holds w x → ¬ f.holds v x →
  ∃ y, f.cause y x ∧ y ≠ x

theorem necessaryFromVariation (a4 : A4 f) (possible : Possible f) (explain : Explanation f)
    {s : X} (sub : Substance f s) : Necessary f s := by
  obtain ⟨w, real⟩ := possible s
  intro v
  apply Classical.byContradiction
  intro absent
  obtain ⟨y, cause, ne⟩ := explain s w v real absent
  exact p6 f a4 sub ne cause

/-- I.8 scholium 2, observations III and IV. A sufficient reason
for existence can call for determinate contributions from other
things. An empty set of requirements means the thing's nature
suffices. The rules are fixed across states. A contributor must
exist to exercise its power, but existence alone need not activate it. -/
structure CausalAccount where
  rule : X → (X → Prop) → Prop
  exerts : W → X → X → Prop
  produces : ∀ x req, rule x req → ∀ y, req y → f.cause y x
  external : ∀ x req, rule x req → ∀ y, req y → y ≠ x
  present : ∀ w y x, exerts w y x → f.holds w y
  covers : ∀ w x, f.holds w x → ∃ req, rule x req ∧ ∀ y, req y → exerts w y x
  sufficient : ∀ x req, rule x req → ∀ w, (∀ y, req y → exerts w y x) → f.holds w x

def SelfGrounded (r : CausalAccount f) (x : X) := r.rule x (fun _ => False)

/-- A concrete family of accounts for the models. The source
needs no external input. Its acts toward other things follow
the specified schedule. -/
def sourceAccount (g : X) (on : W → X → Prop) (causes : ∀ x, f.cause g x)
    (law : ∀ w x, f.holds w x ↔ x = g ∨ on w x) : CausalAccount f where
  rule x req := ∀ y, req y ↔ y = g ∧ x ≠ g
  exerts w y x := y = g ∧ on w x
  produces x _ rule y present := ((rule y).mp present).1.symm ▸ causes x
  external _ _ rule y present := by
    obtain ⟨rfl,ne⟩ := (rule y).mp present
    exact Ne.symm ne
  present w _ _ acts := (law w _).mpr (Or.inl acts.1)
  covers w x here := ⟨fun y => y = g ∧ x ≠ g,fun _ => Iff.rfl,
    fun _ h => ⟨h.1,((law w x).mp here).resolve_left h.2⟩⟩
  sufficient x _ rule w active := (law w x).mpr (Classical.or_iff_not_imp_left.mpr
    fun ne => (active g ((rule g).mpr ⟨rfl,ne⟩)).2)

/-- The first clause of D1 is read as derivability without an
external premise. Sufficiency gives the modal implication. -/
theorem fromNature (r : CausalAccount f) {x : X} (own : SelfGrounded f r x) :
    Necessary f x :=
  fun w => r.sufficient x _ own w (fun _ h => False.elim h)

/-- I.A7 with conceivable absence witnessed by an admissible state. -/
theorem a7 (r : CausalAccount f) {s : X} (absence : ∃ w, ¬ f.holds w s) :
    ¬ SelfGrounded f r s := by
  rintro own
  obtain ⟨w,no⟩ := absence
  exact no (fromNature f r own w)

/-- The dilemma of I.8 scholium 2, observations III and IV. The first
alternative means that the essence involves existence (D1). The other
names a distinct cause. Its time of operation is left open. -/
def PositiveReason (inner : X → Prop) :=
  ∀ w x, f.holds w x → inner x ∨ ∃ y, f.cause y x ∧ y ≠ x

def A7 (inner : X → Prop) := ∀ x, (∃ w, ¬ f.holds w x) → ¬ inner x

structure Reasons where
  inner : X → Prop
  explain : PositiveReason f inner
  absence : A7 f inner

theorem intrinsicCause (a4 : A4 f) {inner : X → Prop} (reason : PositiveReason f inner)
    {s : X} (sub : Substance f s) (actual : ∃ w, f.holds w s) : inner s := by
  obtain ⟨w,here⟩ := actual
  rcases reason w s here with own | ⟨_,cause,ne⟩
  · exact own
  · exact (p6 f a4 sub ne cause).elim

/-- I.7 consults the dilemma and A7 only for substances. In particular
it does not need an explanation for the variation of a finite mode. -/
structure SubstanceReasons where
  inner : X → Prop
  explain : ∀ x, Substance f x → ∀ w, f.holds w x → inner x ∨ ∃ y, f.cause y x ∧ y ≠ x
  absence : ∀ x, Substance f x → (∃ w, ¬ f.holds w x) → ¬ inner x

def Reasons.substances {f : Frame X A W} (r : Reasons f) : SubstanceReasons f where
  inner := r.inner
  explain x _ w := r.explain w x
  absence x _ := r.absence x

theorem p7 (a4 : A4 f) (r : SubstanceReasons f) {s : X}
    (sub : Substance f s) (actual : ∃ w, f.holds w s) :
    r.inner s ∧ Necessary f s := by
  obtain ⟨w,here⟩ := actual
  have own := (r.explain s sub w here).resolve_right
    (fun ⟨_,cause,ne⟩ => p6 f a4 sub ne cause)
  exact ⟨own,fun v => Classical.byContradiction fun no => r.absence s sub ⟨v,no⟩ own⟩

/-- This is an existence result for *some* assignment of inner reasons.
It does not identify necessary presence with a particular essence. -/
theorem substanceReasonCost (a4 : A4 f) :
    Nonempty (SubstanceReasons f) ↔
      ∀ s, Substance f s → (∃ w, f.holds w s) → Necessary f s := by
  constructor
  · rintro ⟨r⟩ s sub actual
    exact (p7 f a4 r sub actual).2
  intro stable
  exact ⟨Necessary f,fun s sub w here => .inl (stable s sub ⟨w,here⟩),
    fun _ _ ⟨w,no⟩ all => no (all w)⟩

/-- Rules and schedules give one realization of the dilemma. The
converse requires an additional condition on the presence of causes. -/
def CausalAccount.reasons {f : Frame X A W} (r : CausalAccount f) : Reasons f where
  inner := SelfGrounded f r
  absence _ := a7 f r
  explain w x here := by
    obtain ⟨req,rule,_⟩ := r.covers w x here
    by_cases some : ∃ y, req y
    · obtain ⟨y,hy⟩ := some
      exact Or.inr ⟨y,r.produces x req rule y hy,r.external x req rule y hy⟩
    · have empty : req = (fun _ => False) := funext fun y =>
        propext ⟨fun h => some ⟨y,h⟩,False.elim⟩
      rw [empty] at rule
      exact Or.inl rule

theorem fromAccount (a4 : A4 f) (r : CausalAccount f) {s : X}
    (sub : Substance f s) (actual : ∃ w, f.holds w s) :
    SelfGrounded f r s ∧ Necessary f s :=
  p7 f a4 r.reasons.substances sub actual

def InfiniteInKind (s : X) := ¬ ∃ y, Substance f y ∧ y ≠ s ∧
  PartI.Shares f.has y s ∧ f.limitedBy s y

/-- Read a thing under a constitutive attribute when its conceptual
requirements lead to a substance bearing that attribute (D3–D4).
This also applies to modes. A bare label on a mode is insufficient. -/
def UnderAttribute (x : X) (a : A) :=
  ∃ t, Involves f x t ∧ Substance f t ∧ f.has t a

/-- No limit from a thing conceivable without the subject, even
when the kind includes modes conceived through a bearer. -/
def NoIndependentLimit (s : X) :=
  ¬ ∃ y a, y ≠ s ∧ f.has s a ∧ UnderAttribute f y a ∧
    f.limitedBy s y ∧ ¬ Involves f y s

theorem underIff (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s : X} (sub : Substance f s) {a : A} (has : f.has s a) (y : X) :
    UnderAttribute f y a ↔ Involves f y s := by
  constructor
  · rintro ⟨t,path,st,attr⟩
    exact (p5 f separate unity fix st sub ⟨a,attr,has⟩) ▸ path
  · exact fun path => ⟨s,path,sub,has⟩

/-- A distinct substance can always be conceived without this one.
The restriction to independent limiters therefore loses no
counterexample to the original reading of I.8. -/
theorem independentSuffices {s : X} (free : NoIndependentLimit f s) :
    InfiniteInKind f s := by
  rintro ⟨y,sy,ne,⟨a,hy,hs⟩,edge⟩
  exact free ⟨y,a,ne,hs,⟨y,.self _,sy,hy⟩,edge,
    fun path => ne (involvesSelf f sy path).symm⟩

theorem p8 (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s : X} (sub : Substance f s) (actual : ∃ w, f.holds w s) :
    Necessary f s ∧ InfiniteInKind f s ∧ NoIndependentLimit f s := by
  have free : NoIndependentLimit f s := by
    rintro ⟨y,_,_,has,kind,_,apart⟩
    exact apart ((underIff f separate unity fix sub has y).mp kind)
  exact ⟨(p7 f a4 r sub actual).2,independentSuffices f free,free⟩

/-- D4 can be read through a relation between attributes and
constituents of an essence. The two domains need not coincide. -/
def Appears {K : Type} (see : A → K → Prop) (content : K → Prop) (a : A) :=
  ∃ k, content k ∧ see a k

def Perceives {K : Type} (content : X → K → Prop) (see : A → K → Prop) :=
  ∀ x a, f.has x a ↔ Appears see (content x) a

/-- An attribute specific to a component suffices. The attribute need
not exhaust everything through which that component can be perceived. -/
def Distinctive (express : X → A → Prop) :=
  ∀ a, ∃ x, express x a ∧ ∀ b, express x b → a = b

theorem p9 {K : Type} (content : X → K → Prop) (see : A → K → Prop)
    (d4 : Perceives f content see) (distinguish : Distinctive see)
    {x y : X} (richer : PartI.Reality.Enriches (content x) (content y)) :
    PartI.Reality.Enriches (f.has x) (f.has y) := by
  obtain ⟨all,k,new,old⟩ := richer
  obtain ⟨a,shows,only⟩ := distinguish k
  refine ⟨?_,a,(d4 y a).mpr ⟨k,new,shows⟩,?_⟩
  · intro b h
    obtain ⟨j,present,seen⟩ := (d4 x b).mp h
    exact (d4 y b).mpr ⟨j,all _ present,seen⟩
  · intro h
    obtain ⟨j,present,seen⟩ := (d4 x a).mp h
    exact old ((only j seen).symm ▸ present)

def Expresses (content : X → A → Prop) := ∀ x a, content x a ↔ f.has x a

theorem directComparison (content : X → A → Prop) (d4 : Expresses f content)
    {x y : X} (richer : PartI.Reality.Enriches (content x) (content y)) :
    PartI.Reality.Enriches (f.has x) (f.has y) := by
  refine p9 f content Eq ?_ (fun a => ⟨a,rfl,fun _ h => h⟩) richer
  intro z a
  exact ⟨fun h => ⟨a,(d4 z a).mpr h,rfl⟩,fun ⟨_,h,eq⟩ => (d4 z a).mp (eq.symm ▸ h)⟩

def AttributeNeeds (a : A) (y : X) := ∀ s, Substance f s → f.has s a → f.needs s y

theorem noOtherConcept {s : X} {a : A} (sub : Substance f s) (belongs : f.has s a) :
    ¬ ∃ y, y ≠ s ∧ AttributeNeeds f a y := by
  rintro ⟨y, ne, need⟩
  exact ne (sub.2 y (need s sub belongs))

def AttributeA2 (independent : A → Prop) :=
  ∀ s a, Substance f s → f.has s a →
    (¬ ∃ y, y ≠ s ∧ AttributeNeeds f a y) → independent a

theorem viaAttributeA2 (independent : A → Prop) (a2 : AttributeA2 f independent) :
    ∀ s a, Substance f s → f.has s a → independent a :=
  fun s a sub has => a2 s a sub has (noOtherConcept f sub has)

/-- An aid is indispensable when no successful way of conceiving the
attribute can dispense with it. The inventories need not be unique. -/
def Indispensable {R : Type} (form : (R → Prop) → Prop) (c : R) :=
  ∀ available, form available → available c

/-- In a presentation of the bearer under one attribute, distinguish
its own concept from possible outside aids. If there are no requirements
on another thing, exchanging two outside aids does not affect success.
This is a hypothesis about the presentation, not part of D3. -/
def Exchangeable {R : Type} (key : A → R) (form : A → (R → Prop) → Prop) :=
  ∀ s a, Substance f s → f.has s a → (∀ y, Involves f s y → y = s) →
    ∀ (rename : R → R), (∀ c, rename (rename c) = c) → rename (key a) = key a →
    ∀ u, form a u → form a (fun c => u (rename c))

/-- Some outside aid can be omitted. There is no demand to omit
a specified aid, much less all of them together. -/
def Omission {R : Type} (key : A → R) (form : A → (R → Prop) → Prop) :=
  ∀ s a, Substance f s → f.has s a →
    ∃ u, form a u ∧ ∃ c, c ≠ key a ∧ ¬ u c

theorem swapAids {R : Type} {x y fixed : R} (hx : x ≠ fixed) (hy : y ≠ fixed) :
    ∃ perm : R → R, (∀ c, perm (perm c) = c) ∧ perm fixed = fixed ∧ perm x = y := by
  classical
  let swap (z : R) := if z = x then y else if z = y then x else z
  refine ⟨swap,?_,by simp [swap,Ne.symm hx,Ne.symm hy],by simp [swap]⟩
  intro c
  by_cases eq : x = y
  · subst y
    by_cases same : c = x <;> simp [swap,same]
  by_cases first : c = x
  · subst c
    simp [swap,Ne.symm eq]
  by_cases second : c = y
  · subst c
    simp [swap,first]
  simp [swap,first,second]

/-- Binary intersection suffices to remove any finite list of
dispensable aids. It does not presuppose a least inventory. -/
def Combine (form : (R → Prop) → Prop) :=
  ∀ u v, form u → form v → form (fun c => u c ∧ v c)

theorem removeList (form : (R → Prop) → Prop) (combine : Combine form)
    (u : R → Prop) (ok : form u) (xs : List R) :
    ∃ v, form v ∧ (∀ c, v c → u c) ∧ ∀ c ∈ xs, v c → Indispensable form c := by
  induction xs with
  | nil => exact ⟨u,ok,fun _ => id,by simp⟩
  | cons c xs ih =>
    obtain ⟨v,yes,sub,done⟩ := ih
    by_cases needed : Indispensable form c
    · refine ⟨v,yes,sub,?_⟩
      intro d mem h
      rcases List.mem_cons.mp mem with rfl | old
      · exact needed
      · exact done d old h
    · obtain ⟨w,formed,no⟩ : ∃ w, form w ∧ ¬ w c := by
        simpa only [Indispensable,Classical.not_forall,exists_prop] using needed
      refine ⟨_,combine v w yes formed,fun _ h => sub _ h.1,?_⟩
      intro d mem h
      rcases List.mem_cons.mp mem with rfl | old
      · exact (no h.2).elim
      · exact done d old h.1

/-- The distinction in the scholium to I.10, *unum sine ope alterius*.
Each rival can be dispensed with. The last clause gives a single
conception with the attribute alone given a finite successful inventory,
closure under intersection and permission to add extra aids. -/
theorem p10 {R : Type} (key : A → R) (form : A → (R → Prop) → Prop)
    (exchange : Exchangeable f key form) (omits : Omission f key form)
    {s : X} {a : A} (sub : Substance f s) (has : f.has s a) :
    (∀ c, Indispensable (form a) c → c = key a) ∧
    ((∃ xs : List R, form a (fun c => c ∈ xs)) → Combine (form a) →
      (∀ u v, (∀ c, u c → v c) → form a u → form a v) →
      form a (fun c => c = key a)) := by
  have only (c) (need : Indispensable (form a) c) : c = key a := by
    apply Classical.byContradiction
    intro foreign
    obtain ⟨u,success,d,other,absent⟩ := omits s a sub has
    obtain ⟨swap,inv,fixed,sends⟩ := swapAids foreign other
    have moved := exchange s a sub has (fun _ => involvesSelf f sub) swap inv fixed u success
    exact absent (sends ▸ (show u (swap c) from need _ moved))
  refine ⟨only,?_⟩
  rintro ⟨xs,ok⟩ combine mono
  obtain ⟨v,yes,sublist,needs⟩ := removeList _ combine _ ok xs
  exact mono v _ (fun c h => only c (needs c (sublist c h) h)) yes

theorem a2Cost (independent : A → Prop) :
    AttributeA2 f independent ↔ ∀ s a, Substance f s → f.has s a → independent a :=
  ⟨viaAttributeA2 f independent,fun law s a sub has _ => law s a sub has⟩

end Ethica.Proofs.I
