import Ethica.Proofs.Nature

namespace Ethica.Proofs.I

variable {X A W Point : Type} {f : Frame X A W}

/-- Data only. A rule is independent of the dates on which the
model reports its conclusion. -/
structure Scope (f : Frame X A W) (Point : Type) where
  present : X → W → Point → Prop
  direct : A → X → Prop
  via : X → X → Prop

def Unbounded (q : Scope f Point) (x : X) := ∀ w t, q.present x w t

/-- These assumptions connect the inference rules to dates.
They are not part of the definition of eternal consequence. -/
structure DatedLaws (q : Scope f Point) : Prop where
  absolute : ∀ g a x, Divine f g → q.direct a x → ∀ w t,
    f.holds w g → f.has g a → q.present x w t
  transmits : ∀ y x, q.via y x → ∀ w t, q.present y w t → q.present x w t

def Link (q : Scope f Point) (y x : X) :=
  y ≠ x ∧ ¬ Substance f y ∧ q.via y x ∧ f.cause y x

def Origin (q : Scope f Point) := ∀ x, ¬ Substance f x →
  (∃ a, q.direct a x) ∨ ∃ y, Link q y x

def RequiresSource (q : Scope f Point) := ∀ x y, q.via y x →
  ∀ w t, q.present x w t → q.present y w t

def ClosedUnder (q : Scope f Point) (available : X → Prop) :=
  ∀ y x, Link q y x → available y → available x

/-- A partial account of the consequences of one attribute.
It can also contain independent information. -/
def AdmissibleUnder (q : Scope f Point) (a : A) (available : X → Prop) :=
  (∀ x, q.direct a x → available x) ∧ ClosedUnder q available

/-- D8 read as consequence from the attribute alone. A date, a
particular history and an independent mode are not supplied. -/
def FromAttribute (q : Scope f Point) (a : A) (x : X) :=
  ∀ available, AdmissibleUnder q a available → available x

/-- Supply the whole nature at once. No particular attribute,
mediating cause or derivation is chosen. -/
def FromNature (q : Scope f Point) (g x : X) :=
  ∀ available, ClosedUnder q available →
    (∀ a y, f.has g a → q.direct a y → available y) → available x

/-- D2. A possible limiter is another thing of the same kind.
The extra interpretive step in I.21 is that it can be conceived
under the attribute with the limited thing left out. -/
def Limited (f : Frame X A W) (kind : X → A → Prop) (a : A) (x : X) :=
  ∃ y, y ≠ x ∧ kind x a ∧ kind y a ∧ f.limitedBy x y

def SeparatesLimits (q : Scope f Point) (kind : X → A → Prop) :=
  ∀ a x y, y ≠ x → kind x a → kind y a → f.limitedBy x y →
    ∃ available, AdmissibleUnder q a available ∧ available y ∧ ¬ available x

def NoLimit (q : Scope f Point) (a : A) (x : X) :=
  ∀ kind, SeparatesLimits q kind → ¬ Limited f kind a x

theorem excludesLimit {q : Scope f Point} {a : A} {x : X} (alone : FromAttribute q a x) :
    NoLimit q a x := by
  rintro kind separate ⟨y,ne,hx,hy,bound⟩
  obtain ⟨set,ok,_,no⟩ := separate a x y ne hx hy bound
  exact no (alone set ok)

def Consequence (q : Scope f Point) (a : A) (x : X) :=
  FromAttribute q a x ∧ NoLimit q a x ∧ (DatedLaws q → Unbounded q x)

theorem p21 (h : Ground f) (q : Scope f Point) {a : A} {x : X}
    (direct : q.direct a x) : Consequence q a x := by
  have alone : FromAttribute q a x := fun _ ok => ok.1 x direct
  refine ⟨alone,excludesLimit alone,?_⟩
  obtain ⟨g,r,_,eternal⟩ := p19 h
  exact fun laws w t => laws.absolute g a x r.1.1 direct w t (eternal a w).1 (eternal a w).2

/-- A finite derivation starts with one attribute and can use
arbitrarily many mediating modes. -/
inductive Derivation (q : Scope f Point) (a : A) : X → Prop
  | first {x} : q.direct a x → Derivation q a x
  | next {y x} : Derivation q a y → Link q y x → Derivation q a x

theorem traceAttribute (q : Scope f Point) (a : A) (x : X) :
    FromAttribute q a x ↔ Derivation q a x := by
  refine ⟨fun alone => alone (Derivation q a)
    ⟨fun _ rule => .first rule,fun _ _ edge prev => .next prev edge⟩,?_⟩
  intro path set ok
  induction path with
  | first rule => exact ok.1 _ rule
  | next _ link ih => exact ok.2 _ _ link ih

/-- Distinguish a dated application of a rule and the D8 claim
about what the same attribute suffices to explain. -/
theorem underStep (q : Scope f Point) {x y : X} (edge : Link q y x) :
    (DatedLaws q → Unbounded q y → Unbounded q x) ∧
    ∀ a, Consequence q a y → Consequence q a x := by
  have timed (laws : DatedLaws q) (all : Unbounded q y) : Unbounded q x :=
    fun w t => laws.transmits y x edge.2.2.1 w t (all w t)
  refine ⟨timed,fun a prior => ?_⟩
  have alone : FromAttribute q a x := fun set ok => ok.2 y x edge (prior.1 set ok)
  exact ⟨alone,excludesLimit alone,fun laws => timed laws (prior.2.2 laws)⟩

/-- A mediating mode need only follow from the same attribute.
The dated claim is derived along its explanation from I.21. -/
theorem p22 (h : Ground f) (q : Scope f Point) {x y : X} (edge : Link q y x) :
    (DatedLaws q → Unbounded q y → Unbounded q x) ∧
    ∀ a, FromAttribute q a y → Consequence q a x := by
  refine ⟨(underStep q edge).1,fun a alone => (underStep q edge).2 a ?_⟩
  have path := (traceAttribute _ _ _).mp alone
  clear edge alone
  induction path with
  | first rule => exact p21 h q rule
  | next _ link ih => exact (underStep q link).2 _ ih

theorem deriveConsequence (h : Ground f) {q : Scope f Point} {a : A} {x : X}
    (path : Derivation q a x) : Consequence q a x := by
  cases path with
  | first rule => exact p21 h q rule
  | next prev link => exact (p22 h q link).2 a ((traceAttribute _ _ _).mpr prev)

/-- A union of paths from individual attributes is closed because
every rule takes only one preceding mode as input. -/
theorem traceNature (q : Scope f Point) (g x : X) :
    FromNature q g x ↔ ∃ a, f.has g a ∧ Derivation q a x := by
  constructor
  · intro forced
    apply forced (fun z => ∃ a, f.has g a ∧ Derivation q a z)
    · exact fun _ _ link ⟨a,has,path⟩ => ⟨a,has,.next path link⟩
    · exact fun a _ has rule => ⟨a,has,.first rule⟩
  · rintro ⟨a,has,path⟩ set closed seed
    exact (traceAttribute q a x).mpr path set ⟨fun y => seed a y has,closed⟩

/-- The stronger D8 reading removes both the exhaustive origin
axiom and the converse of temporal transmission from I.23. -/
theorem p23 (h : Ground f) (q : Scope f Point) {x g : X}
    (mode : ModeOf f x g) (necessary : FromNature q g x) :
    Root f g ∧ ∃ a, EternalAspect f g a ∧ Consequence q a x ∧
      (q.direct a x ∨ ∃ y, ModeOf f y g ∧ Link q y x ∧ Consequence q a y) := by
  obtain ⟨s,r,_,eternal⟩ := p19 h
  have eq := r.1.2 g mode.1
  subst s
  obtain ⟨a,_,path⟩ := (traceNature q g x).mp necessary
  refine ⟨r,a,eternal a,deriveConsequence h path,?_⟩
  cases path with
  | first rule => exact Or.inl rule
  | @next y _ prev link =>
    obtain ⟨b,m⟩ := (h.classification y).resolve_left link.2.1
    exact Or.inr ⟨y,r.1.2 b m.1 ▸ m,link,deriveConsequence h prev⟩

/-- Converse reading of D2. If a same-kind rival can be conceived
under the attribute without the thing, count it as a limiter. -/
def RecordsLimits (q : Scope f Point) (kind : X → A → Prop) :=
  ∀ a x y, y ≠ x → kind x a → kind y a →
    ∀ set, AdmissibleUnder q a set → set y → ¬ set x → f.limitedBy x y

theorem limitIff {q : Scope f Point} {kind : X → A → Prop}
    (separate : SeparatesLimits q kind) (record : RecordsLimits q kind)
    {a : A} {x : X} (own : kind x a) (seed : ∃ y, kind y a ∧ q.direct a y) :
    ¬ Limited f kind a x ↔ FromAttribute q a x := by
  refine ⟨?_,fun alone => excludesLimit alone kind separate⟩
  intro no set ok
  obtain ⟨y,hy,rule⟩ := seed
  have present := ok.1 y rule
  apply Classical.byContradiction
  intro absent
  have ne : y ≠ x := fun eq => absent (eq ▸ present)
  exact no ⟨y,ne,own,hy,record a x y ne own hy set ok present absent⟩

/-- Consequence and absence of a limiter can be tested separately.
The reverse implication uses an inhabited kind and RecordsLimits. -/
theorem viaLimit (h : Ground f) {q : Scope f Point} {kind : X → A → Prop}
    (separate : SeparatesLimits q kind) (record : RecordsLimits q kind)
    {a : A} {x g : X} (mode : ModeOf f x g) (own : kind x a)
    (seed : ∃ y, kind y a ∧ q.direct a y) (unlimited : ¬ Limited f kind a x) :
    Root f g ∧ FromNature q g x ∧
      (q.direct a x ∨ ∃ y, Link q y x ∧ Consequence q a y) := by
  obtain ⟨s,r⟩ := root h
  have eq := r.1.2 _ mode.1
  subst s
  have path := (traceAttribute _ _ _).mp ((limitIff separate record own seed).mp unlimited)
  refine ⟨r,(traceNature q _ _).mpr ⟨a,r.1.1.2.1 _,path⟩,?_⟩
  cases path with
  | first raw => exact Or.inl raw
  | next prev edge => exact Or.inr ⟨_,edge,deriveConsequence h prev⟩

end Ethica.Proofs.I
