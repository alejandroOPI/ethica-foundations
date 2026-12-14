import Ethica.PartI.CausaSui

namespace Ethica.PartI

variable {Thing Feature : Type}

def Prior (depends : Thing → Thing → Prop) (first second : Thing) : Prop :=
  depends second first ∧ ¬ depends first second

theorem e1p1 (depends : Thing → Thing → Prop) (substance mode : Thing)
    (distinct : substance ≠ mode)
    (independent : ∀ other, depends substance other → substance = other)
    (affection : depends mode substance) : Prior depends substance mode :=
  ⟨affection, fun also => distinct (independent mode also)⟩

def Shares (has : Thing → Feature → Prop) (left right : Thing) : Prop :=
  ∃ feature, has left feature ∧ has right feature

def SameProfile (has : Thing → Feature → Prop) (left right : Thing) : Prop :=
  ∀ feature, has left feature ↔ has right feature

theorem e1p2 (has : Thing → Feature → Prop) (common : Thing → Thing → Prop)
    (attributed : ∀ left right, common left right → Shares has left right)
    {left right : Thing} (disjoint : ¬ Shares has left right) : ¬ common left right :=
  fun shared => disjoint (attributed left right shared)

theorem e1p3 (causes understoodThrough common : Thing → Thing → Prop)
    (a4 : ∀ source effect, causes source effect → understoodThrough effect source)
    (a5 : ∀ first second, ¬ common first second → ¬ understoodThrough second first)
    {first second : Thing} (disjoint : ¬ common first second) : ¬ causes first second :=
  fun cause => a5 first second disjoint (a4 first second cause)

section Profiles

variable (has : Thing → Feature → Prop) (modified : Thing → Thing → Prop)

def Distinguishable : Prop :=
  ∀ left right, left ≠ right → ¬ (SameProfile has left right ∧ SameProfile modified left right)

theorem e1p4 (complete : ∀ left right, SameProfile has left right →
    SameProfile modified left right → left = right) : Distinguishable has modified :=
  fun left right distinct both => distinct (complete left right both.1 both.2)

def UniqueProfile : Prop :=
  ∀ left right, SameProfile has left right → left = right

def UniqueAttribute : Prop :=
  ∀ left right, Shares has left right → left = right

theorem e1p5_profile (distinguish : Distinguishable has modified)
    (strip : ∀ left right, SameProfile has left right → SameProfile modified left right)
    [DecidableEq Thing] : UniqueProfile has := by
  intro left right same
  by_cases equal : left = right
  · exact equal
  · exact (distinguish left right equal ⟨same, strip left right same⟩).elim

theorem e1p5 (unique : UniqueProfile has)
    (rigid : ∀ left right, Shares has left right → SameProfile has left right) :
    UniqueAttribute has :=
  fun left right one => unique left right (rigid left right one)

end Profiles

namespace Overlap

def has (subject : Bool) (feature : Option Bool) : Prop :=
  feature = none ∨ feature = some subject

theorem unique : UniqueProfile has := by
  intro left right profile
  have belongs := (profile (some left)).mp (Or.inr rfl)
  cases belongs with
  | inl impossible => cases impossible
  | inr equal => exact Option.some.inj equal

theorem counterexample :
    Distinguishable has (fun _ _ => False) ∧ UniqueProfile has ∧ ¬ UniqueAttribute has := by
  refine ⟨e1p4 _ _ (fun left right same _ => unique left right same), unique, ?_⟩
  intro identity
  have equal := identity false true ⟨none, Or.inl rfl, Or.inl rfl⟩
  cases equal

end Overlap

theorem e1p6 (has : Thing → Feature → Prop) (common causes understoodThrough : Thing → Thing → Prop)
    (unique : UniqueAttribute has)
    (attributed : ∀ left right, common left right → Shares has left right)
    (a4 : ∀ source effect, causes source effect → understoodThrough effect source)
    (a5 : ∀ first second, ¬ common first second → ¬ understoodThrough second first)
    {source effect : Thing} (distinct : source ≠ effect) : ¬ causes source effect := by
  have disjoint : ¬ Shares has source effect := fun shared => distinct (unique _ _ shared)
  exact e1p3 causes understoodThrough common a4 a5 (e1p2 has common attributed disjoint)

open Ethica.Pars1 EthicaWorld

variable [EthicaWorld Thing]

theorem e1p6_cor (causes understoodThrough : Thing → Thing → Prop)
    (a4 : ∀ source effect, causes source effect → understoodThrough effect source)
    (independent : ∀ subject, perSeConceived subject →
      ∀ other, understoodThrough subject other → other = subject)
    (subject : Thing) (substance : Substance subject) : E1P6Cor causes subject :=
  fun source cause => independent subject substance.2 source (a4 source subject cause)

def AttributeIdentity (Thing : Type) [EthicaWorld Thing] : Prop :=
  ∀ left right : Thing, sameNature left right → left = right

theorem attribute_identity
    (unique : UniqueAttribute (fun subject : {x : Thing // Substance x} =>
      fun feature => Attribute feature subject.val)) : AttributeIdentity Thing := by
  rintro left right ⟨feature, first, second⟩
  exact congrArg Subtype.val (unique ⟨left, first.1⟩ ⟨right, second.1⟩ ⟨feature, first, second⟩)

theorem e1p8 (identity : AttributeIdentity Thing) (essential : E1P7 Thing)
    {subject : Thing} (substance : Substance subject) :
    causaSui subject ∧ ¬ finitumInSuoGenere subject := by
  refine ⟨essential subject substance, ?_⟩
  rintro ⟨other, distinct, same, _⟩
  exact distinct (identity subject other same)

end Ethica.PartI
