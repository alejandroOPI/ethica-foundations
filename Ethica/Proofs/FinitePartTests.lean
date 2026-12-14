import Ethica.Proofs.FiniteParts
import Ethica.Proofs.Independence

namespace Ethica.Proofs.I.FinitePartTests

open FiniteParts PartI.Reality

/-- None is the whole. The two pieces divide either by attribute
or by location within every attribute. Both partitions are exact. -/
abbrev Thing := Option Bool

def owns (split : Bool) (x : Thing) (a : Nat) (k : Bool) :=
  x = none ∨ x = some (if split then k else a == 0)

def profile (split : Bool) (x : Thing) (a : Nat) := ∃ k, owns split x a k

def world (split compare : Bool) : Frame Thing Nat Bool :=
  { Models.bare (profile split) (fun _ _ => True) with
    limitedBy := fun x y => compare = true ∧
      ∃ a, profile split x a ∧ Enriches (owns split x a) (owns split y a) }

def regions (split compare : Bool) : Regions (world split compare) Bool :=
  ⟨owns split,fun _ _ => Iff.rfl⟩

def pieces (x : Thing) := x ≠ none

variable (split compare : Bool)

theorem sub (x : Thing) : Substance (world split compare) x :=
  ⟨rfl,fun _ eq => Eq.symm eq⟩

theorem division : Partition (regions split compare) none pieces := by
  refine ⟨⟨some true,some false,by simp [pieces],by simp [pieces],by decide⟩,?_,?_,?_⟩
  · rintro (_|b) h
    · exact (h rfl).elim
    · refine ⟨if b then 0 else 1,b,Or.inr ?_⟩
      cases b <;> cases split <;> rfl
  · intro a k
    exact ⟨fun _ => ⟨some (if split then k else a == 0),by simp [pieces],Or.inr rfl⟩,
      fun _ => Or.inl rfl⟩
  · intro x y hx hy a k ux uy
    exact (ux.resolve_left hx).trans (uy.resolve_left hy).symm

theorem whole : Divine (world split compare) none := by
  have all (a) : (world split compare).has none a := ⟨true,Or.inl rfl⟩
  refine ⟨sub _ _ _,all,⟨id,fun _ _ eq => eq,all⟩,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,absent⟩
  exact absent (Or.inl rfl)

theorem bounds : largerLimits (regions split true) :=
  fun _ _ _ _ less => ⟨rfl,less⟩

theorem retained (b : Bool) (a : Nat) : (world true compare).has (some b) a :=
  ⟨b,Or.inr rfl⟩

theorem shared : AttributeUnity (world true compare) := by
  have has (x : Thing) (a : Nat) : (world true compare).has x a := by
    cases x with
    | none => exact (whole _ _).2.1 a
    | some b => exact retained _ b a
  exact fun x y _ _ _ a => ⟨fun _ => has y a,fun _ => has x a⟩

/-- The same absolutely infinite whole is compatible with two
finite substantial pieces if I.8 is known only for the whole. -/
theorem splitRegion :
    Divine (world true true) none ∧ Partition (regions true true) none pieces ∧
    ∀ x, pieces x → Substance (world true true) x ∧
      Necessary (world true true) x ∧ ¬ InfiniteInKind (world true true) x :=
  ⟨whole _ _,division _ _,fun x hx => ⟨sub _ _ _,fun _ => trivial,
    (division _ _).eachFinite (sub _ _ _) (bounds _) (shared _) hx (sub _ _ x)⟩⟩

/-- Both pieces are proper and have some attribute in common
with the whole, yet neither loses anything in a retained aspect.
All substances satisfy the conclusion of I.8 in this example. -/
theorem splitAttributes :
    Divine (world false true) none ∧ Partition (regions false true) none pieces ∧
    largerLimits (regions false true) ∧ ¬ AttributeUnity (world false true) ∧
    (∀ x, Necessary (world false true) x ∧ InfiniteInKind (world false true) x ∧
      NoIndependentLimit (world false true) x) ∧
    ∀ x, pieces x → proper (regions false true) x none ∧
      PartI.Shares (world false true).has x none ∧ ¬ smaller (regions false true) x none := by
  have intact (x : Thing) (a : Nat) (has : profile false x a) (k : Bool) :
      owns false x a k := by
    obtain ⟨i,h⟩ := has
    exact h
  have no (x y : Thing) : ¬ (world false true).limitedBy x y := by
    rintro ⟨_,a,has,_,k,_,absent⟩
    exact absent (intact x a has k)
  have free (x) : NoIndependentLimit (world false true) x :=
    fun ⟨y,_,_,_,_,edge,_⟩ => no x y edge
  have all := (whole false true).2.1
  refine ⟨whole _ _,division _ _,bounds _,?_,
    fun x => ⟨fun _ => trivial,independentSuffices _ (free x),free x⟩,?_⟩
  · intro unity
    have one : (world false true).has (some false) 1 := ⟨false,Or.inr rfl⟩
    have eq := unity _ _ (sub _ _ (some false)) (sub _ _ none) ⟨1,one,all 1⟩
    obtain ⟨k,h⟩ := (eq 0).mpr (all 0)
    simp [owns] at h
  · intro x hx
    obtain ⟨a,has⟩ := (division false true).occupied x hx
    exact ⟨(division _ _).properPart hx,⟨a,has,all a⟩,fun less => no x none ⟨rfl,less⟩⟩

/-- Keep every region of the first example fixed and remove the
D2 comparison rule. Even strict loss in all aspects coexists with
absence of a possible limiter. -/
theorem withoutComparison :
    Partition (regions true false) none pieces ∧ AttributeUnity (world true false) ∧
    ¬ largerLimits (regions true false) ∧
    ∀ b, smaller (regions true false) (some b) none ∧
      InfiniteInKind (world true false) (some b) := by
  have less (b : Bool) : smaller (regions true false) (some b) none :=
    retains _ ((division _ _).properPart (x := some b) (by simp [pieces]))
      (fun a _ => retained _ b a)
  have free (b : Bool) : InfiniteInKind (world true false) (some b) :=
    fun ⟨_,_,_,_,edge⟩ => Bool.false_ne_true edge.1
  exact ⟨division _ _,shared _,fun law =>
    finite _ law (sub _ _ _) (sub _ _ _) (less true) (free true),fun b => ⟨less b,free b⟩⟩

end Ethica.Proofs.I.FinitePartTests
