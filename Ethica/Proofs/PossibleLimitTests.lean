import Ethica.Proofs.PossibleLimits
import Ethica.Proofs.Principles

namespace Ethica.Proofs.I.PossibleLimitTests

open PossibleLimits Models

/-- Two distinguishable substances share every positive attribute.
Only the second has attribute zero. The boundary, when enabled, is
directed from the first to the second. -/
def features (x : Bool) (a : Nat) := x = true ∨ a ≠ 0

def border (x y : Bool) := x = false ∧ y = true

def pair (live : Bool → Bool → Prop) : Frame Bool Nat Bool :=
  { bare features live with limitedBy := border }

theorem both (live : Bool → Bool → Prop) (x : Bool) : Substance (pair live) x :=
  sub features live x

theorem shared (live : Bool → Bool → Prop) :
    PartI.Shares (pair live).has true false :=
  ⟨1,Or.inl rfl,Or.inr Nat.one_ne_zero⟩

/-- Keep the causal equation, A1, A4, A5, conceptual common ground,
endowment, discernibility, and fixed modifications. Global I.5 is
deliberately unavailable. Its attribute unity premise fails. -/
theorem background (live : Bool → Bool → Prop) :
    A1 (pair live) ∧ A4 (pair live) ∧ A5 (pair live) ∧ Determined (pair live) ∧
    CommonGround (pair live) ∧ Endowed (pair live) ∧ Pairwise (pair live) ∧
    Discernible (pair live) ∧ FixedModes (pair live) ∧ ¬ AttributeUnity (pair live) := by
  have no : ¬ features false 0 := fun h => (h.resolve_left Bool.false_ne_true) rfl
  refine ⟨fun x => Or.inl (both _ x),fun _ _ eq => Eq.symm eq,
    fun _ _ ne eq => ne (Eq.symm eq),?_,fun _ _ _ _ _ =>
      ⟨1,Or.inr Nat.one_ne_zero,Or.inr Nat.one_ne_zero⟩,
    fun _ _ => ⟨1,Or.inr Nat.one_ne_zero⟩,
    fun _ _ => ⟨true,both _ _,Or.inl rfl,Or.inl rfl⟩,?_,fixed features live,?_⟩
  · intro w x
    refine ⟨fun here => ⟨x,here,rfl⟩,?_⟩
    rintro ⟨y,here,eq⟩
    exact Eq.subst (motive := live w) eq here
  · intro x y ne
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact ⟨.negate (.feature 0),no,fun h => h (Or.inl rfl)⟩
    · exact ⟨.feature 0,Or.inl rfl,no⟩
    · exact (ne rfl).elim
  · intro unity
    exact no ((unity true false (both _ _) (both _ _) (shared live) 0).mp (Or.inl rfl))

def alternating := pair Eq

def stationary (_ : Bool) := border

/-- Only presence changes. Every name is instantiated, local I.5
even holds at every world, and the boundary condition is constant.
The two possible bearers can never meet. -/
theorem apart :
    Possible alternating ∧ (∀ w, uniqueAt alternating w) ∧
    (∀ w, stationary w false true) ∧
    limiter (separately alternating stationary) false true ∧
    ¬ InfiniteInKind alternating false ∧
    InfiniteInKind (somewhere alternating stationary) false ∧
    ¬ (∃ w, alternating.holds w false ∧ alternating.holds w true) := by
  have separate : ∀ w, uniqueAt alternating w :=
    fun _ _ _ _ _ left right _ => (Eq.symm left).trans right
  have disjoint : ¬ ∃ w, alternating.holds w false ∧ alternating.holds w true := by
    rintro ⟨_,left,right⟩
    exact Bool.false_ne_true ((Eq.symm left).trans right)
  refine ⟨fun x => ⟨x,rfl⟩,separate,fun _ => ⟨rfl,rfl⟩,
    ⟨both Eq _,(Ne.symm Bool.false_ne_true),shared Eq,⟨true,rfl⟩,false,rfl,rfl⟩,
    fun inf => inf ⟨true,both Eq _,(Ne.symm Bool.false_ne_true),shared Eq,rfl,rfl⟩,?_,disjoint⟩
  rintro ⟨y,sy,ne,share,w,here,there,_⟩
  exact ne (separate w y false sy (both _ _) there here share)

/-- Isolate the missing step in I.7. Either clause can be retained
individually. No assignment of intrinsic reasons satisfies both. -/
theorem missingReason :
    Laws alternating ∧ Determined alternating ∧
    (A7 alternating (fun _ => False) ∧ ¬ PositiveReason alternating (fun _ => False)) ∧
    (PositiveReason alternating (fun _ => True) ∧ ¬ A7 alternating (fun _ => True)) ∧
    ¬ Nonempty (Reasons alternating) := by
  have law : Laws alternating :=
    laws features Eq apart.1 (fun _ => ⟨1,Or.inr Nat.one_ne_zero⟩)
  refine ⟨law,(background Eq).2.2.2.1,
    ⟨fun _ _ => id,fun h => intrinsicCause alternating law.2.1 h (both _ false) ⟨false,rfl⟩⟩,
    ⟨fun _ _ _ => Or.inl trivial,fun h => h false ⟨true,(Ne.symm Bool.false_ne_true)⟩ trivial⟩,?_⟩
  rintro ⟨r⟩
  exact apart.2.2.2.2.2.2 ⟨true,coPresent alternating law.2.1 r (both _ false)
    ⟨false,rfl⟩ (both _ true) ⟨true,rfl⟩ true⟩

def stable := pair (fun _ _ => True)

def moving (w x y : Bool) := w = true ∧ border x y

def reasons : Reasons stable :=
  ⟨fun _ => True,fun _ _ _ => Or.inl trivial,fun _ ⟨_,no⟩ => (no trivial).elim⟩

/-- Only the boundary changes. Even with both I.7 premises and
necessary co-presence, a possible limit need not be a limit here. -/
theorem movingBoundary :
    Laws stable ∧ Determined stable ∧ Nonempty (Reasons stable) ∧
    (∀ w, stable.holds w false ∧ stable.holds w true) ∧
    limiter (somewhere stable moving) false true ∧
    InfiniteInKind (now stable moving false) false ∧
    ¬ InfiniteInKind (now stable moving true) false ∧
    ¬ InfiniteInKind (somewhere stable moving) false := by
  have law : Laws stable := laws features (fun _ _ => True) (fun _ => ⟨false,trivial⟩)
    (fun _ => ⟨1,Or.inr Nat.one_ne_zero⟩)
  have witness : limiter (somewhere stable moving) false true :=
    (jointIff stable moving law.2.1 reasons (both _ _) ⟨false,trivial⟩ true).mpr
      ⟨both (fun _ _ => True) _,(Ne.symm Bool.false_ne_true),shared (fun _ _ => True),⟨false,trivial⟩,true,rfl,rfl,rfl⟩
  refine ⟨law,(background _).2.2.2.1,⟨reasons⟩,
    coPresent stable law.2.1 reasons (both _ _) ⟨false,trivial⟩ (both _ _) ⟨true,trivial⟩,
    witness,?_,?_,fun inf => inf ⟨true,witness⟩⟩
  · rintro ⟨_,_,_,_,_,_,impossible,_⟩
    exact Bool.false_ne_true impossible
  · exact fun inf => inf ⟨true,both (fun _ _ => True) _,(Ne.symm Bool.false_ne_true),shared (fun _ _ => True),trivial,trivial,rfl,rfl,rfl⟩

def absent := pair (fun _ x => x = false)

/-- Mere mention in the primitive boundary relation does not force
a bearer to exist. I.7 and local uniqueness both hold. A joint
witness removes the spurious limit. -/
theorem emptyName :
    A4 absent ∧ Determined absent ∧ Nonempty (Reasons absent) ∧
    (∀ w, uniqueAt absent w) ∧ Necessary absent false ∧
    limiter absent false true ∧ ¬ (∃ w, absent.holds w true) ∧
    ¬ InfiniteInKind absent false ∧ InfiniteInKind (somewhere absent stationary) false := by
  have a4 : A4 absent := fun _ _ eq => Eq.symm eq
  let r : Reasons absent :=
    ⟨fun x => x = false,fun _ _ here => Or.inl here,fun _ ⟨_,no⟩ => no⟩
  have one : ∀ w, uniqueAt absent w :=
    fun _ _ _ _ _ left right _ => Eq.trans left (Eq.symm right)
  have bound : limiter absent false true :=
    ⟨both _ _,Ne.symm Bool.false_ne_true,shared _,rfl,rfl⟩
  obtain ⟨always,inf⟩ := modalInfinity absent stationary a4 r (one false)
    (both _ false) ⟨false,rfl⟩
  exact ⟨a4,(background _).2.2.2.1,⟨r⟩,one,always,bound,
    fun ⟨_,here⟩ => Bool.false_ne_true (Eq.symm here),fun free => free ⟨true,bound⟩,inf⟩

end Ethica.Proofs.I.PossibleLimitTests
