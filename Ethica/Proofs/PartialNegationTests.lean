import Ethica.Proofs.PartialNegation
import Ethica.Proofs.Principles
import Ethica.Proofs.Independence

namespace Ethica.Proofs.I.PartialNegationTests

open PartialNegation

def degrees : Respects Nat := ⟨(· ≤ ·),Nat.le_refl,Nat.le_trans⟩

/-- Every state sees degree zero. The larger tests see more, and
each degree is visible somewhere. -/
def through (w k : Nat) := k ≤ w

def atLeast (w k : Nat) := w ≤ k

def extent (x k : Nat) := k ≤ x

/-- Each substance bears all attributes but its own index. Every
pair therefore shares one. Interpret a boundary by a strictly
larger extent, using the comparison in the example of I.D2. -/
def initial : Frame Nat Nat Nat where
  inside := Eq
  needs := Eq
  cause := Eq
  common := Eq
  holds w x := meets through (extent x) w
  has x a := x ≠ a
  limitedBy := (· < ·)

theorem recorded (x y) :
    initial.limitedBy x y ↔ ∃ k, extent y k ∧ ¬ extent x k :=
  ⟨fun h => ⟨y,Nat.le_refl _,Nat.not_le_of_gt h⟩,
    fun ⟨_,yes,no⟩ => Nat.lt_of_lt_of_le (Nat.lt_of_not_ge no) yes⟩

theorem stages :
    (∀ k, ∃ w, through w k) ∧ ¬ testsAll degrees through ∧
    testsAll degrees atLeast ∧
    (∀ w, ∃ j k, atLeast w j ∧ atLeast w k ∧ j ≠ k) ∧
    ¬ testsAll (unordered Nat) atLeast := by
  refine ⟨fun k => ⟨k,Nat.le_refl _⟩,?_,fun k => ⟨k,fun _ h => h⟩,
    fun w => ⟨w,w+1,Nat.le_refl _,Nat.le_succ _,Nat.ne_of_lt (Nat.lt_succ_self _)⟩,?_⟩
  · intro tests
    obtain ⟨w,asks⟩ := tests 1
    exact Nat.not_succ_le_zero 0 (asks 0 (Nat.zero_le w))
  · intro tests
    obtain ⟨w,asks⟩ := tests 0
    exact Nat.succ_ne_zero w (asks (w+1) (Nat.le_succ _)).symm

/-- Every member passes every test and has an intrinsic reason.
Each also omits a degree realized by a larger member. This refutes
the short inference if existence can be witnessed anywhere in a
test's range and those ranges do not make sufficient demands. -/
theorem partialYetNecessary :
    A1 initial ∧ Determined initial ∧ A4 initial ∧ A5 initial ∧
    Discernible initial ∧ FixedModes initial ∧ Pairwise initial ∧
    ∃ r : Reasons initial, ∀ x,
      Substance initial x ∧ r.inner x ∧ Necessary initial x ∧
      closed degrees (extent x) ∧ deniesPart initial x (extent x) ∧
      ¬ InfiniteInKind initial x := by
  have sub (x) : Substance initial x := ⟨rfl,fun _ h => Eq.symm h⟩
  have live (x) : Necessary initial x := fun w => ⟨0,Nat.zero_le w,Nat.zero_le x⟩
  let r : Reasons initial :=
    ⟨fun x => initial.cause x x,fun _ _ _ => Or.inl rfl,
      fun x ⟨w,absent⟩ _ => absent (live x w)⟩
  have a4 : A4 initial := fun _ _ h => Eq.symm h
  refine ⟨fun x => Or.inl (sub x),fun w x =>
    ⟨fun here => ⟨x,here,rfl⟩,fun _ => live x w⟩,a4,
    fun _ _ no h => no (Eq.symm h),?_,?_,?_,r,?_⟩
  · exact fun _ y ne => ⟨.feature y,ne,fun h => h rfl⟩
  · exact fun _ _ _ _ _ _ =>
      ⟨fun h => (h.2 h.1).elim,fun h => (h.2 h.1).elim⟩
  · intro a b
    refine ⟨a+b+1,sub _,?_,?_⟩ <;> change _ ≠ _ <;> omega
  · intro x
    obtain ⟨own,necessary⟩ := p7 _ a4 r.substances (sub x) ⟨0,live x 0⟩
    refine ⟨sub x,own,necessary,fun _ _ h e => Nat.le_trans h e,?_,?_⟩
    · intro y _ _ _ bound
      obtain ⟨k,_,no⟩ := (recorded x y).mp bound
      exact ⟨k,no⟩
    · intro inf
      have covers := (coverageIff (s := x) (f := initial) extent
        (fun y _ _ _ => recorded x y)).mp inf
      have share : PartI.Shares initial.has (x+1) x :=
        ⟨x+2,Nat.ne_of_lt (Nat.lt_succ_self _),Nat.ne_of_lt (by omega)⟩
      exact Nat.not_succ_le_self x (covers _ (sub _) share _ (Nat.le_refl _))

/-- Keep the individuals and attributes. Vary their extents.
Now a state asks to reach at least its index. A larger extent
can limit a smaller one by exhibiting a missing degree. -/
def demanding (region : Nat → Nat → Prop) : Frame Nat Nat Nat :=
  { initial with
    holds := fun w x => meets atLeast (region x) w
    limitedBy := fun x y => ∃ k, region y k ∧ ¬ region x k }

theorem withoutUniqueness (region : Nat → Nat → Prop)
    (down : ∀ x, closed degrees (region x)) (start : ∀ x, region x 0) :
    ¬ NoSharing (demanding region) ∧
    (Nonempty (Reasons (demanding region)) ↔ ∀ x k, region x k) ∧
    (Nonempty (Reasons (demanding region)) →
      ∀ x, Necessary (demanding region) x ∧ InfiniteInKind (demanding region) x) := by
  let f := demanding region
  have sub (x) : Substance f x := ⟨rfl,fun _ h => Eq.symm h⟩
  have actual (x) : ∃ w, f.holds w x := ⟨0,0,Nat.le_refl 0,start x⟩
  have a4 : A4 f := fun _ _ h => Eq.symm h
  have result (r : Reasons f) (x) : (∀ k, region x k) ∧ InfiniteInKind f x :=
    viaSeven degrees atLeast _ a4 r (sub x) (actual x)
      (fun _ => Iff.rfl) (down x) stages.2.2.1 (fun _ _ _ _ ⟨k,_,no⟩ => ⟨k,no⟩)
  refine ⟨fun uq => Nat.zero_ne_one (uq 0 1 (sub 0) (sub 1)
      ⟨2,(by decide : 0 ≠ 2),(by decide : 1 ≠ 2)⟩),⟨fun ⟨r⟩ x => (result r x).1,?_⟩,
      fun ⟨r⟩ x => ⟨(p7 f a4 r.substances (sub x) (actual x)).2,(result r x).2⟩⟩
  intro full
  exact ⟨fun x => f.cause x x,fun _ _ _ => Or.inl rfl,
    fun x ⟨w,no⟩ _ => no ⟨w,Nat.le_refl w,full x w⟩⟩

/-- Once the tests are demanding, the original extents cease
to admit I.7's reasons. An unbounded progression does admit them,
even though one shared attribute still fails to identify its bearer. -/
theorem changedTests :
    ¬ Nonempty (Reasons (demanding extent)) ∧
    let reach := fun x k : Nat => ∃ t, k ≤ x + t
    Nonempty (Reasons (demanding reach)) ∧ ¬ NoSharing (demanding reach) ∧
      ∀ x, Necessary (demanding reach) x ∧ InfiniteInKind (demanding reach) x := by
  have short := withoutUniqueness extent (fun _ _ _ h e => Nat.le_trans h e)
    (fun _ => Nat.zero_le _)
  refine ⟨fun r => Nat.not_succ_le_self 0 (short.2.1.mp r 0 1),?_⟩
  intro reach
  have all (x k) : reach x k := ⟨k,by omega⟩
  have long := withoutUniqueness reach (fun x j _ _ _ => all x j) (fun x => all x 0)
  have reasons := long.2.1.mpr all
  exact ⟨reasons,long.1,long.2.2 reasons⟩

/-- D6 distinguishes absolute infinity. On the islands, each
substance lacks infinitely many attributes while satisfying I.8. -/
theorem omitted (x : Nat) :
    Necessary Models.islands x ∧ InfiniteInKind Models.islands x ∧
    NoIndependentLimit Models.islands x ∧ ¬ Divine Models.islands x ∧
    ∃ seq : Nat → Nat, Function.Injective seq ∧ ∀ n, ¬ Models.islands.has x (seq n) := by
  obtain ⟨laws,disc,unity,fixed,_⟩ := Models.withoutPairwise
  let r : Reasons Models.islands :=
    ⟨fun _ => True,fun _ _ _ => Or.inl trivial,fun _ ⟨_,no⟩ _ => no trivial⟩
  obtain ⟨nec,inf,free⟩ := p8 _ laws.2.1 r.substances disc.substances unity fixed (Models.sub _ _ x) ⟨true,trivial⟩
  refine ⟨nec,inf,free,fun god => ?_,fun n => x+n+1,?_,?_⟩
  · exact Nat.ne_of_lt (Nat.lt_succ_self _) (god.2.1 (x+1))
  · intro i j eq
    exact Nat.add_left_cancel (Nat.succ.inj eq)
  · intro n
    change x ≠ x+n+1
    omega

end Ethica.Proofs.I.PartialNegationTests
