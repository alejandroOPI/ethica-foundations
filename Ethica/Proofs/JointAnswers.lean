import Ethica.Proofs.FiniteAnswers
import Ethica.Proofs.PowerTests

namespace Ethica.Proofs.I
namespace PowerTests

/-- A finite list records the switches that are on. -/
def lit (xs : List Nat) (k : Nat) := k ∈ xs

theorem switchable : Recombine lit := by
  intro a b k
  by_cases yes : k ∈ b
  · refine ⟨k :: a,by simp [lit,yes],fun j diff => by simp [lit,diff]⟩
  · refine ⟨a.filter (· != k),by simp [lit,yes],fun j diff => ?_⟩
    simp [lit,diff]

def allOn : Mechanism Witness.frame (List Nat) Nat Prop where
  test := lit
  enabled _ _ := True
  uses _ _ := False
  causal _ _ edge := edge.elim
  answer _ x _ _ := x = 1
  localAnswer _ _ _ _ _ _ := rfl

theorem darkBit (xs : List Nat) : ∃ k, ¬ lit xs k := by
  have high (k) (mem : k ∈ xs) : k ≤ xs.sum := by
    induction xs with
    | nil => cases mem
    | cons a xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with eq | tail
      · omega
      · exact Nat.le_trans (ih tail) (by omega)
  exact ⟨xs.sum+1,fun hit => Nat.not_succ_le_self _ (high _ hit)⟩

def noList : History Witness.frame Bool (List Nat) where
  initial := true
  source _ := 0
  divine _ := Witness.divine
  acts _ x a := x ≠ 1 ∧ ∀ k, ¬ lit a k
  present _ x := x ≠ 1
  event x _ := x
  precedes _ _ _ := False

theorem finiteSwitches :
    Ground Witness.frame ∧ Governed noList allOn ∧ Conceivable allOn 0 1 ∧
    Recombine allOn.test ∧ FiniteFit allOn.test (fun _ => True) ∧
    ¬ ClosedAnswers allOn.test ∧ ¬ ExerciseLaw noList allOn ∧
    (∀ w x, x ≠ 1 → Acting noList w x) ∧ ¬ Acting noList true 1 := by
  have law : Governed noList allOn := by
    intro w x a
    change (x ≠ 1 ∧ ∀ k, ¬ lit a k) ↔ True ∧ ∀ k, lit a k = (x = 1)
    constructor
    · rintro ⟨diff,dark⟩
      exact ⟨trivial,fun k => propext ⟨fun yes => (dark k yes).elim,fun eq => (diff eq).elim⟩⟩
    · rintro ⟨_,fit⟩
      obtain ⟨k,no⟩ := darkBit a
      have diff : x ≠ 1 := fun eq => no (Eq.mpr (fit k) eq)
      exact ⟨diff,fun j hit => diff (Eq.mp (fit j) hit)⟩
  have can : Conceivable allOn 0 1 :=
    ⟨trivial,fun k _ => ⟨[k],by change lit [k] k = ((1 : Nat) = 1); simp [lit]⟩⟩
  have fits : FiniteFit allOn.test (fun _ => True) :=
    fun ks => ⟨ks,fun k mem => propext ⟨fun _ => trivial,fun _ => mem⟩⟩
  refine ⟨Witness.ground,law,can,switchable,fits,?_,?_,?_,fun act => act.1 rfl⟩
  · intro closed
    obtain ⟨xs,eq⟩ := closed _ fits
    obtain ⟨k,no⟩ := darkBit xs
    exact no (Eq.mpr (congrFun eq k) trivial)
  · intro exercise
    obtain ⟨g,r,actual,_⟩ := exerciseInHistories Witness.ground Witness.production exercise
    rw [Witness.only r.1.1.1] at actual
    exact (actual 1 can true).1 rfl
  · exact fun _ _ diff => ⟨diff,[],diff,fun k => by simp [lit]⟩

end PowerTests
end Ethica.Proofs.I
