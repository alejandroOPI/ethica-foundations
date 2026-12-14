import Ethica.Proofs.Knowledge
import Ethica.Proofs.HistoryTests

namespace Ethica.Proofs.II.HistoryExamples

open I I.HistoryTests I.LimitTests

def ideas : Ideas (model false) where
  thought := 0
  extension := 1
  distinct := by decide
  idea x := x+1
  object x := x-1
  faithful x := Nat.add_sub_cancel x 1
  aspect _ := 0
  thinking _ := rfl

/-- A limited observer can answer about the first idea but not
the next. Both ideas are governed by the very same mechanism. -/
theorem unequalAccess :
    ∃ act : Bool → Nat → Report,
      (∀ w x, DeterminesAction (line false) w 0 (ideas.idea x) (act w x)) ∧
      (∀ w v x, SameInputs (line false) (copy false) w v (ideas.idea x) → act w x = act v x) ∧
      PartII.Determines (fun _ => ()) (fun w => act w 0) ∧
      ¬ PartII.Determines (fun _ => ()) (fun w => act w 1) ∧
      (∀ x, PartII.Determines id (fun w => act w x)) := by
  obtain ⟨g,r,act,all,transfer,_⟩ :=
    actionReport (O := Unit) (foundation false) product (operation false) ideas
  rw [Witness.only r.1.1.1] at all
  have actual (w x) : act w x = report false w (x+1) := (all w x).1.1
  refine ⟨act,all,transfer,?_,?_,fun x _ _ eq => congrArg (fun w => act w x) eq⟩
  · intro w v _
    change act w 0 = act v 0
    rw [actual,actual]
    funext k
    simp [report]
  · intro fixed
    have eq : act false 1 = act true 1 := fixed false true rfl
    rw [actual,actual] at eq
    have bad := congrFun eq 0
    simp [report] at bad

def exactReport (x : Nat) : Judgment Bool Bool Report :=
  ⟨id,fun w => report false w x,fun w => report false w x,fun w => ⟨w,rfl,rfl⟩⟩

def options (x : Nat) (w : Bool) (a : Report) := a = report false w x

theorem warranted (x : Nat) : Warrant (exactReport x) (options x) :=
  fun w _ eq => ⟨w,rfl,eq.symm⟩

/-- No need to settle what happens at 2 when considering 1. -/
theorem localNecessity :
    ¬ GroundedTests (copy false) ∧ GroundedAt (copy false) 1 ∧
    ∀ w, Accurate (exactReport 1) w ∧ (∀ n, Reflects (exactReport 1) n w) ∧
      ∀ a, options 1 w a ↔ ∀ v, (line false).acts v 1 a := by
  have here : GroundedAt (copy false) 1 := by
    rintro ⟨path,start,steps⟩
    have big : 2 ≤ (path 0).1 := (steps 0).1.1
    omega
  refine ⟨?_,here,groundedReport (foundation false) product (operation false) 1 here
    (exactReport 1) (fun _ => rfl) (options 1) (fun _ => rfl) (warranted 1)⟩
  intro base
  exact functionalGap.2.1 (by
    obtain ⟨_,_,inv⟩ := globalOrder (foundation false) product (operation false) base (fun _ => rfl)
    intro w v x a act
    obtain ⟨b,unique⟩ := inv.1 x
    rw [(unique w).2 a act]
    exact (unique v).1.1)

/-- For the second idea an observer can even see which history is
actual. Complete accuracy still does not give across-history necessity. -/
theorem trueButVariable :
    Adequate (exactReport 2) ∧ Warrant (exactReport 2) (options 2) ∧
    (∀ w, (line false).acts w 2 ((exactReport 2).reality w) ∧
      Accurate (exactReport 2) w ∧ (∀ n, Reflects (exactReport 2) n w)) ∧
    ∃ a, options 2 false a ∧ ¬ (line false).acts true 2 a := by
  have clear : Adequate (exactReport 2) :=
    fun _ _ eq => congrArg (fun w => report false w 2) eq
  refine ⟨clear,warranted 2,fun w =>
    ⟨rfl,rfl,((certaintyReport (exactReport 2) w).mp (clear w)).1⟩,report false false 2,rfl,?_⟩
  intro same
  have bad := congrFun (show report false false 2 = report false true 2 from same) 0
  simp [report] at bad

end Ethica.Proofs.II.HistoryExamples
