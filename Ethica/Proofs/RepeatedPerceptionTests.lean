import Ethica.Proofs.RepeatedPerception
import Ethica.Proofs.BodilyPresenceTests

namespace Ethica.Proofs.II.RepeatedPerceptionTests
open I PartII Form ConstitutiveActs ConstituentBody InTheObject
  PerceptualRange BodilyPresence III.EssentialInputs AnswerParts
  PerceptualRangeTests RepeatedPerception BodilyPresenceTests

theorem first :
    (∀ x, Object clock 17 x ↔ x = 3) ∧
    (∀ z, Initial clock.occurs (· = 23) now z ↔ z = 23) := by
  obtain ⟨base,init,_⟩ := II.p13 ground book minimal (AnswerPartsTests.reads false)
    (AnswerPartsTests.exercises false) life typed eligible rfl
    (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false) free
  exact ⟨base,init⟩

theorem together :
    mental now 27 ∧ ¬ mental now 47 ∧
    Happens q full now () 43 47 ∧
    expression ideas 43 = expression ideas 23 ∧
    (∀ n, Knows known (fun v => clock.occurs v (level ideas 27 n)) now) ∧
    (∀ n, ¬ Knows known (fun v => clock.occurs v (level ideas 27 n)) none) := by
  have seen := (seven (v := now) (by decide)).2.1
  have obj := (first.1 _).mpr rfl
  have ex := AnswerPartsTests.exercises false
  have lifted := series ex life.away obj first.2 rfl seen 1
  have use : monitor ideas 3 picked 27 := ⟨rfl,by decide,rfl⟩
  have all := settled ex life.away obj first.2 rfl seen use report
  exact ⟨seen,blocked life.away obj first.2 rfl (AnswerPartsTests.copies 7 (by decide))
    (AnswerPartsTests.copies 27 (by decide)),((lifted.2.2 now).1.mp seen),lifted.1,
    fun n => (all n now).mpr seen,fun n know =>
      (by simp [frame] : ¬ frame.holds none 17) (living ex obj first.2 ((all n none).mp know))⟩

def silent (v : State) := clock.occurs v 23 ∧ ¬ clock.occurs v 29

theorem stillOpen :
    (∀ n, ReflectsAt clock full now 3 report picked now (n+1)) ∧
    Knows known (fun v => clock.occurs v 23) now ∧ silent now ∧
    ¬ Knows known silent now ∧ ¬ ReflectsAt clock full now 3 report picked none 1 := by
  have both (v) := RepeatedPerception.self ground book minimal
    (AnswerPartsTests.reads false) (AnswerPartsTests.exercises false) life typed eligible
    rfl (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false)
    free renewal report v cut picked copyAtSeven
  have equiv (v) : clock.occurs v 23 ↔ frame.holds v 3 :=
    ((first.1 3).mpr rfl).2 v |>.trans
      (((clock.presence life.away ((first.1 3).mpr rfl)).2 v).symm)
  have know : Knows known (fun v => clock.occurs v 23) now :=
    fun v eq => (equiv v).mpr (undecided.2.1 v eq)
  have agree (v) : silent v ↔ quiet v := by
    unfold silent quiet
    exact and_congr (equiv v) (by simp [Clock.occurs,q,present])
  refine ⟨fun n => ((both now).2 n).1.mp know,know,(agree now).mpr undecided.1,
    fun yes => undecided.2.2.2.2 (fun v eq => (agree v).mp (yes v eq)),?_⟩
  intro seen
  have active := ((both none).2 0).1.mpr seen none ⟨rfl,fun _ _ => Iff.rfl⟩
  simp [Clock.occurs,q,present,ideas] at active

end Ethica.Proofs.II.RepeatedPerceptionTests
