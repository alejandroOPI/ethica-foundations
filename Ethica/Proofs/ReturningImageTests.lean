import Ethica.Proofs.ReturningImage
import Ethica.Proofs.ImageTrials

namespace Ethica.Proofs.II.ReturningImageTests

open Impressions ReturningImage Imagery ImageTrials
open DispositionTests (frame ground ideas account)

/-- Two different affections. The first records the driven motion,
the second the result of crossing the impressed facet from the west. -/
def marks (e : Nat) (k : State) :=
  (e = 6 ∧ (drive 2 (Impressions.initial 2)).fluid = k) ∨
  (e = 9 ∧ tick (walls 3 2 .rising) ⟨(-1,0),east⟩ = k)

def read (s : Scene) (k : State) := s.fluid = k

def excludes (e _x : Nat) := e = 8

theorem recontact (x n : Nat) (later : 0 < n) :
    (sample x 2 3 2 n).fluid = tick (walls 3 2 .rising) ⟨(-1,0),east⟩ := by
  have prev := (returns x (threshold := 2) (width := 3) (height := 2)
    (by decide) (by decide) (by decide) n later).2.1
  rw [visit] at prev
  have time : instant 2 3 2 n = 2 + (n*10-1) + 1 := by
    change 2 + n*10 = _
    omega
  rw [time,Nat.add_sub_cancel,freeMotion] at prev
  unfold sample
  rw [visit,time,history,freeMotion]
  simp only [update,show ¬ 2 + (n*10-1) < 2 by omega,ite_false]
  exact congrArg (tick (walls 3 2 .rising)) prev

/-- The clock records the last applied stroke and then each complete
circuit. Either contributor to the original joint event may be
tracked as the departing source. -/
theorem recording (x : Nat) (old : x = 4 ∨ x = 10) :
    Recording d 3 x marks read 2 3 2 where
  source n := by
    by_cases zero : n = 0
    · subst n
      exact iff_of_true (BodilyDispositions.actual d.event account d.date (hit x old)).2.1 rfl
    · have pos := Nat.pos_of_ne_zero zero
      have away := (returns x (threshold := 2) (width := 3) (height := 2)
        (by decide) (by decide) (by decide) n pos).1
      exact iff_of_false (gone n pos x old) (by rw [away]; simp)
  marksAt n k := by
    simp only [carries,eventIff,exists_eq_left,read]
    by_cases zero : n = 0
    · subst n
      have first : sample x 2 3 2 0 = drive 2 (Impressions.initial 2) := by
        unfold sample
        rw [visit]
        exact imprint 2 3 2 2 (Nat.le_refl _)
      simp [first,marks]
    · rw [recontact x n (Nat.pos_of_ne_zero zero)]
      simp [zero,marks]

theorem again (n : Nat) (later : 0 < n) (x : Nat) (old : x = 4 ∨ x = 10) :
    ¬ frame.holds (d.date n) x ∧ presents d 3 marks excludes 0 6 n x := by
  have result := reappear d (excludes := excludes) ground reg (hit x old)
    (show ∃ k, marks 6 k from ⟨launch,.inl ⟨rfl,rfl⟩⟩)
    (recording x old) (by decide) (by decide) (by decide) n later
  refine ⟨result.1,result.2.mpr ?_⟩
  rintro ⟨z,ev,contra⟩
  have nine := (eventIff n z).mp ev
  rw [ite_eq_right (Nat.ne_of_gt later)] at nine
  unfold excludes at contra
  omega

/-- The current idea of 9 can carry both presentations even when
the old idea of 6 no longer exists. -/
theorem together (n : Nat) (later : 0 < n) :
    ¬ frame.holds (d.date n) (ideas.idea 6) ∧ d.event n 3 9 ∧
    (d.during n).sees (ideas.idea 9) ∧
    (¬ frame.holds (d.date n) 4 ∧ presents d 3 marks excludes 0 6 n 4) ∧
    (¬ frame.holds (d.date n) 10 ∧ presents d 3 marks excludes 0 6 n 10) := by
  have ev := (eventIff n 9).mpr (by rw [ite_eq_right (Nat.ne_of_gt later)])
  refine ⟨?_,ev,d.represented ground reg n 9 ev,again n later 4 (.inl rfl),
    again n later 10 (.inr rfl)⟩
  rw [DispositionTests.agrees 6 (by decide) (d.date n)]
  cases n with
  | zero => omega
  | succ n =>
    simp [d,setting,frame,DispositionTests.date,DispositionTests.live,DispositionTests.state,
      DispositionTests.internal,DispositionTests.output]

end Ethica.Proofs.II.ReturningImageTests
