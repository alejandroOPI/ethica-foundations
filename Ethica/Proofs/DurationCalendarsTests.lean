import Ethica.Proofs.DurationCalendars
import Ethica.Proofs.CertaintyTests

namespace Ethica.Proofs.II.DurationCalendarsTests

open I DurationKnowledge DurationKnowledgeTests CertaintyTests
open ConstitutiveAnswerTests (observer World)

/-- Extend the live origin check for II.43 to every date at which
any positive mode is still present. -/
theorem liveAll (v : World) (n : Nat) : LiveAt schedule v n := by
  intro x mode here
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  rcases running x mode (Or.inr ⟨rfl,Nat.zero_le _⟩) with direct | ⟨y,link,_⟩
  · exact Or.inl direct
  exact Or.inr ⟨y,link,Or.inr (here.resolve_left ne)⟩

theorem finite (c : Completion dating 0) (x : Nat) (ne : x ≠ 0) :
    ModeWithGap c.scope x :=
  ⟨fun s => ne (Witness.only s),fun all => Bool.false_ne_true
    ((((c.past (false,0) 0 (Nat.le_refl _) x).mp (all _ _)).resolve_left ne).1)⟩

/-- All completions keep the stronger all-sources condition from
II.9. Its immediate thought regress is available in every case. -/
theorem stillThought (c : Completion dating 0) (x : Nat) (ne : x ≠ 0) :
    ThoughtSources ideas c.scope ∧ ∃ g a, Root frame g ∧
      SecondOrder.Chain c.dates explanation g observer.now 0 (ideas.idea x) a := by
  have closed : ThoughtSources ideas c.scope := by
    intro y z gap edge
    rw [c.via] at edge
    have nz : z ≠ 0 := fun eq => gap.1 (eq.symm ▸ Witness.sub)
    obtain ⟨small,canon⟩ := closure y z (limitedMode z nz) edge
    exact ⟨finite c _ (fun eq => small.1 (eq.symm ▸ Witness.sub)),canon⟩
  have mental (z) (_ : ModeWithGap c.scope z) :
      ¬ Substance frame (ideas.idea z) ∧ powers.express (ideas.idea z) ideas.thought :=
    ⟨fun s => by have eq := Witness.only s; change 3*z+3 = 0 at eq; omega,ideas.thinking z⟩
  obtain ⟨g,a,rt,start,steps⟩ := p9OfAll (p := powers) ground _ c.laws ideas c.dates explanation
    passage mental closed (c.live observer.now 0) (finite c x ne)
    ((c.past _ _ (Nat.le_refl _) _).mpr (Or.inr ⟨rfl,Nat.zero_le _⟩))
  exact ⟨closed,g,a,rt,start,steps⟩

/-- One observer, the same proper causes, and the same registered
body. A common deadline can settle all lifetimes at once. Allowing
only the actual world to continue leaves every future date open
for the body and for every other positive mode at once. -/
theorem alternatives (last : Nat) :
    First observer.toActivity 15 ∧ observer.subject = 4 ∧ ¬ observer.object 5 ∧
    ∃ a b : Completion dating 0, ∀ x : Nat, x ≠ 0 →
      (∀ t, a.scope.present x observer.now t ↔ t ≤ last) ∧
      KnowsDuration a.scope (observer.view 15) x observer.now ∧
      ¬ KnowsDuration b.scope (observer.view 15) x observer.now ∧
      ∀ n, 0 < n → diverge b.dates (observer.view 15) x observer.now 0 n := by
  obtain ⟨first,idBody,_⟩ := bodyCalendars observer ground powers (evidence _ _)
    calendar liveAll dating (aligned 4 (by decide))
  let a := untilDate ground calendar liveAll dating 0 last ((false,0),0)
  let b : Completion dating 0 := resample ground calendar liveAll dating
    (fun v t => if t ≤ 0 then (v,t) else if v.2 = 0 then (v,0) else ((false,0),0))
    (fun _ _ le => by simp [le])
  refine ⟨first,idBody,by change ¬ (5 : Nat) = 4; decide,a,b,?_⟩
  intro x ne
  have endAt (v : World) (t : Nat) : a.scope.present x v t ↔ v.1 = true ∧ t ≤ last := by
    by_cases zero : t = 0
    · subst t
      simp [a,untilDate,resample,schedule,clock,ne]
    by_cases late : t ≤ last <;> simp [a,untilDate,resample,schedule,clock,zero,late,ne]
  have diff (n : Nat) (late : 0 < n) : diverge b.dates (observer.view 15) x observer.now 0 n := by
    apply (divergeIff ground b.laws b.live b.dates (finite b x ne)).mpr
    refine ⟨⟨(true,1),rfl,Or.inr ⟨rfl,Nat.zero_le _⟩,?_⟩,
      observer.now,rfl,Or.inr ⟨rfl,Nat.zero_le _⟩,?_⟩
    · simp [b,resample,schedule,clock,Nat.ne_of_gt late,ne]
    · simp [b,resample,schedule,clock,Nat.ne_of_gt late,observer,viewer]
  refine ⟨fun t => (endAt _ t).trans (and_iff_right rfl),?_,?_,diff⟩
  · intro v same t
    have eq := congrArg Prod.fst same
    change observer.now.1 = v.1 at eq
    rw [endAt,endAt,eq]
  · intro knows
    exact ((divergeIff ground b.laws b.live b.dates (finite b x ne)).mp
      (diff 1 (by decide))).unsettled (fun v eq => propext (knows v eq 1))

/-- If the first act already distinguishes every possible lifetime
index, no completion creates a second compatible world. -/
theorem isolated (n : Nat) :
    ¬ ∃ c : Completion dating 0, ∀ t, 0 < t →
      diverge c.dates ((viewer id n).view 15) 4 (true,n) 0 t := by
  obtain ⟨_,_,_,cost⟩ := bodyCalendars (viewer id n) ground powers (evidence _ _)
    calendar liveAll dating (aligned 4 (by decide))
  intro both
  obtain ⟨u,ne,eq⟩ := cost.mp both
  exact ne (Prod.ext (congrArg Prod.fst eq.symm) (congrArg Prod.snd eq.symm))

/-- The report marks precisely lives of length two ticks beyond
the starting instant. It cannot distinguish cutoffs zero and one.
A one-date copy is possible, but no world with the same report can
copy the entire schedule ending at two. The earlier warning that
isolates cutoff zero blocks even the one-date copy. -/
theorem copyLimit :
    let nature := fun (_ : Nat) (_ : World) => ()
    let flag := fun v : World => v.2 = 2
    OpenDuration clock nature 5 0 1 ∧
    Loss clock 5 (true,0) 0 1 ∧
    Reproducible clock nature flag 5 (true,0) 1 ∧
    ¬ IndependentSchedule clock nature flag 5 (true,0) ∧
    ¬ Reproducible clock nature (fun v => warning v.2) 5 (true,0) 1 := by
  intro nature flag
  have step : OpenDuration clock nature 5 0 1 := by
    intro _ _
    exact ⟨(true,1),rfl,by simp [clock],by simp [clock]⟩
  have loss : Loss clock 5 (true,0) 0 1 := by simp [Loss,clock]
  refine ⟨step,loss,(reproducibleIff _ _ _ step loss.1).mpr ?_,?_,?_⟩
  · exact ⟨(true,1),propext (iff_of_false (by decide) (by decide)),by simp [clock]⟩
  · intro copy
    obtain ⟨v,eq,all⟩ := copy (true,2) rfl
    have atTwo := ((all 2).mp (by simp [clock])).resolve_left (by decide)
    have atThree : ¬ 3 ≤ v.2 :=
      fun le => (by simp [clock] : ¬ clock.present 5 (true,2) 3)
        ((all 3).mpr (.inr ⟨atTwo.1,le⟩))
    have cutoff : v.2 = 2 := by omega
    exact (by decide : (0 : Nat) ≠ 2) (Eq.mpr eq cutoff)
  · intro copy
    obtain ⟨v,eq,yes⟩ := (reproducibleIff _ _ _ step loss.1).mp copy
    have pos := (yes.resolve_left (by decide)).2
    simp [warning,show v.2 ≠ 0 by omega] at eq

end Ethica.Proofs.II.DurationCalendarsTests
