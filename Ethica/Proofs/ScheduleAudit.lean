import Ethica.Proofs.CommonHistory

namespace Ethica.Proofs.II.ScheduleAudit
open I JointFoundation IdentitySynthesis BodilyJudgment CommonHistory
open PrivationTests (viewer sun)
-- Even taking all dates and all exercises jointly never identifies a trial.
theorem identicalSchedules :
    (∀ w v t, series.acts (w,t) = series.acts (v,t)) ∧
    (∀ w v t, series.present (w,t) = series.present (v,t)) ∧
    ¬ ∃ pred : (Bool → Nat → Act → Prop) → Prop,
      ∀ s, pred (fun t => series.acts (s,t)) ↔ RealizedReason.diagonal s := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  rintro ⟨test,correct⟩
  have yes := (correct true).mpr ((RealizedReason.discriminate true).2.1.mpr rfl)
  exact Bool.false_ne_true ((RealizedReason.discriminate false).2.1.mp ((correct false).mp yes))

-- No direct seed exists for the modal kind, even in the modified frame.
-- In particular actor 1 fails the unrestricted converse to I.21.
theorem offSeed :
    Ground withLimits ∧ DatedLaws CommonHistory.calendar ∧
    SameKind CommonHistory.calendar positiveKind ∧
    ∀ a, ¬ Limited withLimits positiveKind a 1 ∧
      ¬ FromAttribute CommonHistory.calendar a 1 := by
  refine ⟨?_,⟨fun _ _ _ _ bad => bad.elim,laws.transmits⟩,?_,fun a => ⟨?_,?_⟩⟩
  · refine (groundCost _).mpr ⟨⟨true⟩,foundation.classification,foundation.cognition,
      0,⟨⟨rooted.1.1.1,rooted.1.1.2.1,rooted.1.1.2.2.1,?_⟩,rooted.1.2⟩,fun _ => .inl rfl⟩
    rintro ⟨_,other,ne,_⟩
    exact ne (rooted.1.2 _ other)
  · intro y x a edge _
    exact Nat.lt_trans edge.2.2.1.1 edge.2.2.1.2
  · rintro ⟨y,_,_,_,bound⟩
    exact Nat.not_lt_of_ge (show 1 ≤ y from bound.1) bound.2
  intro assumed
  exact assumed (fun _ => False) ⟨fun _ => id,fun _ _ _ => id⟩

-- The kind agrees at the thought attribute. Plenitude does not imply growth.
theorem thoughtKind :
    (∀ x, ConstitutiveActs.Kind shared x literal.thought ↔ 0 < x) ∧
    Plenitude shared.express (F.has 0) ∧ ¬ FiniteGrowth shared.express := by
  refine ⟨fun x => ⟨fun h => Nat.pos_of_ne_zero ?_,fun pos =>
    ⟨fun sx => (Nat.ne_of_gt pos) (Tests.sole _ sx),.inr rfl⟩⟩,abundance⟩
  rintro rfl
  exact h.1 rooted.1.1.1

end Ethica.Proofs.II.ScheduleAudit
