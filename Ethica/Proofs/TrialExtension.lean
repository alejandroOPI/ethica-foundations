import Ethica.Proofs.RegisteredCounts
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.II

open III I BodilyDispositions

variable {S T X A W V : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body : X}
  (d : Trials o S) (later : Trials o T)

/-- The observer, information and laws are fixed. Retaining each
old occasion preserves all its perceptions, whatever their objects.
A larger list of *bodily* events alone need not preserve them. -/
theorem Trials.retained (kept : ∀ s, ∃ t, d.date s = later.date t) :
    ∀ y, d.able y → later.able y := by
  rintro y ⟨s,seen⟩
  obtain ⟨t,eq⟩ := kept s
  refine ⟨t,?_⟩
  simp only [Observer.sees,Trials.during,First,eq] at seen ⊢
  exact seen

/-- No upper bound is imposed on the later repertoire. At finite
initial capacity, retaining the old occasions and adding one event
absent from all of them guarantees a strict gain in total capacity. -/
theorem Trials.extensionGain (h : Ground f) (reg : later.Registered r body)
    (kept : ∀ s, ∃ t, d.date s = later.date t) {n : Nat} (finite : Capacity d.able n)
    {e : X} (hit : repertoire later.event body e) (fresh : ∀ s, ¬ f.holds (d.date s) e) :
    Fits later.able (n+1) ∧ moreWays d.able later.able := by
  obtain ⟨t,occurs⟩ := hit
  have yes : later.able (i.idea e) := ⟨t,later.represented h reg t e occurs⟩
  have no : ¬ d.able (i.idea e) := by
    rintro ⟨s,⟨_,_,_,here,_⟩,_⟩
    rw [i.faithful] at here
    exact fresh s here
  have more := adjoinMovement finite.1 (d.retained later kept) yes no
  exact ⟨more,n+1,more,fun fit => Nat.not_succ_le_self _ (finite.2 _ fit)⟩

namespace RegisteredCounts

/-- Take the union of the old and new trials in the reversal.
The old external effects now remain possible. Both the replacement
and the union have exactly the same repertoire of bodily events. -/
theorem unionGain :
    let all := series id
    (∀ e, repertoire all.event 1 e ↔ repertoire (series after).event 1 e) ∧
    moreWays (series before).able all.able ∧ Capacity all.able 5 := by
  intro all
  have same (e) : repertoire all.event 1 e ↔ repertoire (series after).event 1 e := by
    rw [show all = series id from rfl,bodily,bodily]
    constructor
    · rintro ⟨_|b,rfl⟩
      · exact ⟨false,rfl⟩
      · exact ⟨b,rfl⟩
    · rintro ⟨b,rfl⟩
      exact ⟨some b,rfl⟩
  have four := PerceptualCounts.splitCount
    (II.byRegisteredTrials _ ground (registered before ()) (receives before countsBefore.1)).2.1
    countsBefore.1 countsBefore.2
  have fresh : ∀ s, ¬ frame.holds ((series before).date s) 5 := by
    intro s
    simp [series,before,frame,live,effect,internal,outside]
  have gain := Trials.extensionGain (series before) all ground (registered id none)
    (fun _ => ⟨none,rfl⟩) four (e := 5) ⟨some true,Or.inl ⟨rfl,rfl⟩⟩ fresh
  refine ⟨same,gain.2,(listCapacity _ _).mp ?_⟩
  refine ⟨fun j => ideas.idea (4+j.val),?_,?_⟩
  · intro j k eq
    have same := congrArg ideas.object eq
    simp only [ideas.faithful] at same
    exact Fin.ext (by omega)
  · intro y
    constructor
    · rintro ⟨s,seen⟩
      obtain ⟨e,possible,rfl⟩ := (seesIff id s y).mp seen
      have bound := bounds s
      simp only [effect,outside,id] at possible
      exact ⟨⟨e-4,by omega⟩,congrArg ideas.idea (by dsimp; omega)⟩
    · rintro ⟨j,rfl⟩
      have witness (e : Nat) (lo : 4 ≤ e) (hi : e ≤ 8) : ∃ s, effect s e := by
        by_cases second : e = 5
        · exact ⟨some true,Or.inl second⟩
        · refine ⟨none,?_⟩
          simp [effect,internal,outside]
          omega
      obtain ⟨s,hit⟩ := witness (4+j.val) (by omega) (by omega)
      exact ⟨s,(seesIff id s _).mpr ⟨_,hit,rfl⟩⟩

end RegisteredCounts
end Ethica.Proofs.II
