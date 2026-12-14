import Ethica.Proofs.Concepts
import Ethica.Proofs.Reconsideration
import Ethica.Proofs.AgencyTests

namespace Ethica.Proofs.II.Tests

open I I.Witness V

/-- At the test without contact the body is still present but the
mind is absent. The actual reflected report still follows by the earlier reading of II.22. -/
def unpairedContact : Experience observer Bool := { contact with
  live := fun s x => s = true ∨ x = observer.body
  source := fun _ _ _ event _ => Or.inl event.1 }

theorem reflectionWithoutPresence :
    Represents presentation observer.mind observer.body ∧
    Represents presentation (presentation.idea observer.mind) observer.mind ∧
    ¬ Correspondence unpairedContact ∧
    Reflection unpairedContact true (presentation.idea (presentation.idea 2)) := by
  obtain ⟨body, mind⟩ := unionReport observer ground
  refine ⟨body,mind,?_,(reflectionReport unpairedContact ground (e := 2) rfl).2.2⟩
  intro c
  have present := ((unitedPresence unpairedContact ground c).1.2.2 false).mpr (Or.inr rfl)
  exact (by decide : 6 ≠ 1) (present.resolve_left Bool.false_ne_true)

end Ethica.Proofs.II.Tests

namespace Ethica.Proofs.V.ClarityTests

open III.StrivingTests IV.AgencyTests II.Tests I.Witness PartII

/-- The direction of thought can differ despite agreement on the
affected body and the sign of the change. -/
def episode (s : TestCase) : Affirmation Unit Bool := ⟨none,s.1,s.2⟩

noncomputable def obscure : II.Judgment TestCase (Nat → Prop) (Affirmation Unit Bool) where
  signal := experience.signal
  reality := episode
  interpret r := ⟨none, answer (II.rePresent presentation r), false⟩
  supported s := ⟨(s.1,false),rfl,by
    change Affirmation.mk none (answer (reflected s)) false = _
    rw [correct]; rfl⟩

theorem unresolved : III.Passive obscure :=
  ⟨(true,false),(true,true),rfl,fun eq => Bool.false_ne_true (congrArg Affirmation.toward eq)⟩

theorem signAlone :
    Determines reflected (fun s => (episode s).rise) ∧
    (∀ n, ¬ clearAbout (fun s => II.repeatForm presentation (experience.signal s) n) episode ask) ∧
    III.Passive obscure := by
  refine ⟨fun s t eq => (correct s).symm.trans ((congrArg answer eq).trans (correct t)),
    fun n clear => ?_, unresolved⟩
  have active := (iterationIff experience obscure rfl n ask distinguishes).mp clear
  exact (III.reportIff _).2.mp unresolved ((III.reportIff _).1.mp active)

theorem externalWitness :
    clearAbout (id : TestCase → TestCase) episode ask ∧
    ¬ Determines obscure.signal (id : TestCase → TestCase) ∧ III.Passive obscure := by
  refine ⟨fun k s t eq => congrArg (fun u => ask k (episode u)) eq, ?_, unresolved⟩
  exact fun law => Bool.false_ne_true (congrArg Prod.snd (law (true,false) (true,true) rfl))

/-- A fresh report at a noncanonical name records the direction of
attention. This does not alter any of the event reports. -/
def attentive : II.Experience observer TestCase := { experience with
  signal := fun s y => experience.signal s y ∨ (y = 1 ∧ s.2 = true)
  report := by
    intro s a
    have no : presentation.idea a ≠ 1 := by change 3*a+3 ≠ 1; omega
    rw [or_iff_left (fun h => no h.1), experience.report] }

theorem decodes (s t : TestCase) (same : attentive.signal s = attentive.signal t) : s = t := by
  have event := congrFun same 9
  have turn := congrFun same 1
  change (s.1 = true ∧ 9 = 9 ∨ 9 = 1 ∧ s.2 = true) =
    (t.1 = true ∧ 9 = 9 ∨ 9 = 1 ∧ t.2 = true) at event
  change (s.1 = true ∧ 1 = 9 ∨ 1 = 1 ∧ s.2 = true) =
    (t.1 = true ∧ 1 = 9 ∨ 1 = 1 ∧ t.2 = true) at turn
  simp at event turn
  exact Prod.ext event turn

noncomputable def recovered : II.Judgment TestCase (Nat → Prop) (Affirmation Unit Bool) := by
  classical
  let read := fun r => if h : ∃ t, attentive.signal t = r then episode (Classical.choose h)
    else episode (false,false)
  refine ⟨attentive.signal,episode,read,fun s => ⟨s,rfl,?_⟩⟩
  have h : ∃ t, attentive.signal t = attentive.signal s := ⟨s,rfl⟩
  unfold read
  rw [dite_eq_left h, decodes _ _ (Classical.choose_spec h)]

theorem gained :
    III.Passive obscure ∧ III.Active recovered ∧ ¬ III.Passive recovered ∧
      ¬ Determines obscure.signal recovered.signal := by
  refine ⟨unresolved, clarified obscure recovered unresolved rfl attentive (fun _ _ => id) ?_⟩
  intro k s t same
  rw [decodes s t ((II.reflectionIff attentive _ _).mp same)]

/-- In the IV.64 example, adding the second bit suffices. Recording
the already available first bit again leaves the loss unresolved. -/
def supplemented (read : TestCase → Bool) (use : Bool → Bool)
    (fits : ∀ s, read (s.1,use (read s)) = read s) :
    II.Judgment TestCase ((Nat → Prop) × Bool) ((Nat → Prop) × Bool) where
  signal s := (reflected s,read s)
  reality := decline.prior.reality
  interpret r := (r.1,use r.2)
  supported s := ⟨(s.1,use (read s)),Prod.ext rfl (fits s).symm,rfl⟩

theorem oneDetail :
    let second := supplemented Prod.snd id (fun _ => rfl)
    let first := supplemented Prod.fst (fun _ => false) (fun _ => rfl)
    III.Passive decline.prior ∧ III.Active second ∧ ¬ III.Passive second ∧
      ¬ III.Active first ∧ ¬ Determines decline.prior.signal Prod.snd := by
  let second := supplemented Prod.snd id (fun _ => rfl)
  let first := supplemented Prod.fst (fun _ => false) (fun _ => rfl)
  obtain ⟨passive,iff,endLoss⟩ := afterLoss decline bothDirections.2 drops Prod.snd second rfl rfl
  have active := iff.mpr (fun s t old diff eq => diff (Prod.ext old eq))
  have wrong := (afterLoss decline bothDirections.2 drops Prod.fst first rfl rfl).2.1
  exact ⟨passive,active,(endLoss active).1,fun act =>
    wrong.mp act (true,false) (true,true) rfl
      (fun same => Bool.false_ne_true (congrArg Prod.snd same)) rfl,(endLoss active).2⟩

/-- V.4 supplies a clear concept in the same situation in which
the direction of the affect is still hidden. -/
theorem someConcept :
    III.judged experience.signal experience.here (bodily experience 2) ∧
    III.Passive obscure ∧ ¬ clearAbout reflected episode ask := by
  refine ⟨(p4 experience ground 2 rfl).2.2.1, unresolved, ?_⟩
  exact signAlone.2.1 1

/-- Recognizing the sign settles one new question without
resolving the whole affect. -/
theorem partialGain :
    IV.extendsPower (suffers episode ask reflected) (suffers episode ask III.blank) ∧
    III.Passive obscure := by
  refine ⟨(moreKnown episode ask III.blank reflected).mp ?_,unresolved⟩
  refine ⟨fun _ known s t _ => known s t rfl, Question.increase, ?_, ?_⟩
  · exact fun s t eq => congrArg (fun b => b = true) (signAlone.1 s t eq)
  · exact fun known => Bool.false_ne_true (Eq.mp (known (true,false) (false,false) rfl) rfl)

def parity (s : TestCase) := s.1 ^^ s.2

/-- Learning whether the two bits differ separates cases, while
each bit on its own still takes both values at the same parity. -/
theorem crossed :
    Determines parity (III.blank : TestCase → Unit) ∧
    (∃ s t, III.blank s = III.blank t ∧ episode s ≠ episode t ∧ parity s ≠ parity t) ∧
    ¬ IV.extendsPower (settled episode ask III.blank) (settled episode ask parity) := by
  refine ⟨fun _ _ _ => rfl, ⟨(false,false),(false,true),rfl,
    fun eq => Bool.false_ne_true (congrArg Affirmation.toward eq), Bool.false_ne_true⟩, ?_⟩
  rintro ⟨_,k,known,old⟩
  cases k with
  | concerns p => exact old (fun _ _ _ => rfl)
  | increase =>
    exact Bool.false_ne_true (Eq.mp (known (true,true) (false,false) rfl) rfl)
  | directs t =>
    cases t
    · exact Bool.false_ne_true (Eq.mp (known (false,false) (true,true) rfl) rfl).symm
    · exact Bool.false_ne_true (Eq.mp (known (true,true) (false,false) rfl) rfl)

end Ethica.Proofs.V.ClarityTests
