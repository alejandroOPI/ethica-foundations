import Ethica.Proofs.BodilyPresence
import Ethica.Proofs.AnswerPartsTests
import Ethica.Proofs.LastingImageTests

namespace Ethica.Proofs.II.BodilyPresenceTests
open I PartII ConstitutiveActs ConstituentBody PerceptualRange InTheObject
  AnswerParts AnswerOrder III.EssentialInputs PerceptualRangeTests BodilyPresence

/-- The first act occurs at both living states, but the perception
of 29 distinguishes them. Its silence is compatible with absence. -/
theorem silence :
    Knows (fun u v => clock.occurs u 23 ↔ clock.occurs v 23) (fun v => frame.holds v 3) now ∧
    ¬ Knows (same M (· = 29)) (fun v => frame.holds v 3) now ∧
    Knows (same M (· = 29)) (fun v => frame.holds v 3) nextState := by
  obtain ⟨only,first,here,_⟩ := II.p13 ground book minimal reads exercises life typed eligible
    rfl sensation kinds free
  have obj := (only 3).mpr rfl
  refine ⟨(firstOnly life.away obj now).mpr here,?_,?_⟩
  · rw [oneIff exercises life.away obj first]
    rintro ⟨_,rfl,seen⟩
    exact LastingImageTests.replacement.2.2.2.1 seen
  exact (oneIff exercises life.away obj first _ _).mpr ⟨_,rfl,LastingImageTests.replacement.2.2.1⟩

/-- Return to the two levels of physical formation in II.15. -/
abbrev full := AnswerPartsTests.mech false
abbrev mental := Perceived clock full now
abbrev report := fun _ : State => ()
abbrev picked := (· = 27)
abbrev known := accessible clock full now 3 report picked

theorem five : Supplier ideas full 3 5 :=
    ⟨by decide,rfl,fun s => (by decide : (5 : Nat) ≠ 0) (Witness.only s),
      (),(),AnswerPartsTests.active (by simp [AnswerPartsTests.link])⟩

theorem thirteen : Supplier ideas full 3 13 :=
    ⟨by decide,rfl,fun s => (by decide : (13 : Nat) ≠ 0) (Witness.only s),
      (),(),AnswerPartsTests.active (by simp [AnswerPartsTests.link])⟩

theorem renewal : Renewal ideas full 3 := ⟨5,13,by decide,five,thirteen⟩

theorem cut {v} : Interruption clock full 3 report v := by
  refine ⟨none,rfl,fun x y _ _ here other => ?_⟩
  simp [Clock.occurs,q,present] at here other
  exact here.trans other.symm

theorem copyAtSeven (e) (choose : monitor ideas 3 picked (ideas.idea e)) : Copies ideas full e := by
  have eq : e+20 = 27 := choose.1
  exact AnswerPartsTests.copies _ (by omega)

theorem seven {v} (live : v ≠ none) :
    Happens q full v () 3 7 ∧ mental v 27 ∧ IncludesNature frame 7 3 := by
  have first := (II.p13 ground book minimal (AnswerPartsTests.reads false)
    (AnswerPartsTests.exercises false) life typed eligible rfl
    (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false) free).2.1
  have active : sensitive full (3,()) (7,()) :=
    AnswerPartsTests.active ⟨by decide,.inr (.inl ⟨rfl,.inl rfl⟩)⟩
  have hit : Happens q full v () 3 7 := ⟨by simp [q,present,live],(),(),active⟩
  have see : mental v 27 := ⟨rfl,23,(first _).mpr rfl,by simp [q,present,live],
    (),(),reflection (AnswerPartsTests.exercises false).reflects active⟩
  exact ⟨hit,see,natureOfCause ground.cognition (full.causal _ _ (necessary active))⟩

/-- Both suppliers are exercised. The constituent act and one more
idea never suffice for a full explanation. A single perception
suffices for existence, even though the base report does not. -/
theorem witness :
    clock.occurs now 5 ∧ clock.occurs now 13 ∧ clock.occurs now 25 ∧ clock.occurs now 33 ∧
    (∀ y, ¬ Relative full 23 (fun z => z = 23 ∨ z = y)) ∧
    ¬ Knows (fun _ _ => True) (fun v => frame.holds v 3) now ∧
    Knows known (fun v => frame.holds v 3) now ∧
    Happens q full now () 3 7 ∧ mental now 27 ∧ IncludesNature frame 7 3 := by
  obtain ⟨_,each,missing,no,via,_⟩ :=
    II.p19 ground book minimal (AnswerPartsTests.reads false) (AnswerPartsTests.exercises false)
      life typed eligible rfl (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false)
      free renewal report now cut picked copyAtSeven
  have a := (each 5 five).2 now (.inl (by decide))
  have b := (each 13 thirteen).2 now (.inl (by decide))
  have actual := seven (v := now) (by decide)
  exact ⟨a.1,b.1,a.2.1,b.2.1,missing,fun yes => no (fun v _ => yes v trivial),
    via.mpr ⟨7,rfl,by decide,rfl,actual⟩,actual⟩

/-- With the very same supplies, reading occurrence of the first
idea as background information bypasses every selected perception. -/
theorem direct :
    (∀ y, ¬ Relative full 23 (fun z => z = 23 ∨ z = y)) ∧
    Knows (accessible clock full now 3 (fun v => clock.occurs v 23) (fun _ => False))
      (fun v => frame.holds v 3) now ∧
    ¬ Interruption clock full 3 (fun v => clock.occurs v 23) now := by
  have only := (II.p13 ground book minimal (AnswerPartsTests.reads false)
    (AnswerPartsTests.exercises false) life typed eligible rfl
    (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false) free).1
  have knows (v) (eq : clock.occurs now 23 = clock.occurs v 23) := silence.1 v eq.to_iff
  exact ⟨witness.2.2.2.2.1,fun v rel => knows v rel.1,fun gap =>
    unaided (AnswerPartsTests.exercises false) ((only 3).mpr rfl) renewal gap knows⟩

/-- The body is present while 9 is inactive on the clock. Both living
states register 7. Only one satisfies the more specific claim. -/
def quiet (v : State) := frame.holds v 3 ∧ ¬ clock.occurs v 9

theorem undecided :
    quiet now ∧ Knows known (fun v => frame.holds v 3) now ∧
    AffectionEvidence clock full now 3 picked now ∧
    ¬ Separates clock full 3 report picked now quiet ∧ ¬ Knows known quiet now := by
  obtain ⟨_,_,_,_,via,traits⟩ :=
    II.p19 ground book minimal (AnswerPartsTests.reads false) (AnswerPartsTests.exercises false)
      life typed eligible rfl (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false)
      free renewal report now cut picked copyAtSeven
  have separated : ¬ Separates clock full 3 report picked now quiet := by
    intro separates
    have bad : ¬ quiet nextState :=
      fun qn => qn.2 (by simp [Clock.occurs,q,present,nextState])
    obtain ⟨e,take,no⟩ := separates nextState rfl bad
    have eq : e+20 = 27 := take.1
    have sevenOnly : e = 7 := by omega
    subst e
    exact no (iff_of_true (seven (v := now) (by decide)).1 (seven (v := nextState) (by decide)).1)
  have settled := witness.2.2.2.2.2.2.1
  exact ⟨⟨.inl (by decide),by simp [Clock.occurs,q,present,now]⟩,settled,via.mp settled,
    separated,fun yes => separated ((traits quiet (fun _ h => h.1)).mp yes).2⟩

/-- Knowing whether 9 is active leaves now indistinguishable from
the state without the body. The two sources of evidence together
settle a claim that neither settles alone. -/
theorem combined :
    ¬ Knows (fun u v => clock.occurs u 9 = clock.occurs v 9) quiet now ∧
    ¬ Knows known quiet now ∧
    Knows (accessible clock full now 3 (fun v => clock.occurs v 9) picked) quiet now := by
  have loss : Interruption clock full 3 (fun v => clock.occurs v 9) now := by
    refine ⟨none,by simp [Clock.occurs,q,present,now],fun x y _ _ here other => ?_⟩
    simp [Clock.occurs,q,present] at here other
    exact here.trans other.symm
  obtain ⟨_,_,_,no,_,traits⟩ :=
    II.p19 ground book minimal (AnswerPartsTests.reads false) (AnswerPartsTests.exercises false)
      life typed eligible rfl (AnswerPartsTests.sensation false) (AnswerPartsTests.kinds false)
      free renewal _ now loss picked copyAtSeven
  refine ⟨fun knows => no (fun v rel => (knows v rel).1),undecided.2.2.2.2,
    (traits quiet (fun _ h => h.1)).mpr ⟨undecided.2.2.1,?_⟩⟩
  intro v eq bad
  refine ⟨7,⟨rfl,by decide,rfl⟩,fun sameHit => ?_⟩
  have hit := sameHit.mp (seven (v := now) (by decide)).1
  have alive : v ≠ none := by
    rintro rfl
    have absent : ¬ q.present 7 none () := by simp [q,present]
    exact absent hit.1
  exact bad ⟨.inl alive,fun active => undecided.1.2 (eq.mpr active)⟩

end Ethica.Proofs.II.BodilyPresenceTests
