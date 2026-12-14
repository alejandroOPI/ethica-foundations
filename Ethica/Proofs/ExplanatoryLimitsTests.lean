import Ethica.Proofs.ModeIdentityTests
import Ethica.Proofs.ExplanatoryLimits
import Ethica.Proofs.RepeatedPerceptionTests

namespace Ethica.Proofs.II.ExplanatoryLimitsTests
open I PartII Form ConstitutiveActs ConstituentBody InTheObject
  PerceptualRange PerceptualRangeTests JointContact AnswerParts BodilyPresenceTests
open AnswerPartsTests (family top children)
open ConstituentBodyTests (partner)

theorem contact (b) : Contact clock (AnswerPartsTests.mech b) place now 3 8 7 := by
  have active : q.present 7 now () := by simp [q,present,now]
  exact ⟨⟨rfl,.inl rfl⟩,rfl,⟨active,(),(),AnswerPartsTests.active (by simp [AnswerPartsTests.link,partner])⟩,
    by decide,rfl,active,(),(),AnswerPartsTests.active (by simp [AnswerPartsTests.link,partner])⟩

theorem atPart (b) : Happens q (AnswerPartsTests.mech b) now () 5 7 :=
  ⟨(contact b).2.2.1.1,(),(),AnswerPartsTests.active (by simp [AnswerPartsTests.link,partner])⟩

/-- Both routes to the physical premise hold for the same contact.
The external object is outside the family of components. -/
theorem missing (b : Bool) :
    (∀ j, family 5 13 j ≠ 8) ∧
    Perceived clock (AnswerPartsTests.mech b) now now 27 ∧
    (∀ j, clock.occurs now (ideas.idea (family 5 13 j)) ∧
      ¬ Relative (AnswerPartsTests.mech b) (ideas.idea (family 5 13 j)) (· = 23)) ∧
    ¬ Relative (AnswerPartsTests.mech b) 27 (· = 23) := by
  have applyAt := II.p28 ground book minimal (AnswerPartsTests.reads b)
    (AnswerPartsTests.exercises b) life typed eligible rfl (AnswerPartsTests.sensation b)
    (AnswerPartsTests.kinds b) free (top b) (children := fun _ => family 15 18)
    (subBg := fun j => (· = partner (family 5 13 j))) (children b) (contact b)
  obtain ⟨seen,_,_,_,each,_⟩ := applyAt (.inl ⟨true,atPart b⟩)
  have other := applyAt (.inr ⟨none,.inr (by decide),by simp [Clock.occurs,q,present]⟩)
  exact ⟨by intro j; cases j <;> decide,seen,fun j => ⟨(each j).1,(each j).2.2⟩,
    other.2.2.2.2.2⟩

/-- Characterize the missing inputs without any reference to knowledge.
There are three. The one for 8 is involved in a feedback loop. -/
theorem immediate (stock : Nat → Prop) :
    Relative full 27 stock ↔ stock 23 ∧ stock 25 ∧ stock 28 := by
  constructor
  · intro ok
    have both := bothNeeded (AnswerPartsTests.reflects false) (contact false) ok
    obtain ⟨_,_,_,input⟩ := atPart false
    exact ⟨both.1,essential (stock := fun z => stock (ideas.idea z)) input
      (down (x := 7) (AnswerPartsTests.reflects false) ok),both.2.1⟩
  rintro ⟨a,b,c⟩ g _ k u w _ same
  apply full.localAnswer
  intro z j use d
  have cases : z = 23 ∨ z = 25 ∨ z = 28 := by
    change AnswerPartsTests.link z 27 ∨ _ at use
    simp [AnswerPartsTests.link,AnswerPartsTests.extra,partner] at use
    omega
  have yes : stock z := by rcases cases with rfl|rfl|rfl <;> assumption
  rw [same _ yes]

/-- Grant every current perception as well as the constitutive act.
The report fixes that 25 and 28 occur, yet still cannot explain 27.
Conversely 27 alone suffices for 28 in this mechanism. -/
theorem feedback :
    Knows known (fun v => clock.occurs v 25 ∧ clock.occurs v 28) now ∧
    ¬ Relative full 27 (fun z => z = 23 ∨ mental now z) ∧
    Relative full 28 (· = 27) := by
  refine ⟨?_,?_,?_⟩
  · intro v same
    have on := RepeatedPerceptionTests.stillOpen.2.1 v same
    simp [Clock.occurs,q,present] at on ⊢
    exact on
  · intro ok
    obtain ⟨_,z,init,_,_,_,use⟩ := ((immediate _).mp ok).2.1.resolve_left (by decide)
    rw [(RepeatedPerceptionTests.first.2 _).mp init] at use
    have edge := III.EssentialInputs.necessary use
    simp [full,AnswerPartsTests.mech,AnswerPartsTests.link,AnswerPartsTests.extra,partner] at edge
  intro g _ k u w _ same
  apply full.localAnswer
  intro z j use d
  have eq : z = 27 := by
    simpa [full,AnswerPartsTests.mech,AnswerPartsTests.link,AnswerPartsTests.extra,partner] using use
  rw [same z eq]

/-- Every order of reflection is exercised. The entire tower of
reflections still fails, even with the extra consultation at 23. -/
theorem higher (b : Bool) (n : Nat) :
    Happens q (AnswerPartsTests.mech b) now () (level ideas 23 n) (level ideas 27 n) ∧
    ¬ Relative (AnswerPartsTests.mech b) (level ideas 23 n) (fun y => ∃ k, y = level ideas 27 k) := by
  obtain ⟨_,_,all⟩ := II.p29 ground book minimal (AnswerPartsTests.reads b)
    (AnswerPartsTests.exercises b) life typed eligible rfl (AnswerPartsTests.sensation b)
    (AnswerPartsTests.kinds b) free (top b) (contact b)
  exact ⟨(all n).2.2.1,(all n).2.2.2.1⟩

/-- Use the same exercise and input mechanism, with both attributes
predicated of one individual. Source agreement makes the local
comparison automatic even for a source-dependent mechanism. -/
theorem literal :
    let r := ModeIdentityTests.reading false
    r.idea 3 = 3 ∧ r.idea 7 = 7 ∧
    Happens q full now () (r.idea 3) (r.idea 7) ∧
    ¬ Relative full (r.idea (r.idea 3)) (· = r.idea (r.idea 7)) := by
  let r := ModeIdentityTests.reading false
  have test : ExplanatoryLimits.DetectsAt r full (r.idea 3) := by
    intro g root k u w same diff
    have back (a : AnswerOrder.Table Nat Unit Prop) :
        AnswerOrder.push r.idea r.object a = a := by
      funext x
      simp [AnswerOrder.push,r,ModeIdentityTests.reading,ModeIdentityTests.assign]
    refine ⟨u g,?_⟩
    rw [back,back,AnswerOrder.asGiven,same,AnswerOrder.asGiven]
    exact diff
  refine ⟨rfl,rfl,(ModeIdentityTests.exercise false).mpr rfl,
    ExplanatoryLimits.reflection (body := 3) (e := 7) test ?_⟩
  change ¬ Relative full 3 (· = 7)
  intro ok
  obtain ⟨g,root⟩ := I.root ground
  have zero := Witness.only root.1.1.1
  subst g
  have same := ok 0 root () (fun _ _ _ => True) (fun z _ _ => z ≠ 5)
    (by funext j d; exact propext (by simp)) (by rintro z rfl; funext j d; exact propext (by simp))
  exact (same.mp ⟨fun _ _ => trivial,fun _ _ => trivial⟩).1 5
    (by simp [AnswerPartsTests.link]) rfl

end Ethica.Proofs.II.ExplanatoryLimitsTests
