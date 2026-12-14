import Ethica.Proofs.ReflectedCauses
import Ethica.Proofs.BodilyPresenceTests

namespace Ethica.Proofs.II.ReflectedCausesTests
open I AnswerOrder AnswerParts PerceptualRangeTests AnswerPartsTests ReflectedCauses

/-- Even the variant with a new input at 23 copies all the answers
from 23 to 43 when held at the same source setting. -/
theorem copiesFirst (b) : Copies ideas (mech b) 23 := by
  intro g r k u v same row
  have zero := Witness.only r.1.1.1
  subst g
  have lift (w : Table Nat Unit Prop) :
      (mech b).answer 0 43 () (setSource 0 row w) =
        (mech b).answer 0 23 () (pull ideas.idea w) := by
    apply propext
    apply and_congr
    · constructor
      · intro all z hit
        have h := all (z+20) ((AnswerPartsTests.shift (x := 23) (by decide) _).mpr ⟨_,hit,rfl⟩)
        simpa [pull,ideas,setSource] using h
      intro all z hit
      obtain ⟨y,edge,rfl⟩ := (AnswerPartsTests.shift (x := 23) (by decide) z).mp hit
      simpa [pull,ideas,setSource] using all _ edge
    simp [extra,setSource,pull,ideas]
  exact (lift u).trans (same.trans (lift v).symm)

theorem comparison :
    Correspond ideas (mech false) 23 ∧ ¬ Correspond ideas (mech true) 23 := by
  obtain ⟨g,r⟩ := root ground
  have eq := Witness.only r.1.1.1
  subst g
  refine ⟨(exactIff r (AnswerPartsTests.reflects false) (copiesFirst false)).mpr ?_,
    fun yes => ?_⟩
  · apply fromList
    rintro z j k (hit|⟨bad,_⟩) zero
    · subst z
      simp [AnswerPartsTests.link,ConstituentBodyTests.partner] at hit
    exact Bool.noConfusion bad.1
  have ok := (exactIff r (AnswerPartsTests.reflects true) (copiesFirst true)).mp yes
  have same := ok 0 r () (fun z _ _ => z ≠ 0 ∧ z ≠ 21) (fun z _ _ => z ≠ 21)
    (by intro z ne; simp [ne])
  have yesLeft : (mech true).answer 0 23 () (fun z _ _ => z ≠ 0 ∧ z ≠ 21) := by
    constructor
    · intro z hit
      constructor <;> rintro rfl <;> simp [AnswerPartsTests.link,ConstituentBodyTests.partner] at hit
    exact fun _ h => (h.1 rfl).elim
  exact (same.mp yesLeft).2 ⟨rfl,by decide,rfl⟩ (by decide) rfl

open ConstitutiveActs ConstituentBody BodilyPresence Determination III.EssentialInputs

/-- Use both mechanisms of II.15 with identical dates, body, first
act and suppliers. Both realize the pair of mental contributions
and the comparison with the idea of the source retained. -/
theorem paired (b : Bool) :
    (∀ z, Initial clock.occurs (· = 23) now z ↔ z = 23) ∧
    Included system ideas 0 3 ∧ Included system ideas 0 23 ∧
    clock.occurs now 23 ∧ clock.occurs now 43 ∧
    (∃ x y, x ≠ y ∧ ∀ a, a = x ∨ a = y → a+20 ≠ 23 ∧
      ∃ j k z z', sensitive (mech b) (a+20,j) (23,k) ∧
        sensitive (mech b) (a+40,j) (43,k) ∧
        From history (mech b) book.makes (now,()) 0 (a+20) j z ∧
        From history (mech b) book.makes (now,()) 0 (a+40) j z') ∧
    ∀ stock : Nat → Prop, Relative (mech b) 43 (fun z => z = 20 ∨ stock z) ↔
      Relative (mech b) 23 (fun z => stock (z+20)) := by
  have many : Renewal ideas (mech b) 3 :=
    ⟨5,13,by decide,⟨by decide,rfl,BodilyPresenceTests.five.2.2.1,(),(),
      AnswerPartsTests.active (by simp [AnswerPartsTests.link])⟩,
      ⟨by decide,rfl,BodilyPresenceTests.thirteen.2.2.1,(),(),
      AnswerPartsTests.active (by simp [AnswerPartsTests.link])⟩⟩
  obtain ⟨first,g,r,inc,next,dates,both,fixed,_⟩ :=
    atFirst ground book minimal (AnswerPartsTests.reads b) (AnswerPartsTests.exercises b)
      life typed eligible rfl (AnswerPartsTests.sensation b) (AnswerPartsTests.kinds b)
      free many (copiesFirst b)
  have eq := Witness.only r.1.1.1
  subst g
  exact ⟨first,inc,next,(dates now).1.mpr life.live,(dates now).2.mpr life.live,
    both now life.live,fixed⟩

/-- A specific distinguishing stock. At 23 the source is fixed by
Relative. At 43 the idea of the source is input 20, which may vary. -/
theorem missing :
    Relative (mech true) 23 (· ≠ 0) ∧
    Relative (mech false) 43 (· ≠ 20) ∧ ¬ Relative (mech true) 43 (· ≠ 20) := by
  have low (b) : Relative (mech b) 23 (· ≠ 0) := by
    intro g r k u v fixed agree
    have zero := Witness.only r.1.1.1
    subst g
    have eq : u = v := by
      funext z
      by_cases hz : z = 0
      · exact hz.symm ▸ fixed
      exact agree z hz
    rw [eq]
  refine ⟨low true,(comparison.1 (· ≠ 20)).mpr ?_,fun yes => comparison.2 ?_⟩
  · intro g r k u v fixed agree
    exact low false g r k u v fixed (fun z ne => agree z (by change z+20 ≠ 20; omega))
  obtain ⟨g,r⟩ := root ground
  have zero := Witness.only r.1.1.1
  subst g
  apply (exactIff r (AnswerPartsTests.reflects true) (copiesFirst true)).mpr
  intro a ra k u v agree
  exact down (AnswerPartsTests.reflects true) (x := 23) yes a ra k u v
    (fun z ne => agree z (fun eq => ne (congrArg ideas.idea eq)))

end Ethica.Proofs.II.ReflectedCausesTests
