import Ethica.Proofs.JointContact
import Ethica.Proofs.PerceptualRangeTests

namespace Ethica.Proofs.II.JointContactTests
open I ConstitutiveActs ConstituentBody InTheObject III.EssentialInputs PerceptualRange
  PerceptualRangeTests JointContact AnswerParts

theorem ten : Contact clock mech place nextState 3 10 9 := by
  have hit := (incoming nextState 9).mpr ⟨.inr rfl,by simp [present,nextState]⟩
  exact ⟨hit.1,hit.2.1,hit.2.2.1,by decide,rfl,hit.2.2.1.1,(),(),active ⟨by decide,.inl rfl⟩⟩

theorem distinct :
    IncludesNature frame 9 10 ∧ M nextState 29 ∧ clock.occurs nextState 10 ∧
    ¬ clock.occurs now 10 ∧ ¬ M now 29 ∧ M now 27 ∧
    frame.holds now 10 := by
  obtain ⟨_,yes,_,right,_,_,_,current,_⟩ :=
    encounter ground book minimal reads exercises life typed eligible rfl sensation kinds free ten
  have away : ¬ clock.occurs now 10 := by simp [Clock.occurs,q,present,now]
  exact ⟨right,yes,current,away,(cannotReplay exercises ten away).2.2 now,
    (visible now 27).mpr (by simp [present,now]),.inl (by decide)⟩

theorem nine (stock : Nat → Prop) :
    Relative mech 29 stock ↔ stock 23 ∧ stock 25 ∧ stock 30 := by
  have five : Contact clock mech place nextState 3 5 9 :=
    ⟨ten.1,ten.2.1,ten.2.2.1,by decide,rfl,ten.2.2.1.1,(),(),
      active ⟨by decide,.inr ⟨.inr (.inl rfl),.inr rfl⟩⟩⟩
  constructor
  · intro ok
    have h := bothNeeded exercises.reflects five ok
    exact ⟨h.1,h.2.1,(bothNeeded exercises.reflects ten ok).2.1⟩
  rintro ⟨body,other,partner⟩ g r k u w _ agree
  apply mech.localAnswer
  intro z j used d
  have edge : link z 29 := used
  have eq : z = 23 ∨ z = 25 ∨ z = 30 := by
    simp [link,ConstituentBodyTests.partner] at edge
    omega
  have yes : stock z := by rcases eq with rfl|rfl|rfl <;> assumption
  rw [agree z yes]

end Ethica.Proofs.II.JointContactTests
