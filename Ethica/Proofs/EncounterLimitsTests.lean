import Ethica.Proofs.EncounterLimits
import Ethica.Proofs.JointContactTests

namespace Ethica.Proofs.II.EncounterLimitsTests
open EncounterLimits
open I PartII ConstitutiveActs ConstituentBody InTheObject III.EssentialInputs PerceptualRange
  PerceptualRangeTests JointContact AnswerParts

theorem report : Tracks ideas B M := by
  obtain ⟨only,first,_⟩ := II.p13 ground book minimal reads exercises life typed eligible
    rfl sensation kinds free
  exact tracks ground book exercises life.away ((only _).mpr rfl) first place

/-- A single contact at 9. With the divine source held fixed,
the idea of the event alone explains one external contributor but
neither the other external contributor nor the recipient. -/
theorem splitContact :
    Contact clock mech place nextState 3 10 9 ∧
    Contact clock mech place nextState 3 5 9 ∧
    Perceived clock mech now nextState 29 ∧
    Relative mech 30 (· = 29) ∧
    ¬ Relative mech 25 (· = 29) ∧ ¬ Relative mech 23 (· = 29) := by
  have ten := JointContactTests.ten
  have five : Contact clock mech place nextState 3 5 9 :=
    ⟨ten.1,ten.2.1,ten.2.2.1,by decide,rfl,ten.2.2.1.1,(),(),
      active ⟨by decide,.inr ⟨.inr (.inl rfl),.inr rfl⟩⟩⟩
  obtain ⟨seen,limits⟩ := participants ground.cognition exercises report five
  refine ⟨ten,five,seen,?_,?_,?_⟩
  · intro g r k u v _ agree
    apply mech.localAnswer
    intro y j use d
    have eq : y = 29 := by
      change link y 30 at use
      simpa [link,ConstituentBodyTests.partner] using use
    rw [agree _ eq]
  · apply (limits 5 (.inl rfl)).2.2
    · exact ⟨6,(),(),active ⟨by decide,.inl rfl⟩⟩
    exact ⟨now,by simp [Clock.occurs,q,present,now]⟩
  apply (limits 3 (.inr rfl)).2.2
  · exact ⟨4,(),(),active ⟨by decide,.inl rfl⟩⟩
  exact ⟨now,by simp [Clock.occurs,q,present,now]⟩

theorem removalTen : Removal clock mech B nextState 10 := by
  refine ⟨now,by simp [Clock.occurs,q,present,now],?_,?_⟩
  · intro e hit
    rcases (incoming now e).mp hit with ⟨rfl|rfl,yes⟩
    · exact (incoming _ _).mpr ⟨.inl rfl,by simp [present,nextState]⟩
    simp [present,now] at yes
  intro e hit no
  rcases (incoming nextState e).mp hit with ⟨rfl|rfl,_⟩
  · exact absurd ((incoming now 7).mpr ⟨.inl rfl,by simp [present,now]⟩) no
  exact JointContactTests.ten.2.2.2.2.2.2

/-- The same perceptions also determine that 6 is exercising.
It never contributes to either event. Removing 6 would lose an
independent response, since it accompanies 5 at every date. -/
theorem correlation :
    Knows (sameReport ideas B M) (fun w => clock.occurs w 10) nextState ∧
    Knows (sameReport ideas B M) (fun w => clock.occurs w 6) nextState ∧
    (∀ e, ¬ Contact clock mech place nextState 3 6 e) ∧
    ¬ Removal clock mech B nextState 6 := by
  have ten : Knows (sameReport ideas B M) (fun w => clock.occurs w 10) nextState :=
    (access exercises report (by decide) rfl removalTen).mpr
      ⟨9,JointContactTests.ten,(report 9 ⟨nextState,received.mpr ⟨10,JointContactTests.ten⟩⟩
        nextState).mp (received.mpr ⟨10,JointContactTests.ten⟩)⟩
  have six : Knows (sameReport ideas B M) (fun w => clock.occurs w 6) nextState := by
    intro w same
    have yes := ten w same
    simp [Clock.occurs,q,present] at yes ⊢
    exact yes.1
  have no (e) : ¬ Contact clock mech place nextState 3 6 e := by
    rintro ⟨loc,_,_,_,_,_,j,k,sens⟩
    have edge : link 6 e := necessary sens
    rcases loc.2 with rfl|rfl <;> simp [link,ConstituentBodyTests.partner] at edge
  refine ⟨ten,six,no,fun test => ?_⟩
  obtain ⟨e,hit,_⟩ := (access exercises report (by decide) rfl test).mp six
  exact no e hit

end Ethica.Proofs.II.EncounterLimitsTests
