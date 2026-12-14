import Ethica.Proofs.InTheObject
import Ethica.Proofs.PerceptionGapTests
import Ethica.Proofs.ConstitutiveActsTests

namespace Ethica.Proofs.II.InTheObjectTests
open I AnswerOrderTests IdeaInputsTests InTheObject ConstitutiveActs III.EssentialInputs

open ConstitutivePermanence
abbrev current := register (n := 3) rfl

theorem pulse : Happens q rule true () 3 1 := by
  obtain ⟨g,r⟩ := root ground
  refine ⟨fun _ => rfl,false,false,g,r,fun y j _ => y = 3 ∧ j = false,
    fun _ _ _ => False,?_,?_⟩
  · intro y j diff
    funext d
    exact propext ⟨fun h => diff (Prod.ext h.1 h.2),False.elim⟩
  intro eq
  have yes : rule.answer g 1 false (fun y j _ => y = 3 ∧ j = false) :=
    .inr (.inr ⟨3,.original 1 rfl,rfl,rfl⟩)
  rcases eq.mp yes with bad|no|⟨_,_,bad⟩
  · contradiction
  · exact no ⟨3,.original 1 rfl⟩
  exact bad

theorem heard :
    (∀ z, Initial current.occurs (member 3) true z ↔ z = 8) ∧
    Happens q rule true () 3 1 ∧ Happens q rule true () 8 4 ∧
    (∀ v, q.present 4 v () → frame.holds v 3) ∧
    ¬ q.present 4 false () ∧ Necessary frame 4 := by
  have here : frame.holds true 3 := .inr (.inr rfl)
  obtain ⟨_,x,_,_,base,initial,events⟩ :=
    inMind ground book current here ⟨false,by simp [frame,mental]⟩ (thinks rfl)
      (by rintro _ rfl; exact .inr rfl) (by rintro _ rfl ne; exact (ne rfl).elim)
      ⟨true,here,[8],by rintro _ rfl _; exact .head _⟩ (reduce rfl)
      (by intro x y hx hy ne; simp [member,ideas,AnswerOrderTests.idea] at hx hy; omega)
      governed dates supplied (IdeaInputs.fromTests revised)
  have eq : x = 3 := by
    have hit := base.1
    simp [member,ideas,AnswerOrderTests.idea] at hit
    omega
  subst x
  obtain ⟨_,actual,needs,_⟩ := events 1 pulse
  exact ⟨initial,pulse,actual,needs,fun no => Bool.false_ne_true (no ⟨8,.reflect (.original 1 rfl)⟩),
    FormalEssenceTests.realized.2.1⟩

end Ethica.Proofs.II.InTheObjectTests

namespace Ethica.Proofs.II.MissingTransfer
open I InTheObject DisjointInputs III.EssentialInputs

theorem failed :
    Happens scope inputs true true 3 2 ∧ scope.present (far.idea 2) true true ∧
    ¬ Happens scope inputs true true (far.idea 3) (far.idea 2) := by
  obtain ⟨g,r⟩ := root FormationTests.ground
  refine ⟨⟨.inr (.inl rfl),false,true,g,r,fun y j _ => y = 3 ∧ j = false,
    fun _ _ _ => False,?_,?_⟩,.inr (.inl rfl),?_⟩
  · intro y j diff
    funext d
    exact propext ⟨fun h => diff (Prod.ext h.1 h.2),False.elim⟩
  · intro eq
    have yes : inputs.answer g 2 true (fun y j _ => y = 3 ∧ j = false) := .inr (.inr ⟨rfl,rfl⟩)
    rcases eq.mp yes with small|⟨_,bad⟩|bad
    · omega
    · contradiction
    exact bad
  rintro ⟨_,j,k,hit⟩
  exact failure.2.2.2.2.2.1 3 (inputs.causal _ _ (necessary hit))

end Ethica.Proofs.II.MissingTransfer

namespace Ethica.Proofs.II.OnlyExercise
open I InTheObject IdeaEventTests ConstitutiveActs

def register : Clock ideas clock (· = 5) where
  dates := dates
  time _ := ()
  objects _ _ _ := Iff.rfl
  entries x _ v := by
    change on v (ideas.object (ideas.idea x)) → on v (ideas.idea x)
    rw [ideas.faithful]
    exact (exactDates x v).mpr
  sources g sub _ := .inl (by rw [only sub])

/-- The two-switch trial already used at II.12. The idea of the
first switch occurs in both trials, the idea of the light in one. -/
theorem switches :
    IdeaEvents.contributes ideas both 1 2 ∧
    register.occurs both 10 ∧ register.occurs (true,false) 5 ∧
    ¬ (∀ v, (register.occurs both 5 ↔ register.occurs v 5) → register.occurs v 10) := by
  have base : Essential frame register.occurs 1 (· = 5) (ideas.idea 1) :=
    ⟨rfl,exactDates 1⟩
  have gap : ModeWithGap clock 2 :=
    ⟨fun sub => (by decide : 2 ≠ (0 : Nat)) (only sub),
      fun all => by have := all (true,false) (); simp [clock,on] at this⟩
  have need : ∀ v, register.occurs v (ideas.idea 2) → frame.holds v 1 := by
    intro v hit
    have actual := (exactDates 2 v).mp hit
    simp [frame,on] at *
    exact actual.1
  have here : frame.holds both 1 := by simp [frame,on,both]
  refine ⟨joint.2.2.1,by simp [Clock.occurs,register,clock,on,both],
    by simp [Clock.occurs,register,clock,on],fun settled => ?_⟩
  have bad := (occurrenceOnly register here base gap need).mp settled (true,false)
  simp [register,clock,frame,on] at bad

end Ethica.Proofs.II.OnlyExercise
