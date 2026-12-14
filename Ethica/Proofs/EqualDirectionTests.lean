import Ethica.Proofs.EqualDirection
import Ethica.Proofs.MentalAnswersTests

namespace Ethica.Proofs.II.EqualDirectionTests
open I Determination AnswerOrder AnswerParts EqualDirection PerceptualRangeTests
  MentalAnswersTests III.BodilyDetermination PerceptualRange
open ConstituentBodyTests (partner)

theorem comparison {x : Nat} (target : x = 4 ∨ x = 7) :
    Copies ideas (rule false) x := by
  intro g r k u v same row
  have zero := Witness.only r.1.1.1
  subst g
  cases k
  · have copy (a : Table Nat Bool Prop) : (rule false).answer 0 (ideas.idea x) false
        (setSource 0 row a) = (rule false).answer 0 x false (pull ideas.idea a) := by
      have ne : x ≠ 0 := by omega
      apply propext
      constructor
      · intro all z hit
        simpa [setSource,pull,ideas] using all (z+20) ((AnswerPartsTests.shift ne _).mpr ⟨_,hit,rfl⟩)
      intro all z hit
      obtain ⟨y,use,rfl⟩ := (AnswerPartsTests.shift ne z).mp hit
      simpa [setSource,pull,ideas] using all _ use
    rw [copy,copy,same]
  rcases target with rfl|rfl <;>
    simp [rule,ideas,gate,partner,copies,pull,setSource] at same ⊢ <;> simp [same]

theorem independent {x : Nat} (target : x = 4 ∨ x = 7) :
    ¬ changes (rule false) (· = ideas.idea x) (ideas.idea x) := by
  rintro ⟨g,r,k,u,v,fixed,diff⟩
  apply diff
  apply (rule false).localAnswer
  intro z j use
  apply fixed z j use
  rintro rfl
  rcases target with rfl|rfl <;> simp [rule,MentalAnswersTests.edge,gate,partner,ideas,AnswerPartsTests.link] at use

/-- The two perceptions of II.34–35 obey the same law. Both
are inactive when the person is absent. -/
theorem together :
    Relative (rule false) 24 stock ∧ ¬ Relative (rule false) 27 stock ∧
    (∀ y, y = 24 ∨ y = 27 →
      Relative (rule false) y (other ideas (rule false) y) ∧
      (∀ w a, (story false).acts w y a ↔ Directs (story false) (rule false) book.makes w 0 y a) ∧
      (∃ a, (story false).acts (now,()) y a) ∧
      ¬ ∃ a, (story false).acts (none,()) y a) ∧
    changes (rule false) (fun z => other ideas (rule false) 27 z ∧ ¬ stock z) 27 ∧
    ¬ changes (rule false) (fun z => other ideas (rule false) 24 z ∧ ¬ stock z) 24 := by
  obtain ⟨g,r,all⟩ := II.p36 ground book analysis (running false).law (running false).positive
  have zero := Witness.only r.1.1.1
  subst g
  have result (x : Nat) (target : x = 4 ∨ x = 7) :=
    (all x).2.2.2.2.2 (comparison target) (fun h => by
      have eq := Witness.only h
      simp [ideas] at eq) (independent target)
  have missing := wrongAtSeven.2.2.2.2.2.1
  refine ⟨enough false,missing,?_,((result 7 (.inr rfl)).2 stock).mp missing,
    fun change => ((result 4 (.inl rfl)).2 stock).mpr change (enough false)⟩
  intro y target
  obtain ⟨x,hit,rfl⟩ : ∃ x, (x = 4 ∨ x = 7) ∧ ideas.idea x = y := by
    rcases target with rfl|rfl
    · exact ⟨4,.inl rfl,rfl⟩
    exact ⟨7,.inr rfl,rfl⟩
  refine ⟨(result x hit).1,(all x).2.2.1,⟨_,?_,rfl⟩,?_⟩
  · rcases hit with rfl|rfl <;> simp [present,ideas,now]
  simp [story,ideas,present]

/-- Supplying an omitted contributor need not alter the current image.
The intervention in the theorem tests the law across input tables. -/
theorem hidden :
    other ideas (rule false) 27 28 ∧ ¬ stock 28 ∧
    (∀ w a, (story false).acts w 27 a → ∃ b, (story false).acts w 28 b) ∧
    (story false).acts (now,()) 27 = (story false).acts (nextState,()) 27 ∧
    ¬ Relative (rule false) 27 stock := by
  have use : other ideas (rule false) 27 28 := by
    refine ⟨⟨8,rfl⟩,by decide,fun sub => ?_,false,false,?_⟩
    · have eq := Witness.only sub
      contradiction
    simp [rule,MentalAnswersTests.edge,AnswerPartsTests.link,partner]
  have perceived := seen false (x := 7) (v := now) (.inr rfl) (by decide)
  exact ⟨use,by decide,fun _ _ act => (suppliers (running false).positive act use).2,
    sameView 27 (.inr (.inl perceived)),together.2.1⟩

end Ethica.Proofs.II.EqualDirectionTests
