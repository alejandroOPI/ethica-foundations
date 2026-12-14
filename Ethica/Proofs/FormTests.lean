import Ethica.Proofs.CalendarReflection
import Ethica.Proofs.ReflectiveOrderTests
import Ethica.Proofs.BodilyKnowledgeTests
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.FormTests

open I PartII Form SelfAccess

section
open SecondOrderTests I.Witness

/-- Use the presence of one content to code the two views. -/
def showFirst : Display observer where
  write v x := v = true ∧ x = 12
  read := by
    intro s t same
    have eq := congrFun same 12
    change s = t
    cases s <;> cases t <;> simp_all [observer]

theorem names :
    First observer.toActivity 15 ∧ Represents ideas 15 4 ∧ Represents ideas 48 15 ∧
    expression ideas 15 = expression ideas 48 ∧
    bearer ideas 15 = bearer ideas 4 ∧ expression ideas 4 ≠ expression ideas 15 ∧
    (∀ m n, level ideas 4 m = level ideas 4 n → m = n) ∧
    ¬ ∃ decode : ((Nat → Prop) × Nat) → ((Nat → Prop) × Nat),
      ∀ n, decode (expression ideas (level ideas 4 (n+1))) = expression ideas (level ideas 4 n) := by
  obtain ⟨_,first,left,right,same,thought,_,_⟩ := p21 observer ground products evidence
  exact ⟨first,left,right,thought.symm,same,
    fun eq => ideas.distinct (congrArg Prod.snd eq.symm),
    fun m n eq => (unique evidence.extended evidence.extended m n eq).2,noDecoder evidence.extended⟩

theorem levels (n : Nat) :
    showFirst.knowsAgain (fun w => frame.holds w 15) n true ∧
    ¬ showFirst.knowsAgain (fun w => frame.holds w 15) n false ∧
    showFirst.atLevel n true ≠ showFirst.atLevel n false := by
  have all := (p21 observer ground products evidence).2.2.2.2.2.2.2
  refine ⟨(all showFirst _ n true).mpr (fun _ same => .inr (Eq.symm same)),?_,?_⟩
  · exact fun yes => ((all showFirst _ n false).mp yes false rfl).elim
      (by decide) Bool.false_ne_true
  · exact fun same => (by decide : true ≠ false) ((showFirst.same n true false).mp same)

def series : Trials observer Nat where
  date _ := true
  actual _ _ _ := Or.inr rfl
  fidelity _ _ _ := Or.inr rfl
  event _ := event

theorem registeredSeries : series.Registered account 4 :=
  ⟨fun _ => registered,⟨0,3,⟨rfl,rfl⟩,p12 observer ground registered 4 rfl 3 ⟨rfl,rfl⟩⟩,
    fun no => (no rfl).elim⟩

theorem both :
    (series.during 0).sees 12 ∧ aware showFirst true 39 := by
  apply p22 series showFirst ground products evidence registeredSeries
    (n := 0) (e := 3) ⟨rfl,rfl⟩
  · exact .edge (.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩)
  · intro v same _
    exact Or.inr (Eq.symm same)

end

section
open IdeaPartTests BodilyKnowledgeTests CompositeMindTests

def writing : Display observer where
  write v _ := v = true
  read := by
    intro s t same
    have eq := congrFun same 0
    change s = t
    cases s <;> cases t <;> simp_all [observer]

/-- Keep II.19, both date agreements and II.21. There is no path
out of 12. Iterated knowledge as an information test survives,
yet no idea of event 3 is perceived reflectively. -/
theorem noPath :
    BodilyKnowledge.knowsBody trials 2 0 ∧
    (∀ n, writing.knowsAgain (fun v => world.holds v 12) n true) ∧
    (trials.during 0).sees 13 ∧ ¬ (trials.during 0).sees 23 ∧
    ¬ aware writing true 23 ∧ ¬ witness trials writing 2 0 := by
  have know := BodilyKnowledgeTests.integrated.2.2.2.2.1
  have no : ¬ aware writing true 23 := by
    intro higher
    have analysis : FiniteAnalysis world (· = ideas.idea 3) :=
      analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)
    have path := ((Form.cost trials writing foundation production CompositeMindTests.evidence
      registration touch.1 analysis).mp higher).1
    have dead (y) : ¬ world.cause (ideas.idea 2) y := by
      simp [world,extra,ideas,OtherObjectTests.occurs,OtherObjectTests.candidates]
    cases path with
    | edge link | step link _ => exact dead _ link
  refine ⟨know,fun n => (writing.iterated _ n true).mpr
    (fun v same => (agreement.1 v).mpr (know v same)),(seen _).mpr rfl,
    fun yes => (by decide : 13 ≠ 3) ((seen 13).mp yes),no,?_⟩
  rintro ⟨z,_,noticed,_,higher⟩
  have eq := (seen z).mp noticed
  subst z
  exact no higher

end
section
open IdeaEventTests

/-- In one calendar existence depends only on the individual at
every level. Change just the availability of 50 and the first
two names in thought still express the same individual. -/
theorem incidence :
    (∀ w, ∃ Q : (Nat → Prop) → Prop, ∀ n, frame.holds w (level ideas 2 n) ↔
      Q (bearer ideas (level ideas 2 n))) ∧
    let j := ReflectiveOrderTests.HiddenDate.coding
    let f := ReflectiveOrderTests.HiddenDate.scene
    expression j 10 = expression j 50 ∧
      ¬ ∃ Q : (Nat → Prop) → Prop, ∀ n, f.holds (IdeaEventTests.both,false) (level j 2 n) ↔
        Q (bearer j (level j 2 n)) := by
  constructor
  · intro w
    exact (descends (i := ideas) (x := 2) rfl _).mpr (fun n => (exactDates _ w).symm)
  · intro j f
    have ex : j.aspect 2 = j.extension := rfl
    refine ⟨(thought ex 0).trans (thought ex 1).symm,fun all => ?_⟩
    have eq := (descends ex (f.holds (IdeaEventTests.both,false))).mp all 1
    have now : f.holds (IdeaEventTests.both,false) 10 :=
      ⟨.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)),fun h => (by decide : 10 ≠ 50) h |>.elim⟩
    exact Bool.false_ne_true ((eq.mp now).2 rfl)
end
end Ethica.Proofs.II.FormTests
