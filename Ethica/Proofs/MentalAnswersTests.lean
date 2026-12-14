import Ethica.Proofs.MentalAnswers
import Ethica.Proofs.ExplanatoryLimitsTests

namespace Ethica.Proofs.II.MentalAnswersTests
open I PartII ConstitutiveActs ConstituentBody PerceptualRange InTheObject AnswerOrder
  AnswerParts III.EssentialInputs PerceptualRangeTests MentalAnswers
open ConstituentBodyTests (partner)

abbrev edge := AnswerPartsTests.link

/-- The contact 3, 8, 7 of II.28. Keep its inputs, dates and first act.
One test records exercise. A second test transmits a variable value
around the 7, 8 pair and from 3 to 4, repeated at each order of ideas. -/
def copies (x : Nat) := x%20 = 4 ∨ x%20 = 7 ∨ x%20 = 8

def bias (flip : Bool) (x : Nat) := flip = true ∧ x%20 = 3 ∧ 20 ≤ x

/-- From 27 onward the second test of the image is suppressed by a
live input. The detection law of II.9 can vary the source setting.
At higher orders the input shifts with its object. -/
def gate (x : Nat) := x%20 = 7 ∧ 27 ≤ x

theorem gateLive {v x} (here : present v x) (on : gate x) : present v (x-27) := by
  unfold gate at on
  exact .inr ⟨(here.resolve_left (by omega)).1,by omega,by omega⟩

open Classical in
noncomputable def rule (flip : Bool) : Mechanism frame Prop Bool Prop where
  test a k := if k then a else True
  enabled _ _ := True
  uses z y := edge z.1 y.1 ∨ (gate y.1 ∧ z.1 = y.1-27)
  causal := by
    rintro z y (edge|⟨on,_⟩)
    · exact .inr edge.1
    exact .inr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 27) on.2))
  answer _ x k u := if k then
    (if copies x then u (partner x) true True ∧ (gate x → ¬ u (x-27) false True) else bias flip x)
    else ∀ z, edge z x → u z false True
  localAnswer := by
    intro g x k u s agree
    cases k
    · simp only [Bool.false_eq_true,↓reduceIte]
      exact propext ⟨fun all z use => (agree z false (.inl use) True).mp (all z use),
        fun all z use => (agree z false (.inl use) True).mpr (all z use)⟩
    simp only [↓reduceIte]
    split
    · rename_i yes
      have ne : x ≠ 0 := by unfold copies at yes; omega
      apply propext
      apply and_congr (agree _ true (.inl ⟨ne,.inl rfl⟩) True)
      exact ⟨fun h on bad => h on ((agree _ false (.inr ⟨on,rfl⟩) True).mpr bad),
        fun h on bad => h on ((agree _ false (.inr ⟨on,rfl⟩) True).mp bad)⟩
    rfl

def value (flip : Bool) (v : State) (x : Nat) :=
  ((x = 7 ∨ x = 8) ∧ v = nextState) ∨
  (flip = true ∧ (x%20 = 3 ∨ x%20 = 4) ∧ 20 ≤ x)

def story (flip : Bool) : History frame (State × Unit) Prop where
  initial := (now,())
  source _ := 0
  divine _ := Witness.divine
  present w := present w.1
  acts w x a := present w.1 x ∧ a = value flip w.1 x
  event x _ := x
  precedes _ _ _ := False

variable (flip : Bool)

theorem active {z y} (use : edge z y) :
    sensitive (rule flip) (z,false) (y,false) := by
  obtain ⟨g,r⟩ := I.root ground
  refine ⟨g,r,fun _ _ _ => True,fun x k _ => (x,k) ≠ (z,false),?_,?_⟩
  · intro x k ne
    simp [ne]
  exact fun eq => eq.mp (fun _ _ => trivial) z use rfl

theorem second (v : State) (x) (yes : present v x) :
    (rule flip).answer 0 x true (Readout (story flip) (rule flip) (v,())) =
      value flip v x := by
  simp [rule,Readout,story]
  split
  · rename_i copy
    have ne : x ≠ 0 := by unfold copies at copy; omega
    have presentPartner := (pairedDate ne v).mpr yes
    by_cases on : gate x
    · have never : ¬ value flip v x := by unfold gate at on; unfold value; omega
      simp [on,gateLive yes on,never]
      exact fun _ _ _ _ => ⟨_,Iff.rfl⟩
    simp only [on,false_implies,and_true]
    have same : value flip v (partner x) ↔ value flip v x := by
      unfold value partner
      unfold copies at copy
      split <;> apply or_congr
      all_goals first | exact and_congr (by omega) Iff.rfl | exact and_congr Iff.rfl (by omega)
    exact ⟨fun ⟨_,⟨_,eq⟩,h⟩ => same.mp (eq.mp h),
      fun h => ⟨_,⟨presentPartner,Iff.rfl⟩,same.mpr h⟩⟩
  rename_i no
  unfold copies at no
  unfold value bias
  simp only [show x ≠ 7 by omega, show x ≠ 8 by omega, show x%20 ≠ 4 by omega]
  simp

theorem reflects : IdeaInputs.Reflects ideas (rule flip) := by
  intro g r x k u s diff
  have ne : x ≠ 0 := by
    rintro rfl
    cases k <;> simp [rule,copies,edge,AnswerPartsTests.link] at diff
  have zero := Witness.only r.1.1.1
  subst g
  let raised := fun a : Table Nat Bool Prop =>
    setSource 0 (fun _ _ => False) (push ideas.idea ideas.object a)
  have back (a z) : raised a (z+20) = a z := by simp [raised,setSource,push,ideas]
  refine ⟨fun _ _ => False,?_⟩
  change (rule flip).answer 0 (x+20) k (raised u) ≠ (rule flip).answer 0 (x+20) k (raised s)
  cases k
  · have same (a) : (rule flip).answer 0 (x+20) false (raised a) =
        (rule flip).answer 0 x false a := by
      apply propext
      constructor
      · intro all z hit
        simpa only [back] using all (z+20) ((AnswerPartsTests.shift ne _).mpr ⟨_,hit,rfl⟩)
      intro all z hit
      obtain ⟨y,use,rfl⟩ := (AnswerPartsTests.shift ne z).mp hit
      rw [back]
      exact all _ use
    rwa [same,same]
  have copy : copies x := by
    apply Classical.byContradiction
    intro no
    simp [rule,no] at diff
  have shifted : copies (x+20) := by simpa [copies] using copy
  have eq : partner (x+20) = partner x + 20 := by unfold partner; split <;> split <;> omega
  have gates (a) : (gate (x+20) → ¬ raised a (x+20-27) false True) ↔
      (gate x → ¬ a (x-27) false True) := by
    by_cases on : gate x
    · have up : gate (x+20) := by unfold gate at *; omega
      have place : x+20-27 = (x-27)+20 := by have := on.2; omega
      rw [place,back]; simp [on,up]
    by_cases high : gate (x+20)
    · have e : x = 7 := by unfold gate at *; omega
      simp [gate,e,raised,setSource]
    simp [on,high]
  simpa only [rule,copy,shifted,↓reduceIte,eq,back,gates] using diff

theorem running : Exercises ideas q (story flip) (rule flip) where
  law := by
    rintro ⟨v,⟨⟩⟩ x a
    constructor
    · rintro ⟨yes,rfl⟩
      refine ⟨trivial,?_⟩
      intro k
      cases k
      · apply propext
        exact iff_of_true trivial (fun z use =>
          ⟨_,⟨AnswerPartsTests.supplied yes use,rfl⟩,rfl⟩)
      exact (second flip v x yes).symm
    rintro ⟨_,fit⟩
    have yes : present v x := by
      by_cases zero : x = 0
      · exact .inl zero
      obtain ⟨_,⟨on,_⟩,_⟩ := (fit false).mp trivial (partner x) ⟨zero,.inl rfl⟩
      exact (pairedDate zero _).mp on
    exact ⟨yes,(fit true).trans (second flip v x yes)⟩
  dates := by intro y v n; exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  positive := by
    rintro v x a act _ z _ (used|⟨on,eq⟩)
    · exact ⟨_,AnswerPartsTests.supplied act.1 used,rfl⟩
    change z = x-27 at eq
    subst z
    exact ⟨_,gateLive act.1 on,rfl⟩
  reflects := reflects flip
  somewhere := PerceptualRangeTests.exercises.somewhere

abbrev stock := (· = 23 : Nat → Prop)

theorem analysis : FiniteAnalysis frame (fun _ => True) :=
  fullAnalysis.mpr (fun _ _ need => .edge need)

theorem seen {x : Nat} (target : x = 4 ∨ x = 7) {v : State} (live : v ≠ none) :
    Perceived clock (rule flip) now v (ideas.idea x) := by
  refine ⟨congrArg ideas.idea (ideas.faithful x),23,
    (RepeatedPerceptionTests.first.2 _).mpr rfl,?_,_,_,active flip ?_⟩
  · rcases target with rfl|rfl <;> simp [q,ideas,present,live]
  rcases target with rfl|rfl <;> simp [edge,AnswerPartsTests.link,ideas,partner]

theorem enough : Relative (rule flip) 24 stock := by
  intro g rt k u w _ agree
  apply (rule flip).localAnswer
  intro z j use d
  have eq : z = 23 := by
    simpa [rule,edge,AnswerPartsTests.link,partner,gate] using use
  rw [agree _ eq]

theorem scales {v : State} : Calibrated clock (story false) (rule false) v := by
  intro z mem a b left right
  have eq : z = 3 := by change z+20 = 23 at mem; omega
  rw [eq] at left right
  rw [left.2,right.2]
  simp [value,ideas]

theorem presentFour :
    Relative (rule false) 24 stock ∧
    ∀ u, Compatible clock (story false) (rule false) now u →
      ∀ k, (rule false).answer 0 4 k u = (rule false).test False k := by
  obtain ⟨_,_,g,r,_,_,b,_,act,_,correct⟩ :=
    II.p34 ground analysis (running false) life.thinks life.reduce life.dep
      (seen false (x := 4) (.inl rfl) (v := now) (by decide)) (enough false)
  have zero := Witness.only r.1.1.1
  have off : b = False := by rw [act.2]; simp [value]
  subst g b
  exact ⟨enough false,correct scales⟩

abbrev inputs (flip : Bool) (w : State) : Table Nat Bool Prop :=
  Readout (story flip) (rule flip) (w,())

theorem rows (v : State) (x : Nat) (k : Bool) :
    inputs flip v x k True ↔ present v x ∧ (k = true → value flip v x) := by
  constructor
  · rintro ⟨a,⟨here,rfl⟩,eq⟩
    exact ⟨here,by rintro rfl; exact eq.mpr trivial⟩
  rintro ⟨here,yes⟩
  exact ⟨_,⟨here,rfl⟩,by cases k <;> simp [rule,yes]⟩

/-- The miscalibrated input 23 yields a wrong answer at 4 even though
24 is still adequate and every date and every conceptual link is fixed. -/
theorem mismatch :
    Perceived clock (rule true) now now 24 ∧ Relative (rule true) 24 stock ∧
    ¬ Calibrated clock (story true) (rule true) now ∧
    ∃ u, Compatible clock (story true) (rule true) now u ∧
      ¬ Readout (story true) (rule true) (now,()) 4 true ((rule true).answer 0 4 true u) := by
  let u := pull ideas.idea (inputs true now)
  have comp : Compatible clock (story true) (rule true) now u := fun _ _ => rfl
  have bad : ¬ inputs true now 4 true ((rule true).answer 0 4 true u) := by
    have yes : (rule true).answer 0 4 true u := by
      simpa [rule,copies,partner,u,pull,ideas,gate] using
        (show inputs true now 23 true True by rw [rows]; simp [value,present,now])
    rw [show (rule true).answer 0 4 true u = True from propext (iff_true_intro yes),rows]
    simp [value]
  refine ⟨seen true (.inl rfl) (by decide),enough true,?_,u,comp,bad⟩
  intro scale
  obtain ⟨g,r⟩ := I.root ground
  have zero := Witness.only r.1.1.1
  subst g
  obtain ⟨b,act⟩ := ((running true).dates 4 now ()).mp (by simp [q,present,now])
  exact bad ⟨_,act,(accurate (running true) r scale (x := 4) (enough true) act comp true).symm⟩

theorem compatible : Compatible clock (story false) (rule false) now (inputs false nextState) := by
  intro z mem
  have eq : z = 3 := by change z+20 = 23 at mem; omega
  subst z
  funext j d
  simp [inputs,Readout,story,ideas,now,nextState,value,present]

theorem single :
    FiniteAt (rule false) 0 7 true (inputs false now) := by
  refine ⟨[(8,true)],fun u fixed => ?_⟩
  simp only [rule,↓reduceIte,show copies 7 from .inr (.inl rfl),show partner 7 = 8 from rfl]
  rw [fixed 8 true (by simp)]
  simp [gate]

/-- Each answer is exercised under the same mechanism. The judgment
using the second state's inputs fails here, though the positive act
and the information available from the first idea persist. -/
theorem wrongAtSeven :
    Compatible clock (story false) (rule false) now (inputs false nextState) ∧
    Perceived clock (rule false) now nextState 27 ∧
    inputs false nextState 7 true True ∧ ¬ inputs false now 7 true True ∧
    RuledOut clock (story false) (rule false) now 7 true True ∧
    ¬ Relative (rule false) 27 stock ∧
    ∃ z j, ¬ stock (ideas.idea z) ∧ inputs false nextState z j ≠ inputs false now z j ∧
      Happens q (rule false) now () z 7 ∧ Happens q (rule false) now () (ideas.idea z) 27 := by
  have there := seen false (x := 7) (.inr rfl) (v := nextState) (by decide)
  have yes : inputs false nextState 7 true True := by rw [rows]; simp [value,present,nextState]
  have no : ¬ inputs false now 7 true True := by rw [rows]; simp [value,present,now,nextState]
  have eq : (rule false).answer 0 7 true (inputs false nextState) = True := by
    obtain ⟨_,act,eq⟩ := yes
    exact (((running false).law _ _ _).mp act).2 true |>.symm.trans eq
  obtain ⟨_,fixes,loss⟩ := II.p35 ground analysis (running false) life.thinks life.away
    (seen false (x := 7) (.inr rfl) (v := now) (by decide)) scales compatible true
  change (rule false).answer ((story false).source (now,clock.time now)) 7 true
    (inputs false nextState) = True at eq
  rw [eq] at fixes loss
  exact ⟨compatible,there,yes,no,fixes.mp no,(loss no).1,(loss no).2.2 single⟩

/-- The entire mental exercise, including test values at the very
image, agrees on the constituent and on everything perceived in either
state. Knowledge of the objective response therefore cannot be recovered
just by reading more tests at those same acts. -/
theorem sameView (z) (member : stock z ∨
    Perceived clock (rule false) now now z ∨ Perceived clock (rule false) now nextState z) :
    (story false).acts (now,()) z = (story false).acts (nextState,()) z := by
  have pair {v} (s : Perceived clock (rule false) now v z) : z = 24 ∨ z = 27 := by
    obtain ⟨_,y,base,_,_,_,hit⟩ := s
    have eq := (RepeatedPerceptionTests.first.2 y).mp base
    subst y
    have used := necessary hit
    simp [rule,edge,AnswerPartsTests.link,partner,gate] at used
    split at used <;> omega
  have cases : z = 23 ∨ z = 24 ∨ z = 27 :=
    member.imp_right (fun h => h.elim pair pair)
  rcases cases with rfl|rfl|rfl <;> simp [story,present,value,now,nextState]

theorem restoreEight :
    Happens q (rule false) now () 8 7 ∧ Happens q (rule false) now () 28 27 ∧
    ¬ stock 28 ∧
    ∀ u : Table Nat Bool Prop, u 8 true = inputs false now 8 true →
      (rule false).answer 0 7 true u = False := by
  have hit : sensitive (rule false) (8,false) (7,false) :=
    active false (by simp [edge,AnswerPartsTests.link,partner])
  refine ⟨⟨by simp [q,present,now],_,_,hit⟩,
    ⟨by simp [q,present,now],_,_,reflection (reflects false) hit⟩,by decide,?_⟩
  intro u same
  simp [rule,copies,partner,gate,same,rows,value]

end Ethica.Proofs.II.MentalAnswersTests
