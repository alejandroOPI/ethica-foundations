import Ethica.Proofs.DatedOrder
import Ethica.Proofs.DatedNecessityTests

namespace Ethica.Proofs.I.DatedOrderTests

open DatedOrder DatedNecessityTests ActingTests Witness EssenceProductionTests
open Determination Cancellation

/-- Keep the histories of I.29, including all their gaps. Each actor
from 2 up tests its supplier's first answer. That answer is fixed by
the rule. If the supplier is absent the two tests are incompatible. -/
def short : Mechanism frame Prop Bool Prop := { rule with
  answer := fun _ x k u => x ≤ 1 ∨ k = false ∨ u (x+1) false True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases small : x ≤ 1
    · simp [small]
    exact or_congr Iff.rfl (or_congr Iff.rfl
      (agree _ _ ⟨⟨by omega,rfl⟩,rfl⟩ True)) }

theorem covered (x) : Covers short.uses (Direct short) x := by
  intro c _ steps
  refine ⟨1,fun g u v => ?_⟩
  have first : (c 1).2 = false := (steps 0).2
  simp [short,first]

theorem endless : ¬ GroundedTests short :=
  fun stop => stop ⟨fun n => (n+2,false),fun _ => ⟨⟨by dsimp; omega,rfl⟩,rfl⟩⟩

theorem shortLaw : Governed (history false) short := by
  rintro ⟨w,u⟩ x b
  have yes : ∃ a : Prop, a := ⟨True,trivial⟩
  by_cases small : x ≤ 1
  · simp [history,acts,dates,Fits,short,rule,small]
  have large : ¬ x+1 ≤ 1 := by omega
  cases u <;> simp [history,acts,dates,Fits,short,rule,Readout,small,large,yes,Bool.forall_bool]

theorem work : DatedExercise (dates false) (history false) short := by
  refine ⟨shortLaw,supplied false,aligned false,separates,?_,stops⟩
  intro i x a act
  refine ⟨a,fun k => (((shortLaw _ _ _).mp act).2 k).trans ?_⟩
  apply short.localAnswer
  intro y j edge z
  have ne : y ≠ x := fun same => Nat.succ_ne_self x (edge.1.2.symm.trans same)
  exact ⟨fun hit => ⟨ne,hit⟩,And.right⟩

theorem shiftedWork : DatedExercise calendar shifted short :=
  ⟨fun i => shortLaw (atDay i),supply,align,separates,fun i => work.ready (atDay i),stops⟩

/-- The same producer, graph and rule allow a one-day shift. The
overall order is fixed, even though the order on Monday changes. -/
theorem moved :
    Complete spread calendar ∧ ¬ GroundedTests short ∧
    (∀ w v, ProductionOrder shifted w = ProductionOrder shifted v) ∧
    TracksOrder shifted ∧ shifted.precedes (true,true) 2 3 ∧
    ¬ shifted.precedes (false,true) 2 3 ∧ ¬ SameDay calendar shifted := by
  have full : Complete spread calendar := fun _ x _ _ w =>
    ⟨w,.inr (.inl (by simp))⟩
  obtain ⟨_,_,_,_,same,_⟩ := p33 ground spread PositiveDeterminationTests.account
    shiftedWork full covered
  refine ⟨full,endless,same,fun _ => rfl,?_,?_,?_⟩
  · have yes : shifted.acts (true,true) 2 True := ⟨.inr (.inl rfl),by simp [atDay]⟩
    exact EventOrder.step yes (.inr ⟨by decide,.inl rfl⟩)
  · have first {x y} (path : EventOrder frame shifted.event (shifted.acts (false,true)) x y) :
        ∃ a, shifted.acts (false,true) x a := by
      induction path with
      | step act _ => exact ⟨_,act⟩
      | join _ _ ih _ => exact ih
    intro path
    exact different.2.2.2.1 ((align 2 false true).mpr (first path))
  intro fixed
  exact different.2.2.2.1 (((fixed true true false).1 2).mp (.inr (.inl rfl)))

theorem alternate : Crosses (feeds short) (fun x => x % 2 = 0) := by
  intro s steps
  obtain ⟨_,_,_,edge⟩ := steps 0
  have eq : s 1 = s 0 + 1 := edge.1.2
  by_cases even : s 0 % 2 = 0
  · exact ⟨0,even⟩
  exact ⟨1,by omega⟩

theorem alignedOrder :
    ¬ Crosses (feeds short) (fun x => x = 2) ∧
    SameDay (dates false) (history false) ∧
    (SameDay calendar shifted ↔ Synchronized calendar (fun x => x % 2 = 0)) := by
  obtain ⟨_,_,_,_,_,agree⟩ := p33 ground spread PositiveDeterminationTests.account
    work (fun _ _ _ _ _ => ⟨true,.inr (.inl rfl)⟩) covered
  obtain ⟨_,_,_,_,_,shift⟩ := p33 ground spread PositiveDeterminationTests.account
    shiftedWork moved.1 covered
  refine ⟨?_,(agree (fun _ => rfl) _ alternate).mpr (fun _ _ _ _ _ => id),
    shift (fun _ => rfl) _ alternate⟩
  intro every
  obtain ⟨n,bad⟩ := every (fun n => n+3) fun n =>
    ⟨Nat.succ_ne_self _,false,false,⟨by dsimp; omega,rfl⟩,rfl⟩
  omega

/-- Copy the inactive day into both positions in one world. The
local equations and the question criterion continue to hold. -/
theorem incomplete :
    let t := Chronicle.splice shifted cut
    DatedExercise combined t short ∧ ¬ Complete spread combined ∧
    Occurs t true 2 True ∧ ¬ ∃ b, Occurs t false 2 b := by
  intro t
  have applied : DatedExercise combined t short :=
    ⟨fun i => shiftedWork.law (cut i.1 i.2,i.2),fun i => shiftedWork.supply (cut i.1 i.2,i.2),
      fun x w u => align x (cut w u) u,separates,fun i => shiftedWork.ready (cut i.1 i.2,i.2),stops⟩
  have no : ¬ ∃ b, Occurs t false 2 b := by
    rintro ⟨b,u,yes⟩
    exact omitted.2.2.2.2.2.1 ⟨u,b,yes⟩
  refine ⟨applied,fun full => no ((completeIff ground spread applied).mp full false 2),
    ⟨true,?_⟩,no⟩
  exact ⟨.inr (.inl rfl),by simp [atDay,cut]⟩

namespace Line

/-- Keep the same attributes and causal relations but now let every
thing exist in both worlds, even on the separate state predicate.
Use paths of actual causes for the relation of essential production. -/
def products : Production constantFrame :=
  ⟨spread.express,spread.articulate,spread.efficacy⟩

def account : EssenceProduction.Account products (Nat → Prop) where
  constitution := profiles constantFrame
  unique _ _ eq := eq
  makes := PartII.Path constantFrame.cause
  transfer _ _ _ cause := .edge cause
  compose _ _ _ first last := by
    induction first with
    | edge e => exact .step e last
    | step e _ ih => exact .step e (ih last)
  rules := equations true
  actual := actualSpread true
  productive := by
    rintro a x _ mode ⟨y,e,rfl⟩ _
    exact ⟨y,rfl,.edge (compatible true _ _ (.inr ⟨fun eq => mode (eq.symm ▸ sub),a,e⟩))⟩
  coverage := allCovered

/-- Keep the very consultations of the positive example. Copy the
supplier on both tests. No actor recurs, and no actor is silent. -/
def echo : Mechanism constantFrame Prop Bool Prop where
  test := short.test
  enabled := short.enabled
  uses := short.uses
  causal := short.causal
  answer := fun _ x _ u => x ≤ 1 ∨ u (x+1) false True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases small : x ≤ 1
    · simp [small]
    exact or_congr Iff.rfl (agree _ _ ⟨⟨by omega,rfl⟩,rfl⟩ True)

def response (w : Bool) (x : Nat) (a : Prop) := a = (x ≤ 1 ∨ w = true)

/-- Only the event of actor 2 depends on its answer.
The actor causes either result. -/
noncomputable def result (x : Nat) (b : Prop) :=
  open Classical in if x = 2 ∧ b then 1 else x+1

noncomputable def line : History constantFrame (Bool × Unit) Prop where
  initial := (false,())
  source _ := 0
  divine _ := divine
  present _ _ := True
  acts i := response i.1
  event := result
  precedes i := EventOrder constantFrame result (response i.1)

theorem exercise : DatedExercise (full constantFrame) line echo := by
  have law : Governed line echo := by
    rintro ⟨w,u⟩ x a
    by_cases small : x ≤ 1
    · simp [line,response,echo,short,rule,Fits,small]
    have large : ¬ x+1 ≤ 1 := by omega
    simp [line,response,echo,short,rule,Fits,Readout,small,large]
    exact iff_congr Iff.rfl ⟨fun h => ⟨_,Iff.rfl,h⟩,fun ⟨_,eq,h⟩ => eq.mp h⟩
  exact ⟨law,fun _ _ _ _ _ _ _ _ => ⟨_,rfl⟩,
    fun _ _ _ => ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩,
    separates,fun _ _ _ _ => ⟨_,fun _ => rfl⟩,stops⟩

theorem rising : echo.uses = short.uses ∧
    ∀ c : Nat → Nat, (∀ n, feeds echo (c (n+1)) (c n)) →
      ∀ n, c n = c 0 + n := by
  refine ⟨rfl,fun c steps n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,_,_,edge⟩ := steps n
    exact edge.1.2.trans (congrArg Nat.succ ih)

theorem effective (x b) : constantFrame.cause x (result x b) := by
  by_cases hit : x = 2 ∧ b
  · rw [show result x b = 1 by simp [result,hit],hit.1]
    exact .inr ⟨by decide,.inl rfl⟩
  rw [show result x b = x+1 by simp [result,hit]]
  exact .inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩

theorem stopsAtTwo {y} (path : ProductionOrder line true 2 y) : y = 2 := by
  suffices close : ∀ x z, ProductionOrder line true x z → x = 2 → z = 2 from
    close 2 y path rfl
  intro x z order
  induction order with
  | @step x z a act cause =>
    rintro rfl
    obtain ⟨_,eq⟩ := act
    have yes : a = True := (show a = (2 ≤ 1 ∨ true = true) from eq).trans (by simp)
    rw [yes] at cause
    change constantFrame.cause (result 2 True) z at cause
    simp [result,constantFrame,frame] at cause
    omega
  | join _ _ left right => exact fun hit => right (left hit)

/-- In contrast to a mere change of date, here the complete order
changes. Every actor acts, at the only date, in both worlds. -/
theorem twoOrders :
    DatedExercise (full constantFrame) line echo ∧ Complete products (full constantFrame) ∧
    TracksOrder line ∧ (∀ x b, constantFrame.cause x (line.event x b)) ∧
    ¬ Covers echo.uses (Direct echo) 2 ∧
    ProductionOrder line false 2 4 ∧ ¬ ProductionOrder line true 2 4 := by
  have left : Occurs line false 2 False := ⟨(),by simp [line,response]⟩
  have right : Occurs line true 2 True := ⟨(),by simp [line,response]⟩
  refine ⟨exercise,fun _ _ _ _ _ => ⟨(),trivial⟩,fun _ => rfl,effective,?_,
    EventOrder.step left ?_,fun path => (by decide : 4 ≠ 2) (stopsAtTwo path)⟩
  · intro cover
    exact sourceDiff exercise.law exercise.supply exercise.separate cover
      left.choose_spec right.choose_spec (by decide : False ≠ True) rfl
  change constantFrame.cause (result 2 False) 4
  rw [show result 2 False = 3 by simp [result]]
  exact .inr ⟨by decide,.inr (.inl rfl)⟩

/-- The two answers are each prescribed on their own exercised
inputs by I.29. Every object and every event exists in both worlds. -/
theorem prescribed :
    Ground constantFrame ∧ (∀ w x, constantFrame.holds w x) ∧
    Directs line echo account.makes (false,()) 0 2 False ∧
    Directs line echo account.makes (true,()) 0 2 True ∧
    ProductionOrder line false ≠ ProductionOrder line true := by
  obtain ⟨g,r,_,_,acts,_⟩ := p29 constantGround products account exercise.law exercise.supply
    exercise.dates exercise.separate exercise.ready exercise.stop
  rw [only r.1.1.1] at acts
  obtain ⟨_,_,_,_,_,yes,no⟩ := twoOrders
  exact ⟨constantGround,fun _ _ => trivial,
    ((acts false () 2).2 False).1.mp (by simp [line,response]),
    ((acts true () 2).2 True).1.mp (by simp [line,response]),
    fun eq => no ((congrFun (congrFun eq 2) 4).mp yes)⟩

end Line

end Ethica.Proofs.I.DatedOrderTests
