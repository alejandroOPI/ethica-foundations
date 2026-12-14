import Ethica.Proofs.ActingPredecessors
import Ethica.Proofs.PositiveDeterminationTests

namespace Ethica.Proofs.I.ActingTests

open Witness Acting Determination Cancellation EssenceProductionTests PositiveDeterminationTests

/-- The frame, production and account are those used in I.25 and I.26.
Actor 1 acts unconditionally but has no registered origin. From 2 on,
each actor asks its successor for an affirmative answer. -/
def dates (vary : Bool) : Scope frame Bool where
  present x _ u := x ≤ 1 ∨ u = true ∨ (vary = true ∧ 3 ≤ x)
  direct _ _ := False
  via y x := 2 ≤ x ∧ y = x+1

def acts (vary : Bool) (i : Bool × Bool) (x : Nat) (b : Prop) :=
  (dates vary).present x i.1 i.2 ∧ b = (x ≤ 1 ∨ i.2 = true)

def history (vary : Bool) : History frame (Bool × Bool) Prop where
  initial := (true,true)
  source _ := 0
  divine _ := divine
  present i x := (dates vary).present x i.1 i.2
  acts := acts vary
  event x _ := x+2
  precedes i := EventOrder frame (fun x _ => x+2) (acts vary i)

/-- The two tests read a single bit. One requires a yes at 2.
Above 2 it requires a yes unless the supplier actually says no. The
other test always copies an affirmative report. Both records use this rule. -/
def rule : Mechanism frame Prop Bool Prop where
  test b _ := b
  enabled _ _ := True
  uses i j := (2 ≤ j.1 ∧ i.1 = j.1+1) ∧ i.2 = false
  causal i j edge := .inr ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) edge.1.1),
    .inl edge.1.2⟩
  answer _ x k u := x ≤ 1 ∨ ((x = 2 ∨ ¬ u (x+1) false False) ∧ k = false) ∨ u (x+1) false True
  localAnswer := by
    intro _ x k u v eq
    apply propext
    by_cases small : x ≤ 1
    · simp [small]
    have e := eq (x+1) false ⟨⟨by omega,rfl⟩,rfl⟩
    exact or_congr Iff.rfl (or_congr
      (and_congr (or_congr Iff.rfl (not_congr (e False))) Iff.rfl) (e True))

theorem law (vary : Bool) : Governed (history vary) rule := by
  rintro ⟨w,u⟩ x b
  have yes : ∃ a : Prop, a := ⟨True,trivial⟩
  rcases (show x ≤ 1 ∨ x = 2 ∨ 3 ≤ x by omega) with small | rfl | large
  · simp [history,acts,dates,Fits,rule,small]
  · cases vary <;> cases u <;>
      simp [history,acts,dates,Fits,rule,Readout,yes,Bool.forall_bool]
  · have big : ¬ x ≤ 1 := by omega
    have large' : 3 ≤ x+1 := by omega
    have big' : ¬ x+1 ≤ 1 := by omega
    have diff : x ≠ 2 := by omega
    cases vary <;> cases u <;>
      simp [history,acts,dates,Fits,rule,Readout,yes,large,large',big,big',diff,Bool.forall_bool]
    exact fun no => ⟨fun b => (no b).elim,fun all => all _⟩

theorem supplied (vary : Bool) (i x b) (act : (history vary).acts i x b) :
    Supplied (history vary) rule i x := by
  rintro k y j ⟨⟨large,eq⟩,_⟩
  change 2 ≤ x at large
  change y = x+1 at eq
  subst y
  refine ⟨_,?_,rfl⟩
  rcases act.1 with small | yes | pair
  · omega
  · exact .inr (.inl yes)
  exact .inr (.inr ⟨pair.1,by omega⟩)

theorem aligned (vary : Bool) : Dates (dates vary) (history vary) :=
  fun _ _ _ => ⟨fun hit => ⟨_,hit,rfl⟩,fun ⟨_,hit,_⟩ => hit⟩

theorem classified (vary : Bool) : Classified (dates vary) rule := by
  rintro y x other ⟨j,k,edge⟩
  have eq : y = x+1 := edge.1.2
  exact .inr ⟨fun sub => Nat.succ_ne_zero x (eq.symm.trans (only sub)),edge.1⟩

theorem ready (vary : Bool) (y b) (act : (history vary).acts (true,true) y b) :
    Ready (history vary) rule (true,true) y := by
  by_cases zero : y = 0
  · subst y
    exact ⟨True,fun _ => propext ⟨fun _ => .inl (by decide),fun _ => trivial⟩⟩
  exact (withoutSelf (law vary) act (by
    rintro (eq | ⟨_,edge⟩)
    · exact zero eq
    omega)).1

theorem gap (vary : Bool) : ModeWithGap (dates vary) 2 :=
  ⟨fun sub => (by decide : 2 ≠ 0) (only sub),fun all => by
    have hit := all true false
    simp [dates] at hit⟩

theorem transmission : DatedLaws (dates false) where
  absolute _ _ _ _ no := no.elim
  transmits := by
    rintro y x ⟨big,eq⟩ w u (small | yes | ⟨bad,_⟩)
    · omega
    · exact .inr (.inl yes)
    cases bad

/-- OriginOn would make an unnecessary demand on actor 1. -/
theorem noOrigin (vary : Bool) : ¬ LiveAt (dates vary) true true := by
  intro live
  rcases live 1 (fun s => Nat.one_ne_zero (only s)) (.inl (by decide)) with
    ⟨_,no⟩ | ⟨_,edge,_⟩
  · exact no
  exact (by decide : ¬ 2 ≤ 1) edge.2.2.1.1

/-- Every selected predecessor is forced, present at the first
observation and absent at the other. It acts, answers a consulted
question, and causes the result of the recipient's exercise. -/
theorem line :
    ¬ LiveAt (dates false) true true ∧
    ∀ n : Nat, Link (dates false) (n+3) (n+2) ∧
      ¬ (dates false).present (n+3) true false ∧
      Directs (history false) rule account.makes (true,true) 0 (n+2) True ∧
      Determines (history false) (true,true) (n+3) (n+2) True ∧
      ∃ j k z, rule.uses (n+3,j) (n+2,k) ∧
        From (history false) rule account.makes (true,true) 0 (n+3) j z := by
  obtain ⟨g,r,s,start,trace,steps⟩ := p28 ground spread account (law false) (supplied false)
    (aligned false) transmission (classified false) (ready false) (gap false) (.inr (.inl rfl))
  rw [only r.1.1.1] at steps
  have eq (n : Nat) : s n = n+2 := by
    induction n with
    | zero => exact start
    | succ n ih => exact ((steps n).2.2.1.2.2.1.2).trans (congrArg Nat.succ ih)
  refine ⟨noOrigin false,fun n => ?_⟩
  have next := steps n
  have miss := trace.2.1 true false (by rw [start]; simp [dates]) (n+1)
  rw [eq n,eq (n+1)] at next
  rw [eq (n+1)] at miss
  have does : (history false).acts (true,true) (n+2) True :=
    ⟨.inr (.inl rfl),by simp⟩
  exact ⟨next.2.2.1,miss,next.2.2.2.2.2.1 _ does,
    ⟨does,.inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩⟩,next.2.2.2.2.2.2⟩

/-- The same law admits negative answers above 2. Actor 2 can now
disappear even though its sole supplier remains present. -/
theorem variation :
    Governed (history true) rule ∧
    (∀ i y b, (history true).acts i y b → Supplied (history true) rule i y) ∧
    Dates (dates true) (history true) ∧ Classified (dates true) rule ∧
    (∀ y b, (history true).acts (true,true) y b → Ready (history true) rule (true,true) y) ∧
    ModeWithGap (dates true) 2 ∧ (dates true).present 2 true true ∧
    Directs (history true) rule account.makes (true,true) 0 2 True ∧
    (history true).acts (true,false) 3 False ∧ Unbounded (dates true) 3 ∧
    ¬ DatedLaws (dates true) ∧ ¬ ∃ y, Link (dates true) y 2 ∧ ModeWithGap (dates true) y := by
  obtain ⟨g,r,all⟩ := p26 ground spread account (law true) (supplied true)
  rw [only r.1.1.1] at all
  have always : Unbounded (dates true) 3 := fun _ _ => .inr (.inr ⟨rfl,by decide⟩)
  have edge : Link (dates true) 3 2 :=
    ⟨by decide,fun s => (by decide : 3 ≠ 0) (only s),⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩
  refine ⟨law true,supplied true,aligned true,classified true,ready true,gap true,.inr (.inl rfl),
    (all _ _ _).1.mp ⟨.inr (.inl rfl),by simp⟩,⟨always _ _,by simp⟩,always,
    fun datesLaw => (gap true).2 ((p22 ground _ edge).1 datesLaw always),?_⟩
  rintro ⟨y,link,finite⟩
  have eq : y = 3 := link.2.2.1.2
  subst y
  exact finite.2 always

end Ethica.Proofs.I.ActingTests
