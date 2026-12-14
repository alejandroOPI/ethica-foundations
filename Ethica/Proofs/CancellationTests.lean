import Ethica.Proofs.LimitTests
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.I.CancellationTests

open LimitTests Cancellation

/-- Both tests ask for the same bit. Actor 2 consults 3 and
sometimes itself. Actor 4 can change independently throughout. -/
inductive Policy where
  | requireYes
  | unlessNo
  | copy
  deriving DecidableEq

def localInput (p : Policy) (k : Bool) := p = .copy ∨ k = true

def rule (p : Policy) : Mechanism (model false) Prop Bool Prop where
  test a _ := a
  enabled _ _ := True
  uses i j := i.2 = false ∧ ((j.1 = 4 ∧ i.1 = 4) ∨
    (j.1 = 2 ∧ (i.1 = 3 ∨ (i.1 = 2 ∧ localInput p j.2))))
  causal := by
    rintro ⟨y,l⟩ ⟨x,k⟩ edge
    simp only at edge
    exact .inr ⟨by dsimp; omega,by dsimp; omega⟩
  answer _ x k u :=
    if x = 4 then u 4 false True
    else if x = 2 then u 3 false True ∧
      (localInput p k → if p = .unlessNo then ¬ u 2 false False else u 2 false True)
    else True
  localAnswer := by
    intro _ x k u v eq
    split
    · rename_i four
      exact propext (eq 4 false ⟨rfl,.inl ⟨four,rfl⟩⟩ True)
    split
    · rename_i two
      refine propext (and_congr (eq 3 false ⟨rfl,.inr ⟨two,.inl rfl⟩⟩ True)
        (imp_congr_right fun yes => ?_))
      have own := eq 2 false ⟨rfl,.inr ⟨two,.inr ⟨rfl,yes⟩⟩⟩
      split
      · exact not_congr (own False)
      exact own True
    rfl

def row (p : Policy) (w : Bool) (x : Nat) (a : Prop) :=
  if x = 4 then a = (w = true)
  else if x = 2 ∧ w = false then
    match p with
    | .requireYes => False
    | .unlessNo => a = True
    | .copy => a = False
  else a = True

def book (p : Policy) : History (model false) Bool Prop where
  initial := true
  source _ := 0
  divine := actions.divine
  present _ _ := True
  acts := row p
  event x _ := result x
  precedes w := EventOrder (model false) (fun x _ => result x) (row p w)

theorem law (p : Policy) : Governed (book p) (rule p) := by
  intro w x a
  have yes : ∃ b : Prop, b := ⟨True,trivial⟩
  by_cases four : x = 4
  · subst x
    cases w <;> simp [Fits, Readout, book, rule, row, yes]
  by_cases two : x = 2
  · subst x
    cases p <;> cases w <;> simp [Fits, Readout, book, rule, row, localInput, yes, Bool.forall_bool]
  simp [Fits,book,rule,row,four,two]

theorem boundary (p : Policy) :
    Determines (book p) true 0 2 True ∧ Outside (book p) (rule p) true false 2 ∧
    (rule p).uses (3,false) (2,false) ∧ (rule p).uses (2,false) (2,true) ∧
    (book p).acts true 4 True ∧ ¬ (book p).acts false 4 True := by
  refine ⟨⟨by simp [book,row],.inl rfl⟩,?_,⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩,
    ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr rfl⟩⟩⟩,by simp [book,row],by simp [book,row]⟩
  intro k y j edge other z
  have three : y = 3 := by simpa [rule,other] using edge.2
  subst y
  simp [Readout,book,row,rule]

theorem short (p : Policy) (finite : p ≠ .copy) : Terminates (rule p).uses 2 := by
  rintro ⟨c,steps⟩
  have zero : c 1 = false := (steps 0).1
  simpa [rule,localInput,finite,zero] using (steps 1).2

/-- The absent row would require a yes on the first test and a
no on the second. Both tests ask about the same action. -/
theorem silence :
    let p := Policy.requireYes
    Governed (book p) (rule p) ∧ Determines (book p) true 0 2 True ∧
    Outside (book p) (rule p) true false 2 ∧ Terminates (rule p).uses 2 ∧
    LocalSolution (book p) (rule p) true 2 (fun _ => False) ∧
    ¬ Ready (book p) (rule p) true 2 ∧ ¬ ∃ a, (book p).acts false 2 a := by
  intro p
  have none : ¬ ∃ a, (book p).acts false 2 a := by simp [p,book,row]
  have missing := fun ready => none (stillActs (law p) (boundary p).1.1 rfl (boundary p).2.1 ready)
  exact ⟨law p,(boundary p).1,(boundary p).2.1,short p (by decide),
    (silentIff trivial).mpr missing,missing,none⟩

/-- Change only the response to a missing internal answer. In
particular the rule still consults both an outside and an own input. -/
theorem retained :
    let p := Policy.unlessNo
    Ready (book p) (rule p) true 2 ∧
    Determines (book p) false 0 2 True := by
  intro p
  have ready : Ready (book p) (rule p) true 2 := by
    refine ⟨True,fun k => ?_⟩
    have yes : ∃ b : Prop, b := ⟨True,trivial⟩
    simp [p,rule,erased,Readout,book,row,yes]
  exact ⟨ready,p27 (law p) (boundary p).1 rfl (boundary p).2.1 ready (short p (by decide))⟩

theorem copyWorks : Operation product (book .copy) (rule .copy) where
  law := law _
  realizes _ _ _ := trivial
  represent g x _ u := by
    refine ⟨(rule .copy).answer g x false u,fun k => ?_⟩
    simp [rule,localInput]
  separate _ _ eq := eq false
  manifest _ _ _ := trivial

theorem replaced :
    let p := Policy.copy
    Operation product (book p) (rule p) ∧ Outside (book p) (rule p) true false 2 ∧
    Ready (book p) (rule p) true 2 ∧ Determines (book p) true 0 2 True ∧
    Determines (book p) false 0 2 False ∧ ¬ Determines (book p) false 0 2 True ∧
    Drift (book p) (rule p) true false 2 := by
  intro p
  have active : (book p).acts false 2 False := by simp [book,p,row]
  have lost : ¬ Determines (book p) false 0 2 True := by simp [Determines,book,p,row]
  exact ⟨copyWorks,(boundary p).2.1,copyWorks.represent _ _ trivial _,(boundary p).1,
    ⟨active,.inl rfl⟩,lost,(lossIff (v := false) (law p) (boundary p).1 rfl (boundary p).2.1 ⟨_,active⟩).mp lost⟩

end Ethica.Proofs.I.CancellationTests
