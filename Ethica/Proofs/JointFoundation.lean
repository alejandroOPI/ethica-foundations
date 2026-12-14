import Ethica.Proofs.SourceExpressions
import Ethica.Proofs.PrivationTests
import Ethica.Proofs.DatedOrderTests

namespace Ethica.Proofs.II.JointFoundation
open I Tests PrivationTests I.EssenceProduction I.DatedOrder I.Determination
open PartII

/-- The II.35 subject, observations and causal order are fixed
throughout. The root alone is present at both states. -/
abbrev F := world higher

theorem bilateral : MutualA4 F := fun _ _ => Iff.rfl

/-- Assemble Ground from the I.4–14 argument without assuming
substance reasons, an identification of modes, or Ground. -/
theorem foundation : Ground F := by
  have sub := base higher
  have all (s) (ss : Substance F s) (a) : F.has s a := .inl (sole _ ss)
  have a1 : A1 F := by
    intro x
    by_cases eq : x = 0
    · exact .inl (eq.symm ▸ sub)
    exact .inr ⟨0,sub,eq,.inr rfl,.inl rfl⟩
  apply AttributeCuts.assemble true a1 bilateral.forward Models.many
    (fun s ss => ⟨0,all s ss _⟩) (Witness.labelTests (f := F) rfl).substances
  · exact fun x y sx sy _ a => iff_of_true (all x sx a) (all y sy a)
  · intro x y sx sy _
    rw [sole higher sx,sole higher sy]
    exact fun _ => Iff.rfl
  · exact AttributeCuts.crosses (fun _ _ => ⟨0,sub,.inl rfl,.inl rfl⟩)
  exact fun _ => ⟨0,.inl rfl,fun _ m => .inl (sole _ m.1)⟩

theorem rooted : Root F 0 := by
  obtain ⟨g,rt⟩ := root foundation
  exact sole higher rt.1.1.1 ▸ rt

/-- The older expression of 4 uses extension, while the source
expresses thought alone. No choice of efficient causes or rules
can make this particular presentation satisfy the I.25 account. -/
theorem obstruction {N : Type} : ¬ Nonempty (Account Private.production N) := by
  rintro ⟨d⟩
  obtain ⟨a,left,right,_⟩ := SourceExpressions.shared foundation rooted d 4
  exact (by decide : (2 : Nat) ≠ 0) ((show 2 = a from left).trans (show 0 = a from right).symm)

/-- Keep all the modal expressions. The source expresses its
entire attribute profile. A4 in both directions gives efficacy. -/
def express (x a : Nat) := x = 0 ∨ Private.production.express x a

theorem articulate : Articulate F express :=
  fun x _ _ _ => ⟨sight.aspect x,.inr rfl⟩

def production : Production F :=
  ⟨express,articulate,(SourceExpressions.efficacyIff rooted bilateral articulate).mpr (.inl rfl)⟩

theorem unchanged {x : Nat} (mode : ¬ Substance F x) (a : Nat) :
    production.express x a ↔ Private.production.express x a :=
  ⟨fun hit => hit.resolve_left (fun eq => mode (eq.symm ▸ base higher)),Or.inr⟩

theorem distinct : Distinctive production.express := by
  intro a
  obtain ⟨x,ne,eq⟩ : ∃ x, x ≠ 0 ∧ sight.aspect x = a := by
    cases a with
    | zero => exact ⟨3,by decide,rfl⟩
    | succ n =>
      refine ⟨3*n+1,by omega,?_⟩
      change V.channel (3*n+1) = n+1
      unfold V.channel
      split <;> omega
  exact ⟨x,.inr eq,fun b hit => eq.symm.trans (hit.resolve_left ne)⟩

/-- The change at the source is forced at every attribute, even
if the proposed account uses other rules or another essence type. -/
theorem minimal {N : Type} {p : Production F} (d : Account p N)
    (keep : ∀ x, ¬ Substance F x → ∀ a,
      p.express x a ↔ Private.production.express x a) (a : Nat) : p.express 0 a := by
  obtain ⟨x,hit,only⟩ := distinct a
  have mode : ¬ Substance F x := fun sub =>
    Nat.succ_ne_self a (only (a+1) (.inl (sole _ sub))).symm
  obtain ⟨b,other,top,_⟩ := SourceExpressions.shared foundation rooted d x
  exact (only b ((unchanged mode b).mpr ((keep x mode b).mp other))).symm ▸ top

def account := SourceExpressions.direct production rooted (fun _ _ _ => .inl rfl)

theorem productionChain :
    Plenitude production.express (F.has 0) ∧
    ∀ x, F.cause 0 x ∧ account.makes 0 x := by
  obtain ⟨g,r,_,full⟩ := p16Full foundation production.express articulate (growthOfDistinctive distinct)
  obtain ⟨z,rz,made⟩ := I.p25 foundation production account.constitution account.unique
    account.makes account.transfer account.compose account.rules account.actual
    account.productive account.coverage
  exact ⟨sole higher r.1.1.1 ▸ full,sole higher rz.1.1.1 ▸ made⟩

/-- Transport the existing I.28–33 line to this frame. Its
consulted edges x+1 → x all lie in the order of II.35. -/
def calendar : Scope F Bool where
  present := (ActingTests.dates false).present
  direct := (ActingTests.dates false).direct
  via := (ActingTests.dates false).via

def history : History F (Bool × Bool) Prop where
  initial := (true,true)
  source _ := 0
  divine _ := rooted.1.1
  present := (ActingTests.history false).present
  acts := (ActingTests.history false).acts
  event := (ActingTests.history false).event
  precedes i := EventOrder F (ActingTests.history false).event ((ActingTests.history false).acts i)

def rule : Mechanism F Prop Bool Prop where
  test := DatedOrderTests.short.test
  enabled := DatedOrderTests.short.enabled
  uses := DatedOrderTests.short.uses
  causal i j edge := .inr ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) edge.1.1),
    show j.1 < i.1 from edge.1.2.symm ▸ Nat.lt_succ_self _⟩
  answer := DatedOrderTests.short.answer
  localAnswer := DatedOrderTests.short.localAnswer

theorem work : DatedExercise calendar history rule :=
  ⟨DatedOrderTests.work.law,DatedOrderTests.work.supply,DatedOrderTests.work.dates,
    DatedOrderTests.work.separate,DatedOrderTests.work.ready,DatedOrderTests.work.stop⟩

theorem laws : DatedLaws calendar :=
  ⟨fun _ _ _ _ bad => bad.elim,ActingTests.transmission.transmits⟩

theorem classify : Acting.Classified calendar rule := by
  rintro y x _ ⟨_,_,edge⟩
  exact .inr ⟨fun sub => Nat.succ_ne_zero x (edge.1.2.symm.trans (sole _ sub)),edge.1⟩

theorem gap {x : Nat} (large : 2 ≤ x) : ModeWithGap calendar x := by
  refine ⟨fun sub => ?_,fun all => ?_⟩
  · have eq := sole higher sub
    omega
  have small : x ≤ 1 := (all false false).resolve_right (by simp)
  omega

/-- The world reports the diagonal date. At every positive
actor from 2 onwards this agrees with actual exercise there. -/
theorem align {x : Nat} (large : 2 ≤ x) (w : Bool) :
    F.holds w x ↔ ∃ a, history.acts (w,w) x a := by
  rw [← work.dates]
  change x = 0 ∨ w = true ↔ x ≤ 1 ∨ w = true ∨ (false = true ∧ 3 ≤ x)
  simp [show x ≠ 0 by omega,show ¬ x ≤ 1 by omega]

theorem regress {x : Nat} (large : 2 ≤ x) :
    ∃ s : Nat → Nat, s 0 = x ∧ Function.Injective s ∧ ∀ n,
      ModeWithGap calendar (s n) ∧ Link calendar (s (n+1)) (s n) ∧
      ∃ b, Directs history rule account.makes (true,true) 0 (s n) b := by
  obtain ⟨g,r,s,start,_,steps⟩ := I.p28 foundation production account work.law
    work.supply work.dates laws classify (work.ready (true,true)) (gap large) (.inr (.inl rfl))
  have eq (n) : s n = x+n := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have step : s (n+1) = s n + 1 := (steps n).2.2.1.2.2.1.2
      omega
  refine ⟨s,start,fun i j same => by rw [eq,eq] at same; omega,fun n => ?_⟩
  obtain ⟨finite,_,link,_,⟨b,acts⟩,all,_⟩ := steps n
  exact ⟨finite,link,b,sole higher r.1.1.1 ▸ all b acts⟩

theorem fixedOrder :
    (∀ w v, ProductionOrder history w = ProductionOrder history v) ∧
    ∀ x, ∃ a, ∀ w b, Occurs history w x b ↔ b = a := by
  have full : Complete production calendar :=
    fun _ _ _ _ _ => ⟨true,.inr (.inl rfl)⟩
  obtain ⟨_,_,_,all,same,_⟩ := I.p33 foundation production account work full DatedOrderTests.covered
  refine ⟨same,fun x => ?_⟩
  obtain ⟨a,yes⟩ := (all x).2
  exact ⟨a,fun w => (yes w).2⟩

end Ethica.Proofs.II.JointFoundation
