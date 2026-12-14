import Ethica.Proofs.EssenceProductionTests

namespace Ethica.Proofs.I.PositiveDeterminationTests

open Witness EssenceProductionTests Determination PartII

/-- The very same production, constitution and rules as in I.25.
The contribution of 0 to the essence of 3 passes through 6. -/
def account : EssenceProduction.Account spread (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes := Path (link true)
  transfer := transfer true
  compose := transitive true
  rules := equations true
  actual := actualSpread true
  productive := everyInput true
  coverage := allCovered

/-- Actors 2 and 3 each test for an affirmative action of the other.
The switch permits 3 to act. With both enabled, agreement on either
answer solves the equations. A negative action is still an action. -/
def response (on w : Bool) (x : Nat) := on = true ∧ w = true ∧ (x = 2 ∨ x = 3)

def exchange (on : Bool) : History frame Bool Prop where
  initial := false
  source _ := 0
  divine _ := divine
  present _ _ := True
  acts w x a := (x ≠ 3 ∨ on = true) ∧ a = response on w x
  event x _ := x+1
  precedes w := EventOrder frame (fun x _ => x+1)
    (fun x a => (x ≠ 3 ∨ on = true) ∧ a = response on w x)

def consult (on : Bool) : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ x := x ≠ 3 ∨ on = true
  uses i j := (i.1 = 3 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3)
  causal := by
    rintro ⟨y,_⟩ ⟨x,_⟩ edge
    change (y = 3 ∧ x = 2) ∨ (y = 2 ∧ x = 3) at edge
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨Nat.succ_ne_zero _,.inl rfl⟩
    · exact .inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩
  answer _ x _ u := (x = 2 ∧ u 3 () True) ∨ (x = 3 ∧ u 2 () True)
  localAnswer _ _ _ _ _ eq := propext (or_congr
    (and_congr_right fun two => eq 3 () (.inl ⟨rfl,two⟩) True)
    (and_congr_right fun three => eq 2 () (.inr ⟨rfl,three⟩) True))

theorem obeys (on : Bool) : Governed (exchange on) (consult on) := by
  intro w x a
  have answer : (consult on).answer 0 x () (Readout (exchange on) (consult on) w) =
      response on w x := by
    have existsTrue : ∃ a : Prop, a := ⟨True,trivial⟩
    cases on <;> cases w <;> simp [Readout,exchange,consult,response,existsTrue]
  change (_ ∧ a = response on w x) ↔ _ ∧ ∀ _ : Unit,
    a = (consult on).answer 0 x () (Readout (exchange on) (consult on) w)
  rw [answer]
  exact and_congr Iff.rfl ⟨fun eq _ => eq,fun all => all ()⟩

theorem operates : Operation spread (exchange true) (consult true) where
  law := obeys true
  realizes _ _ _ := .inr rfl
  represent g x _ u := ⟨(consult true).answer g x () u,fun _ => rfl⟩
  separate _ _ tests := tests ()
  manifest _ _ _ := trivial

theorem bothWays :
    ¬ link true 0 3 ∧
    (exchange true).event 2 True = (exchange true).event 2 False ∧
    Directs (exchange true) (consult true) account.makes true 0 2 True ∧
    Directs (exchange true) (consult true) account.makes false 0 2 False ∧
    ¬ Directs (exchange true) (consult true) account.makes false 0 2 True ∧
    ¬ SameInputs (exchange true) (consult true) true false 2 := by
  have yes : (exchange true).acts true 2 True := ⟨.inr rfl,by simp [response]⟩
  have no : (exchange true).acts false 2 False := ⟨.inr rfl,by simp [response]⟩
  have supply := fun w x a (_ : (exchange true).acts w x a) => operates.supplied ground w x
  obtain ⟨g,r,all⟩ := p26 ground spread account operates.law supply
  rw [only r.1.1.1] at all
  have fails : ¬ Directs (exchange true) (consult true) account.makes false 0 2 True := by
    intro given
    have eq := ((all false 2 True).1.mpr given).2
    simp [response] at eq
  refine ⟨multipleSolutions.2.2.2.1,rfl,(all true 2 True).1.mp yes,
    (all false 2 False).1.mp no,fails,fun same => ?_⟩
  obtain ⟨z,rz,persist⟩ := directionPersists ground spread account operates.law supply
  rw [only rz.1.1.1] at persist
  exact fails ((persist true 2 True yes false same True).mpr (fun _ => rfl))

/-- With 3 silent the rule still returns a negative answer.
Even a self-caused result with both divine causes can lack an
exercised input required for this reading of determination. -/
theorem silent :
    Governed (exchange false) (consult false) ∧
    Determines (exchange false) true 2 2 False ∧
    Determines (exchange false) true 0 2 False ∧
    Both frame account.makes 0 3 ∧
    ¬ Supplied (exchange false) (consult false) true 2 ∧
    ¬ Directs (exchange false) (consult false) account.makes true 0 2 False := by
  have act : (exchange false).acts true 2 False := ⟨.inl (by decide),by simp [response]⟩
  have absent : ¬ Supplied (exchange false) (consult false) true 2 := by
    intro supply
    obtain ⟨_,en,_⟩ := supply () 3 () (.inl ⟨rfl,rfl⟩)
    exact Bool.false_ne_true (en.resolve_left (fun ne => ne rfl))
  obtain ⟨g,r,all⟩ := multipleSolutions.2.2.2.2
  rw [only r.1.1.1] at all
  refine ⟨obeys false,⟨act,.inr ⟨by decide,.inr (.inl rfl)⟩⟩,⟨act,.inl rfl⟩,
    all 3,absent,fun given => ?_⟩
  rw [only r.1.1.1] at r
  exact absent ((directsIff (makes := account.makes) (obeys false) r all _ _ _).mp given).2

/-- Actor 3 produces 4, which still has both causes in the source.
Its live supplier 2 produces 3. Change only the relation of essential
causation as in I.25. Now the supplier's exercise lacks that cause. -/
theorem missingEssence :
    Operation spread (exchange true) (consult true) ∧
    Supplied (exchange true) (consult true) true 3 ∧
    Determines (exchange true) true 0 3 True ∧
    Both frame (Path (link false)) 0 ((exchange true).event 3 True) ∧
    Directs (exchange true) (consult true) account.makes true 0 3 True ∧
    ¬ Directs (exchange true) (consult true) (Path (link false)) true 0 3 True := by
  have act : (exchange true).acts true 3 True := ⟨.inr rfl,by simp [response]⟩
  obtain ⟨g,r,all⟩ := p26 ground spread account operates.law
    (fun w x _ _ => operates.supplied ground w x)
  rw [only r.1.1.1] at all
  have given := (all true 3 True).1.mp act
  have four : Path (link false) 0 4 :=
    .edge (.inr ⟨by decide,1,.inr ⟨rfl,.inl ⟨by decide,rfl⟩⟩⟩)
  refine ⟨operates,operates.supplied ground true 3,(all true 3 True).2.1 given,
    ⟨.inl rfl,four⟩,given,fun other => ?_⟩
  obtain ⟨_,_,_,_,_,lack⟩ := ((other.2.2 ()).1 2 () (.inr ⟨rfl,rfl⟩)).2
  exact missesThree lack.2

end Ethica.Proofs.I.PositiveDeterminationTests
