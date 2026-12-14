import Ethica.Proofs.EncounterJudgment
import Ethica.Proofs.MissingPremiseTests
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.EncounterJudgmentTests

open I EncounterJudgment

section
open PartKnowledgeTests ResponseProfileTests

def book := ledger ideas external

def prompt (z : Nat) := z = 33

/-- In the II.28 experiment the first setting yields 3 in either
case. Suppose its idea prompts the conjecture that the second
setting yields 20. The actual joint rule would yield 3 there. -/
theorem correctedTest :
    (d.during 0).sees 33 ∧
    IdeaEvents.input account (true,true) 4 3 ∧ IdeaEvents.input account (true,false) 4 20 ∧
    corrected ideas external (true,true) (true,false) false true prompt := by
  obtain ⟨v,k,apart,equal,first,second,all⟩ :=
    fromConfusion ideas external MissingPremiseTests.confused
  have right := all prompt rfl
  have index : k = true := by cases k; exact (apart rfl).elim; rfl
  subst k
  have other : v = (true,false) := by
    have fst : v.1 = true := equal.symm
    refine Prod.ext fst ?_
    cases bit : v.2 with
    | false => rfl
    | true =>
      have eq : v = d.date 0 := Prod.ext fst bit
      subst v
      exact (right.2.1.2 rfl).elim
  subst v
  exact ⟨externalResult.1,first,second,right⟩

/-- The positive content need not be altered to correct the
judgment. Without a prompt the very same ignorance yields no error. -/
theorem unchanged :
    (∀ k, book.correct (true,true) k) ∧
    book.idea (true,true) false = 33 ∧ book.idea (true,false) false = 33 ∧
    book.mistaken (alone false) prompt false (fun v => external.profile v true = 20) (true,true) ∧
    (¬ book.mistaken (alone false) (fun _ => False) false
      (fun v => external.profile v true = 20) (true,true)) ∧
    ¬ book.assents (together false true) prompt false
      (fun v => external.profile v true = 20) (true,true) := by
  obtain ⟨_,err,_,_,stops,_⟩ := correctedTest.2.2.2
  exact ⟨fun k => ideas.faithful _,rfl,rfl,err,fun bad => bad.1.1,stops⟩

/-- A decisive answer to the first question is possible despite
the failure of isolation even at this one case. -/
theorem localAnswer :
    ¬ book.isolates (alone false) (true,true) ∧
    ∀ p : Prop, ¬ book.excluded (alone false)
      (fun t => (external.profile t false = 3) = p) (true,true) → p = True := by
  constructor
  · rintro ⟨stock,use,fix⟩
    have same : book.agrees (true,true) (true,false) stock := by
      intro k mem
      rw [use k mem]
      rfl
    exact (by decide : (3 : Nat) ≠ 20) (congrFun (fix _ same) true)
  · have decision : decisive book (alone false) (true,true) (fun t => external.profile t false = 3) :=
      ⟨(· = false),fun _ eq => eq,fun _ same => congrArg (· = 3) (same false rfl)⟩
    intro p no
    exact ((answerIff book _ _ (faithful ideas external _ _) _).mp decision p no).trans (eq_true rfl)

end

section
open I.Witness

/-- Entry false names the event 5 of agent 4, entry true its cause 6.
The book stays fixed while access to it changes. -/
def acts : EvidenceBook SecondOrderTests.ideas Bool Bool where
  idea _ k := SecondOrderTests.ideas.idea (if k then 6 else 5)
  about _ k := if k then 6 else 5

theorem blocked :
    (∀ k, acts.correct true k) ∧
    acts.excluded (alone false) (independent order.history 4) true ∧
    ∀ ask image, ¬ acts.assents (alone false) ask image (independent order.history 4) true := by
  have op : Operation production order.history order.mechanism :=
    Order.operation (fun _ _ _ => trivial)
  exact ⟨fun _ => SecondOrderTests.ideas.faithful _,
    (freedomBlocked acts (alone false) true order.history 4 ground op
      (fun sub => (by decide : 4 ≠ 0) (only sub)) ⟨(· = false),fun _ eq => eq⟩).2⟩

/-- The agent can report the very act and lack an entry identifying
any determinant. The second entry names a particular finite cause.
A merely existential consequence was already available by blocked. -/
theorem attribution :
    seemsFree acts (alone false) true order.history 4 ∧
    ¬ independent order.history 4 true ∧
    ¬ seemsFree acts (together false true) true order.history 4 := by
  have cause (v) : determinesAt order.history 4 6 v :=
    ⟨by decide,5,rfl,Or.inr ⟨by decide,Or.inl rfl⟩⟩
  have initial : seemsFree acts (alone false) true order.history 4 := by
    refine ⟨⟨(· = false),fun _ eq => eq,false,5,rfl,rfl,rfl,fun _ _ => rfl⟩,?_⟩
    rintro ⟨stock,use,k,mem,rule⟩
    obtain ⟨_,a,act,link⟩ := rule true (fun j _ => blocked.1 j)
    change a = 5 at act
    rw [use k mem,act] at link
    exact (by simp [frame] : ¬ frame.cause 5 5) link
  refine ⟨initial,fun free => free ⟨6,cause true⟩,?_⟩
  apply (reviseFreedom acts _ true order.history 4 (together false true)
    (fun _ permitted j yes => Or.inl (permitted j yes)) initial).mpr
  exact ⟨(· = true),fun _ eq => Or.inr eq,fun only => Bool.false_ne_true (only true rfl).symm,
    true,rfl,fun v _ => cause v⟩

end
end Ethica.Proofs.II.EncounterJudgmentTests
