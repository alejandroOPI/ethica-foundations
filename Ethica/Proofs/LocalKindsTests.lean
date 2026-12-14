import Ethica.Proofs.LocalKinds
import Ethica.Proofs.ConsequentIdeasTests
import Ethica.Proofs.Merchants
import Ethica.Proofs.SharedKnowledgeTests

namespace Ethica.Proofs.II.LocalKindsTests

open I LocalKinds EncounterJudgment

section Merchant
open Merchants Tests PrivationTests

private theorem fit {S K : Type} (values : S → K → Nat) (can : (K → Prop) → Prop) (s : S) :
    FullAccount.Fit (book values) can s :=
  FullAccount.coded _ _ _ ((fullAnalysis (f := world higher)).mpr (explains higher))
    (fun _ => rfl)

/-- The merchant who repeats six has a real image of the third
term. In the second exercise, no feature available on that basis
refutes the suggestion. The proposed value is false nonetheless. -/
theorem repeated :
    sheet.mistaken Merchants.alone (· = 12) none (fun t => fourth t = 6) other ∧
    ¬ decisive sheet Merchants.alone other (fun t => fourth t = 6) ∧
    ¬ FullAccount.feature sheet Merchants.alone other (fun t => fourth t = 6) ∧
    sheet.missing Merchants.alone (fun t => fourth t = 6) other ∧
    ¬ distinguishesAt sheet Merchants.alone other fourth := by
  have use : Merchants.alone readThird := fun _ eq => eq
  have err := roteSix.2.2.2.1
  obtain ⟨_,iff,gap⟩ := p41 (soundWorld higher) (fit terms Merchants.alone other)
    (.prior _ roteSix.1) use (· = 6) (· = 12) none ⟨_,use,rfl⟩ rfl
    (fun sub => (by decide : (12 : Nat) ≠ 0) (sole _ sub))
  have openQ := (iff.mp err).2.2.2
  refine ⟨err,openQ,(gap err).1,(gap err).2,fun all => ?_⟩
  obtain ⟨ks,allowed,fix⟩ := (distinctionIff (ofParallel _ _ _ (soundWorld higher)
    (faithfulBook terms))).mp all
  exact openQ ⟨ks,allowed,fun t same => congrArg (· = 6) (fix t same)⟩

/-- The same method of establishing the ratio yields an account
of every verdict. Even limiting reason to the first column leaves
operational discrimination intact for a rote procedure, so it
cannot identify the kind of knowledge that was exercised. -/
theorem recipes :
    Origin sheet allTerms groups exampleCase .reason (fun t v => fourth t = v) ∧
    Origin sheet allTerms groups exampleCase .intuition (fun t v => fourth t = v) ∧
    Origin sheet allTerms byFirst exampleCase .imagination fourth ∧
    distinguishesAt sheet Merchants.together exampleCase fourth ∧
    ¬ Provenance sheet allTerms byFirst .reason (fun t => fourth t = 6) ∧
    ¬ sheet.mistaken Merchants.together (· = 12) none (fun t => fourth t ≠ 6) exampleCase := by
  have ok := fit terms Merchants.together exampleCase
  have display : sheet.idea exampleCase none = 12 := rfl
  have result {kind} (path : Provenance sheet allTerms groups kind fourth) :=
    (p42 (soundWorld _) ok (.prior _ path) trivial (prompt := (· = 12))
      (image := none) display).1
  have reason := result demonstration (by intro eq; cases eq)
  have sighted := result glance (by intro eq; cases eq)
  have clean := FullAccount.consulted _ _ _ (soundWorld higher) ok
  exact ⟨reason.1,sighted.1,.prior _ withoutProof.1,reason.2,explainingSix.2.2.2,
    fun bad => (vulnerableIff clean (prompt := (· = 12)) (image := none) display).mpr
      bad reason.2⟩

/-- Two entries, never available together. Each false proposed
pair can be excluded, one coordinate at a time, but no stock
confirms the actual pair. Denying the pair survives both tests. -/
def coordinate (s : Bool × Bool) (k : Bool) := if (if k then s.2 else s.1) then 2 else 3
def separate (ks : Bool → Prop) := ∃ k, ks = (· = k)

theorem split :
    let b := book coordinate
    let s := (true,true)
    (∀ v, ¬ b.excluded separate (fun t => t = v) s ↔ v = s) ∧
    ¬ distinguishesAt b separate s id ∧
    b.mistaken separate (· = 9) false (fun t => t ≠ s) s := by
  intro b s
  have ok : sound b separate s := FullAccount.consulted _ _ _ (soundWorld higher)
    (fit coordinate separate s)
  have gap : ¬ distinguishesAt b separate s id := by
    intro test
    obtain ⟨ks,⟨k,rfl⟩,fix⟩ := (distinctionIff ok).mp test
    cases k
    · exact (by decide : s ≠ (true,false)) (fix (true,false) (by rintro _ rfl; rfl))
    · exact (by decide : s ≠ (false,true)) (fix (false,true) (by rintro _ rfl; rfl))
  refine ⟨fun v => ⟨fun unopposed => ?_,?_⟩,gap,
    (vulnerableIff ok (prompt := (· = 9)) (image := false) rfl).mp gap⟩
  · have equal (k) : coordinate s k = coordinate v k := by
      apply Classical.byContradiction
      intro ne
      exact unopposed ((exclusionAt b separate s ok _).mpr
        ⟨(· = k),⟨k,rfl⟩,by rintro _ same rfl; exact ne (same k rfl)⟩)
    have left := equal false
    have right := equal true
    rcases v with ⟨a,c⟩
    cases a <;> cases c <;> simp [s,coordinate] at *
  · rintro rfl ⟨ks,use,no⟩
    exact no _ (ok ks use) rfl

end Merchant

section Perception
open PartKnowledgeTests ResponseProfileTests CommonFeaturesTests SharedKnowledgeTests

def entries : EvidenceBook ideas W Bool :=
  ⟨fun w k => ideas.idea (external.profile w k),external.profile⟩

def first (k : Bool) := k = false
def questions (v : W) := (visible v 2,code v 4)

/-- Combine an internal common feature from II.38 with a regional
external one from II.39. One reading suffices for the pair although
neither full response profile is settled. -/
theorem encounter :
    Origin entries first (fun (_ : Unit) _ => True) (d.date 0) .reason questions ∧
    distinguishesAt entries (alone false) (d.date 0) questions ∧
    ¬ Profiles.Settled ((observer false).view 32) external.profile (d.date 0) ∧
    ¬ Profiles.Settled ((observer false).view 32) own.profile (d.date 0) := by
  have left : ConsequentIdeas.Reason (observer false) (fun v => visible v 2) :=
    .internal d now across.1
  have right : ConsequentIdeas.Reason (observer false) (fun v => code v 4) :=
    .external d now lit.2.2
  let facts (k : Bool) (v : W) := if k then code v 4 else if visible v 2 then 1 else 0
  have both : ConsequentIdeas.Reason (observer false) questions := by
    have derive (k) : ConsequentIdeas.Reason (observer false) (facts k) := by
      cases k
      · exact .infer (fun _ : Unit => fun v => visible v 2)
          (fun row => if row () then 1 else 0) (fun _ => left)
      · exact right
    have eq : questions = fun v => (decide (facts false v = 1),facts true v) := by
      funext v
      cases v with | mk a c => cases a <;> rfl
    rw [eq]
    exact .infer facts (fun row => (decide (row false = 1),row true)) derive
  have route : Origin entries first (fun (_ : Unit) _ => True) (d.date 0) .reason questions := by
    refine .observed both (fun v agree => ?_)
    have same : true = v.1 := faithful false (agree false rfl)
    exact congrArg (fun z => (z,false)) same
  have fit := FullAccount.coded entries (alone false) (d.date 0) (analysis _) (fun _ => rfl)
  have result := p42 ground fit route (fun _ eq => eq)
    (prompt := (· = 33)) (image := false) rfl
  exact ⟨route,(result.1 (by intro eq; cases eq)).2,across.2.2⟩

end Perception
section Consequence
open DurationKnowledgeTests ExternalDurationTests ConsequentIdeasTests
open ConstitutiveAnswerTests (observer book)

/-- A consequence recognized here, although no global derivation
from this same stock can recover it. Changing the date to the next
instant blocks *every* higher route from the stock even here. -/
theorem timely :
    let domains := fun (_ : Unit) (_ : W) => True
    let ks := (· = false)
    Origin book ks domains observer.now .reason (query 0) ∧
    distinguishesAt book (alone false) observer.now (query 0) ∧
    ¬ Provenance book ks domains .reason (query 0) ∧
    ∀ kind, Origin book ks domains observer.now kind (query 1) → kind = .imagination := by
  intro domains ks
  have route : Origin book ks domains observer.now .reason (query 0) := by
    refine .consequence operation (expressed 0) ?_ adequate fromPremise ?_
    · rintro _ rfl
      exact ⟨_,rational,fun w a act => congrFun ((actIff w 15 a).mp act) 0⟩
    · intro v agree
      have matchEntry := agree false rfl
      change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
      split at matchEntry
      · rename_i mem
        exact Prod.ext mem.1.symm rfl
      · contradiction
  have yes := (p42 ground ConstitutiveAnswerTests.fit route (fun _ eq => eq)
    (prompt := (· = 12)) (image := false) rfl).1 (by intro eq; cases eq)
  refine ⟨route,yes.2,fun global => ?_,fun kind later => ?_⟩
  · have fixed := global.clear (by intro eq; cases eq) (true,2) (false,2)
      ((book.viewIff _ _ _).mpr (by rintro _ rfl; rfl))
    have impossible : query 0 (false,2) := Eq.mp fixed (.inr ⟨rfl,Nat.zero_le _⟩)
    exact Bool.false_ne_true (impossible.resolve_left (by decide)).1
  · apply Classical.byContradiction
    intro high
    have fixed := later.fixed ground high (true,1) (by rintro _ rfl; rfl)
    have impossible : query 1 observer.now := Eq.mpr fixed (.inr ⟨rfl,Nat.le_refl _⟩)
    exact Nat.not_succ_le_zero 0 (impossible.resolve_left (by decide)).2

end Consequence
end Ethica.Proofs.II.LocalKindsTests
