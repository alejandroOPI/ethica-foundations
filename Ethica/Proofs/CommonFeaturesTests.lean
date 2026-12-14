import Ethica.Proofs.CommonFeatures
import Ethica.Proofs.ResponseProfileTests
import Ethica.Proofs.ImageTrials

namespace Ethica.Proofs.II.CommonFeaturesTests

open I Profiles CommonFeatures HumanEssence

section Composite
open PartKnowledgeTests ResponseProfileTests

/-- II.D2's existence clause alone admits 8 as the essence of 2.
Both pieces 6 and 7 require it, but neither requires the whole. -/
theorem sharedInput :
    Constitutes frame 8 2 ∧ (∀ j, Involves frame (IdeaPartTests.parts j) 8) ∧
    ¬ Reciprocal frame 8 2 := by
  have shared (j) : Involves frame (IdeaPartTests.parts j) 8 := by
    apply Involves.via (y := 8) _ (.self _)
    cases j <;> simp [frame,causes,IdeaPartTests.world,IdeaPartTests.extra,IdeaPartTests.parts]
  exact ⟨fun _ => by simp [frame],shared,notEssence assembly false (shared false)⟩

def part (b y : Nat) := (b = 2 ∧ y = 6) ∨ (b = 4 ∧ y = 9)

theorem actualParts : frame.cause 6 2 ∧ frame.cause 9 4 :=
  ⟨assembly.cause false,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

def allBodies (_ : W) (x : Nat) := ideas.aspect x = ideas.extension

def visible (w : W) (_ : Nat) := w.1

theorem orSeparates : diagonal (fun a b : Bool => a || b) := by
  apply conservative
  intro a b
  cases a <;> cases b <;> decide

def imprint : Response account 2 4 3 part visible Bool where
  left := 6
  right := 9
  first := .inr (.inl ⟨rfl,rfl⟩)
  second := .inr (.inr ⟨rfl,rfl⟩)
  mix a b := a || b
  mark z := decide (z = 3)
  law := by
    rintro w ⟨_,_,b,_,acts⟩
    have on : w.1 = true := acts _ b
    simp [visible,on]

/-- The same first view settles this property, while both complete
response profiles from II.25 and II.27 remain undetermined. -/
theorem partialProfiles :
    Perceived d account 2 0 4 3 visible ∧
    ¬ Settled ((observer false).view 32) external.profile (d.date 0) ∧
    ¬ Settled ((observer false).view 32) own.profile (d.date 0) := by
  have common : Common frame part allBodies visible :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have limited (v : W) (same : signal (d.date 0) = signal v) :
      (observer false).view 32 (d.date 0) = (observer false).view 32 v :=
    congrArg (fun b => (b,false)) same
  exact ⟨universal d ground production (evidence false) reg hit rfl common imprint orSeparates,
    fun clear => externalResult.2.incomplete (clear.refine limited),
    fun clear => ownResult.2.incomplete (clear.refine limited)⟩

/-- Membership depends on an actual contribution. These two
participants and their sampled inputs agree, unlike body 1. -/
def cohort (w : W) (z : Nat) := (z = 2 ∨ z = 4) ∧ account.exerts w z 3

def shared (w : W) (z : Nat) :=
  if z = 2 ∨ z = 4 ∨ z = 6 ∨ z = 9 then w.1 else false

def jointMark : Response account 2 4 3 part shared Bool :=
  { imprint with
    law := by
      rintro w ⟨_,_,b,_,acts⟩
      have on : w.1 = true := acts _ b
      change true = (w.1 || w.1)
      rw [on]; rfl }

theorem onlyRegional :
    Perceived d account 2 0 4 3 shared ∧ ¬ Common frame part allBodies shared := by
  have common : Common frame part cohort shared := by
    constructor
    · rintro w _ _ _ ⟨(rfl|rfl),_⟩ _ ⟨(rfl|rfl),_⟩ <;> rfl
    · rintro w _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  have active (w) (take : Joint account 2 4 3 w) : cohort w 2 ∧ cohort w 4 := by
    obtain ⟨_,_,b,c,acts⟩ := take
    exact ⟨⟨.inl rfl,acts _ b⟩,⟨.inr rfl,acts _ c⟩⟩
  exact ⟨regional d ground production (evidence false) reg hit common active jointMark orSeparates,
    fun all => Bool.false_ne_true (all.across (d.date 0) 1 2 (.inr rfl) rfl (.inr rfl) rfl)⟩

def latent (w : W) (_ : Nat) := w.2

def erased : Response account 2 4 3 part latent Bool :=
  { imprint with mix := fun _ _ => true, law := fun _ _ => rfl }

/-- II.16 and commonality hold. The same observed mark masks a
change in every bearer's value, even with the same joint exercise. -/
theorem hiddenCommon :
    Common frame part allBodies latent ∧
    ExternalPresence.Origin d account 2 0 4 3 ∧ Joint account 2 4 3 (true,false) ∧
    ¬ diagonal erased.mix ∧
    ¬ Settled ((observer false).view 32) (fun w => latent w 2) (d.date 0) := by
  obtain ⟨_,_,req,law,b,c,_⟩ := hit
  exact ⟨⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
    ExternalPresence.origin d ground reg hit,⟨req,law,b,c,fun _ _ => rfl⟩,
    fun inj => Bool.false_ne_true (@inj false true rfl),
    fun clear => Bool.false_ne_true (clear (true,false) rfl).symm⟩

def group (w : W) (y : Nat) := y = 2 ∨ (y = 4 ∧ w.2 = true)

def changing (w : W) (y : Nat) := if y = 2 ∨ y = 6 then w.2 else true

def masked : Response account 2 4 3 part changing Bool :=
  { imprint with law := by intro w _; change true = (w.2 || true); simp }

theorem relative : Common frame part group changing := by
  constructor
  · rintro w _ _ _ (rfl|⟨rfl,on⟩) _ (rfl|⟨rfl,on'⟩) <;> simp_all [changing]
  · rintro w _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

/-- With a separating diagonal, agreement only in the actual
encounter still fails. The other body leaves the relevant group
and its unchanged contribution masks the change in the human. -/
theorem leavesGroup :
    Common frame part group changing ∧ diagonal masked.mix ∧
    group (d.date 0) 2 ∧ group (d.date 0) 4 ∧
    Joint account 2 4 3 (true,false) ∧ ¬ group (true,false) 4 ∧
    ¬ Settled ((observer false).view 32) (fun w => changing w 2) (d.date 0) := by
  obtain ⟨_,_,req,law,b,c,_⟩ := hit
  exact ⟨relative,orSeparates,.inl rfl,.inr ⟨rfl,rfl⟩,⟨req,law,b,c,fun _ _ => rfl⟩,
    by simp [group],fun clear => Bool.false_ne_true (clear (true,false) rfl).symm⟩

end Composite

section ChangingWorlds
open DispositionTests ImageTrials BodilyDispositions

/-- The second environmental setting is shared by all bodies at
each instant. Its value is written in the parity of the output. -/
def settingBit (w : Option Trial) (_ : Nat) := (w.getD (false,false)).2

def parity (e : Nat) := decide (e % 2 = 1)

def record (e : Nat) (lo : 6 ≤ e) (hi : e ≤ 9) :
    Response account 3 1 e Eq settingBit Bool where
  left := 3
  right := 1
  first := .inl rfl
  second := .inl rfl
  mix a b := a || b
  mark := parity
  law := by
    rintro w ⟨req,rule,_,_,active⟩
    have live := account.sufficient e req rule w active
    obtain ⟨⟨b,c⟩,rfl,here⟩ := live.resolve_left (by omega)
    rw [show settingBit (some (b,c)) 3 = c from rfl,show settingBit (some (b,c)) 1 = c from rfl]
    have small := Nat.mod_eq_of_lt (show e < 20 by omega)
    cases b <;> cases c <;> simp [parity,state,internal,output,small] at * <;> omega

theorem readSetting (n e : Nat) (which : e = if n = 0 then 6 else 9) :
    Perceived d account 3 n 1 e settingBit := by
  have event := (eventIff n e).mpr which
  have pr := (profileIff (setting n) 3 e).mpr
    (event.resolve_left (fun bad => (by decide : (3 : Nat) ≠ 1) bad.1))
  obtain ⟨_,_,req,law,b,c,acts⟩ := pr
  have hit : contact d.event account d.date n 3 1 e :=
    ⟨event,by decide,req,law,b,c,acts⟩
  have common : Common frame Eq (fun _ x => ideas.aspect x = ideas.extension) settingBit :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  exact atObject d ground rfl rfl reg hit common (fun _ _ => ⟨rfl,rfl⟩)
    (record e (by split at which <;> omega) (by split at which <;> omega)) orSeparates

/-- The same two live participants exercise different rules. This
property is not a constant over histories, even of this pair. -/
theorem differentValues :
    Perceived d account 3 0 1 6 settingBit ∧ Perceived d account 3 1 1 9 settingBit ∧
    settingBit (d.date 0) 3 ≠ settingBit (d.date 1) 3 :=
  ⟨readSetting 0 6 rfl,readSetting 1 9 rfl,Bool.false_ne_true⟩

end ChangingWorlds

end Ethica.Proofs.II.CommonFeaturesTests
