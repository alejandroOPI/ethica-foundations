import Ethica.Proofs.SharedKnowledge
import Ethica.Proofs.SharedEssence
import Ethica.Proofs.CommonFeaturesTests
import Ethica.Proofs.PresenceProfileTests

namespace Ethica.Proofs.II.SharedKnowledgeTests

open I CommonFeatures CommonFeaturesTests PartKnowledgeTests ResponseProfileTests
open Profiles ExternalPresence

theorem properPart : ¬ HumanEssence.Reciprocal frame 8 2 := by
  have shared : SharedEssence.shared frame (fun y => ∃ j, IdeaPartTests.parts j = y) 8 := by
    rintro _ ⟨j,rfl⟩
    exact ⟨sharedInput.2.1 j,by cases j <;> simp [frame,IdeaPartTests.parts]⟩
  exact bySeparation shared 2 (.inr ⟨Bool,account,IdeaPartTests.parts,⟨assembly⟩,false,false,rfl⟩)

/-- The same encounter admits an adequate reading of the feature at
a part of the other body and inadequate readings of both profiles. -/
theorem across :
    Perceived d account 2 0 4 3 visible ∧
    Settled ((observer false).view 32) (fun v => visible v 9) (d.date 0) ∧
    ¬ Settled ((observer false).view 32) external.profile (d.date 0) ∧
    ¬ Settled ((observer false).view 32) own.profile (d.date 0) := by
  have common : Common frame part allBodies visible :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have known := PresenceProfileTests.integrated.2.1
  obtain ⟨⟨e,read⟩,_,all⟩ := p38 (T := Bool) d ground production (evidence false)
    reg (by decide) PresenceProfileTests.test known rfl common
    (fun z joint => by rw [PresenceProfileTests.only z joint]; exact ⟨imprint,orSeparates⟩)
  have id := PresenceProfileTests.only e read.encounter.hit
  subst e
  exact ⟨read,all 4 known rfl 9 (.inr (.inr ⟨rfl,rfl⟩)),partialProfiles.2⟩

/-- Collapse all marks, even equal pairs. Within this region the
rule can nevertheless exercise only at one value of the property. -/
def flat : Response account 2 4 3 part shared Bool :=
  { jointMark with mix := fun _ _ => true,law := fun _ _ => rfl }

theorem localOnly :
    ¬ diagonal flat.mix ∧ ¬ Common frame part allBodies shared ∧
    Perceived d account 2 0 4 3 shared := by
  have active (w) (take : Joint account 2 4 3 w) : cohort w 2 ∧ cohort w 4 := by
    obtain ⟨_,_,b,c,acts⟩ := take
    exact ⟨⟨.inl rfl,acts _ b⟩,⟨.inr rfl,acts _ c⟩⟩
  have common : Common frame part cohort shared := by
    constructor
    · rintro w _ _ _ ⟨(rfl|rfl),_⟩ _ ⟨(rfl|rfl),_⟩ <;> rfl
    · rintro w _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  have key : uniqueAt flat (d.date 0) := by
    intro v joint _
    exact Eq.symm (show v.1 = true from (active v joint).1.2)
  exact ⟨fun yes => Bool.false_ne_true (@yes false true rfl),onlyRegional.2,
    (localKnowledge d ground production (evidence false) reg hit common active flat key).1⟩

def code (w : W) (x : Nat) := if shared w x then 1 else 0

def indicator : Response account 2 4 3 part code Bool where
  left := 6
  right := 9
  first := jointMark.first
  second := jointMark.second
  mix a b := decide (a+b = 2)
  mark _ := true
  law := by
    rintro w ⟨_,_,b,_,acts⟩
    have on : w.1 = true := acts _ b
    simp [code,shared,on]

/-- A light indicating a sum of two fails to distinguish the equal
pairs (0,0) and (2,2). When lit it uniquely identifies (1,1). -/
theorem lit :
    ¬ diagonal indicator.mix ∧ identifies indicator ∧ Perceived d account 2 0 4 3 code := by
  have active (w) (take : Joint account 2 4 3 w) : cohort w 2 ∧ cohort w 4 := by
    obtain ⟨_,_,b,c,acts⟩ := take
    exact ⟨⟨.inl rfl,acts _ b⟩,⟨.inr rfl,acts _ c⟩⟩
  have common : Common frame part cohort code := by
    constructor
    · rintro w _ _ _ ⟨(rfl|rfl),_⟩ _ ⟨(rfl|rfl),_⟩ <;> rfl
    · rintro w _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  have key : identifies indicator := by
    intro a b left right
    simp [indicator] at left right
    omega
  exact ⟨fun yes => (by decide : (0 : Nat) ≠ 2) (@yes 0 2 rfl),key,
    (p39 d ground production (evidence false) reg hit common active indicator key).1⟩

end Ethica.Proofs.II.SharedKnowledgeTests
