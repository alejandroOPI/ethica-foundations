import Ethica.Proofs.EssentialKnowledge
import Ethica.Proofs.CertaintyTests
import Ethica.Proofs.SharedKnowledgeTests

namespace Ethica.Proofs.II.EssentialKnowledgeTests

open I EssentialKnowledge Profiles

section Time
open DurationKnowledgeTests
open CertaintyTests (explanation passage)

/-- The same idea has a date at birth in both lives. The ground,
the attribute explaining this mode, and the conceptual order are
the same. Only one life continues through the next date. -/
theorem differentEnds :
    Singular dates explanation 0 4 (true,0) 0 ∧
    Singular dates explanation 0 4 (true,1) 0 ∧
    ¬ dates.dated (ideas.idea 4) (true,0) 1 ∧ dates.dated (ideas.idea 4) (true,1) 1 ∧
    ¬ Settled (fun _ : Bool × Nat => graph ideas (ideas.idea 4))
      (fun v => dates.dated (ideas.idea 4) v 1) (true,0) := by
  obtain ⟨g,rt,_,_,_,_,all⟩ := p45 ground powers ideas
  have zero := Witness.only rt.1.1.1
  subst g
  have atBirth (n) := all dates explanation passage 4 (true,n) 0
    (fun sub => (by decide : (4 : Nat) ≠ 0) (Witness.only sub)) (.inr ⟨rfl,Nat.zero_le _⟩)
  have gone : ¬ dates.dated (ideas.idea 4) (true,0) 1 := by
    intro yes
    exact (by decide : ¬ 1 ≤ 0) ((((atBirth 0).dates _ _).mp yes).resolve_left (by decide)).2
  have stays := dates.complete 4 (true,1) 1 (.inr ⟨rfl,Nat.le_refl 1⟩)
  exact ⟨atBirth 0,atBirth 1,gone,stays,fun known => gone (Eq.mpr (known (true,1) rfl) stays)⟩

/-- Every place in this actual regress has a singular producer and
a common source. This holds on every day the original body lasts. -/
theorem throughout :
    ∀ n t : Nat, t ≤ n → ∃ chain : Nat → Nat, chain 0 = 4 ∧ ∀ j,
      chain (j+1) = chain j + 1 ∧ Singular dates explanation 0 (chain j) (true,n) t := by
  have finite : ModeWithGap clock 4 := ⟨fun sub => (by decide : (4 : Nat) ≠ 0) (Witness.only sub),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
  obtain ⟨g,rt,_,atDate⟩ := scholium ground powers ideas dates explanation passage laws live finite
  have zero := Witness.only rt.1.1.1
  subst g
  intro n t le
  obtain ⟨chain,start,all⟩ := atDate (true,n) t (.inr ⟨rfl,le⟩)
  exact ⟨chain,start,fun j => ⟨(all j).1.2.2.1.2,(all j).2⟩⟩

/-- The mode of extension requires the key for extension.
That the same source possesses thought does not mean that
forming this mode requires the separate key for thought. -/
theorem otherAttribute :
    Singular dates explanation 0 4 (true,0) 0 ∧
    profile ideas (ideas.idea 4) 0 ideas.thought ∧
    Requires CertaintyTests.basis 4 (key CertaintyTests.basis ideas.extension) ∧
    ¬ Requires CertaintyTests.basis 4 (key CertaintyTests.basis ideas.thought) := by
  have actual := differentEnds.1
  refine ⟨actual,actual.all _,fun _ form => form,?_⟩
  intro needs
  have eq := needs (· = key CertaintyTests.basis ideas.extension) rfl
  exact ideas.distinct (Sum.inl.inj eq)

end Time

section Contact
open PartKnowledgeTests ResponseProfileTests CommonFeatures
open CommonFeaturesTests (part)

/-- The II.38 perception includes the profile at a part even
while the two individual response profiles remain unsettled. -/
theorem contact :
    Perceived d account 2 0 4 3 (feature ideas) ∧
    Settled ((observer false).view 32) (fun v => feature ideas v 9) (d.date 0) ∧
    ¬ Settled ((observer false).view 32) external.profile (d.date 0) ∧
    ¬ Settled ((observer false).view 32) own.profile (d.date 0) := by
  have known := PresenceProfileTests.integrated.2.1
  obtain ⟨⟨e,view⟩,_,all⟩ := atContact d ground production (evidence false) reg
    (by decide) PresenceProfileTests.test known rfl part
  have eq := PresenceProfileTests.only e view.encounter.hit
  subst e
  exact ⟨view,all 4 known rfl 9 (.inr (.inr ⟨rfl,rfl⟩)),SharedKnowledgeTests.across.2.2⟩

end Contact

section Names

/-- Change the name of the ground and keep the presented object
and its immediate requirements fixed. At either interpretation
only the two candidate rows can differ. -/
def model (k other : Nat) : Frame Nat Nat Bool where
  inside x s := x = s ∨ s = k
  needs x y := y = k ∨ y = x ∨ (x ≠ k ∧ x ≠ other)
  cause y x := y = k ∨ y = x ∨ (x ≠ k ∧ x ≠ other)
  common _ _ := True
  holds w x := x = k ∨ w = true
  has x a := x = k ∨ x = a
  limitedBy _ _ := False

theorem sole (k other : Nat) : Substance (model k other) k :=
  ⟨.inl rfl,fun _ edge => edge.elim id (fun bad => bad.elim id (fun neq => (neq.1 rfl).elim))⟩

theorem unique {x k other : Nat} (sub : Substance (model k other) x) : x = k :=
  (sub.2 k (.inl rfl)).symm

theorem laws (k other : Nat) : Ground (model k other) where
  classification x := by
    by_cases eq : x = k
    · exact .inl (eq.symm ▸ sole k other)
    · exact .inr ⟨k,sole k other,eq,.inr rfl,.inl rfl⟩
  cognition _ _ := id
  existing := ⟨true,k,.inl rfl,fun _ _ => .inr rfl⟩
  reasons := ⟨(sourceAccount (model k other) k (fun w _ => w = true)
    (fun _ => .inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := fun _ _ sx sy ne => (ne ((unique sx).trans (unique sy).symm)).elim
  unity := by
    intro x y sx sy _
    rw [unique sx,unique sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [unique sx,unique sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨k,sole k other,.inl rfl,.inl rfl⟩
  endowed := fun _ sub => ⟨k,.inl (unique sub)⟩

def acts (k other : Nat) : Production (model k other) where
  express x a := x = a
  articulate x _ _ _ := ⟨x,rfl⟩
  efficacy _ _ _ sub _ _ := .inl (unique sub)

def presentation (k other : Nat) : Ideas (model k other) where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+3
  object y := y-3
  faithful := by intro x; omega
  aspect y := if 3 ≤ y then 0 else 1
  thinking := by intro x; simp [show 3 ≤ x+3 by omega]

def first (b : Bool) (z : Nat) :=
  IdeaOrder (model b.toNat (!b).toNat) (presentation b.toNat (!b).toNat) ((presentation b.toNat (!b).toNat).idea z) 5

def content (b : Bool) := profile (presentation b.toNat (!b).toNat) 5

theorem contrast : first false = first true ∧ content false ≠ content true := by
  constructor
  · funext z
    exact propext (iff_of_true (.inr (.inr (by decide))) (.inr (.inr (by decide))))
  · intro same
    have has : content false 0 0 := ⟨.inl rfl,(sole 0 1).2,.inl rfl⟩
    rw [same] at has
    exact (by decide : (1 : Nat) ≠ 0) (has.2.1 1 (.inl rfl))

/-- Merely presenting the same name or even its complete first
row fails. Two successive levels recover the varying source. -/
theorem twoLevels :
    ¬ PartII.Determines first content ∧
    PartII.Determines (fun b : Bool => graph (presentation b.toNat (!b).toNat) 5) content ∧
    ∀ b, recover (graph (presentation b.toNat (!b).toNat) 5) = content b := by
  obtain ⟨j,signal,reality,_,clear,_⟩ := across (frames := fun b : Bool => model b.toNat (!b).toNat)
    (fun b => laws b.toNat (!b).toNat) (fun b => acts b.toNat (!b).toNat) (fun b => presentation b.toNat (!b).toNat) (fun _ => 5)
  unfold Adequate at clear
  rw [signal,reality] at clear
  exact ⟨fun enough => contrast.2 (enough false true contrast.1),clear,
    fun b => recovered (laws _ _) (acts _ _) (presentation b.toNat (!b).toNat) 5⟩

end Names

end Ethica.Proofs.II.EssentialKnowledgeTests
