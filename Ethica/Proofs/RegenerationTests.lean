import Ethica.Proofs.Regeneration
import Ethica.Proofs.IdeaPartTests

namespace Ethica.Proofs.II.RegenerationTests

open I PartII Regeneration IdeaPartTests

/-- Read the two contributors as supplies from the environment
at this stage of the body's renewal. -/
def outside (x : Nat) := x = 6 ∨ x = 7

theorem post : Postulate account ideas 2 outside := by
  intro req rule
  refine ⟨6,7,by decide,⟨Or.inl rfl,rfl,fun s => (by decide : 6 ≠ 0) (onlyRoot s)⟩,
    ⟨Or.inr rfl,rfl,fun s => (by decide : 7 ≠ 0) (onlyRoot s)⟩,
    assembly.needed req rule false,assembly.needed req rule true⟩

theorem loss : Interrupt account 2 outside (fun _ => ()) true :=
  ⟨false,rfl,fun _ _ _ _ h => (Bool.false_ne_true h).elim⟩

/-- Both suppliers switch together. One supplier's idea alone
settles existence in this model, yet displaying that idea alone
cannot explain the formation of the body's idea. -/
theorem correlated :
    ManyIdeas account ideas true 2 outside ∧ ¬ world.holds false 2 ∧
    (∀ v, world.holds v (ideas.idea 6) ↔ world.holds v (ideas.idea 7)) ∧
    (¬ IdeaParts.explains account ideas (ideas.idea 2) (· = ideas.idea 6)) ∧
    Knows (fun s t => world.holds s (ideas.idea 6) = world.holds t (ideas.idea 6))
      (fun v => world.holds v 2) true := by
  refine ⟨contributors foundation post (Or.inr rfl),?_,?_,?_,?_⟩
  · exact fun h => h.elim (by decide) Bool.false_ne_true
  · intro v
    change (6+10 = 0 ∨ v = true) ↔ (7+10 = 0 ∨ v = true)
    simp
  · apply insufficient post
    intro x y _ _ left right
    simpa only [ideas.faithful] using congrArg ideas.object (left.trans right.symm)
  · intro v eq
    have on : world.holds v (ideas.idea 6) := Eq.mp eq (Or.inr rfl)
    exact Or.inr (on.resolve_left (by decide))

/-- Keep the causal graph. Let 6 and 7 vary their activity
independently, remaining present throughout both variations. -/
theorem grounded : Ground paired where
  classification := foundation.classification
  cognition := foundation.cognition
  existing := ⟨(true,true),2,Or.inr ⟨rfl,rfl⟩,fun _ _ => Or.inr ⟨rfl,rfl⟩⟩
  reasons := ⟨controls.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := foundation.unity
  fixed := foundation.fixed
  abundant := foundation.abundant
  joint := foundation.joint
  endowed := foundation.endowed

theorem independentPost : Postulate controls pairIdeas 2 outside := by
  intro req rule
  exact ⟨6,7,by decide,⟨Or.inl rfl,rfl,fun s => (by decide : 6 ≠ 0) (onlyRoot s)⟩,
    ⟨Or.inr rfl,rfl,fun s => (by decide : 7 ≠ 0) (onlyRoot s)⟩,
    independent.needed req rule false,independent.needed req rule true⟩

def readOne (v : Bool × Bool) := v.1

theorem internalFixed : Regeneration.internal controls 2 outside readOne := by
  intro s t _ x inner act
  rcases act with ⟨zero,_⟩|⟨six,_⟩|⟨seven,_⟩
  · exact Or.inl ⟨zero,Or.inl (by decide)⟩
  · exact (inner (Or.inl six)).elim
  · exact (inner (Or.inr seven)).elim

theorem support : anyPair controls 2 outside readOne (true,true) := by
  intro x y hx hy ne
  refine ⟨_,independent.joint,?_⟩
  rintro z (bg|⟨j,rfl⟩)
  · exact Or.inr (Or.inr (fun _ _ => Or.inl ⟨bg,Or.inl (by decide)⟩))
  · unfold outside at hx hy
    cases j
    · change 6 = x ∨ 6 = y ∨ _
      omega
    · change 7 = x ∨ 7 = y ∨ _
      omega

theorem interruption : Interrupt controls 2 outside readOne (true,true) := by
  refine ⟨(true,false),rfl,?_⟩
  have single (x) (ox : outside x) (acts : controls.exerts (true,false) x 2) : x = 6 := by
    rcases acts with ⟨zero,_⟩|⟨six,_⟩|⟨_,bad⟩
    · unfold outside at ox
      omega
    · exact six
    · exact (Bool.false_ne_true bad).elim
  exact fun x y hx hy ax ay => (single x hx ax).trans (single y hy ay).symm

/-- Losing only one contribution defeats private knowledge. Its
loss can be traced to a different record at a causally prior idea.
The joint record of the other ideas suffices. -/
theorem outsideNeeded :
    let w := (true,true)
    (¬ Knows (fun s t => readOne s = readOne t) (fun v => paired.holds v 2) w) ∧
    (∃ v x, readOne w = readOne v ∧ ¬ paired.holds v 2 ∧ outside x ∧
      IdeaEvents.input controls w x 2 ∧ pairIdeas.idea x ≠ pairIdeas.idea 2 ∧
      IdeaEvents.contributes pairIdeas w x 2 ∧
      Regeneration.record controls pairIdeas 2 outside w (pairIdeas.idea x) ≠
      Regeneration.record controls pairIdeas 2 outside v (pairIdeas.idea x)) ∧
    Knows (fun s t => readOne s = readOne t ∧
      ∀ z, z ≠ pairIdeas.idea 2 → Regeneration.record controls pairIdeas 2 outside s z =
        Regeneration.record controls pairIdeas 2 outside t z) (fun v => paired.holds v 2) w := by
  intro w
  have live : paired.holds w 2 := Or.inr ⟨rfl,rfl⟩
  have lack := (interruptIff grounded independentPost live readOne support).mp interruption
  exact ⟨lack,(partialIff grounded pairIdeas internalFixed live).mp lack,
    fun v eq => Eq.mp (joint pairIdeas internalFixed w v eq.1 eq.2) live⟩

end Ethica.Proofs.II.RegenerationTests
