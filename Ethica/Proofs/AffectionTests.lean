import Ethica.Proofs.TruthTests

namespace Ethica.Proofs.II.AffectionTests

open I

/-- The same observed encounter in both readings. -/
def affected (b o e : Nat) := b = 1 ∧ o = 2 ∧ e = 4

def pair (b o g : Nat) := b = 1 ∧ o = 2 ∧ g = 3

def packed := Tests.world (fun x e => x = 3 ∧ e = 4)

/-- Naming the composite as a single cause does not give the contents
of its two members. Even indirect involvement fails. -/
theorem hiddenInputs :
    Ground packed ∧ affected 1 2 4 ∧
    (∀ b o e, affected b o e → ∃ g, pair b o g ∧ packed.cause g e) ∧
    IncludesNature packed 4 3 ∧ ¬ PhysicalAxiom packed affected ∧
    ¬ Content packed 4 (.inl 1) ∧ ¬ Content packed 4 (.inl 2) := by
  have closed {x y} (via : Involves packed x y) (ok : x = 0 ∨ x = 3 ∨ x = 4) :
      y = 0 ∨ y = 3 ∨ y = 4 := by
    induction via with
    | self => exact ok
    | via step _ ih =>
      apply ih
      exact step.elim Or.inl (fun input => Or.inr (Or.inl input.2.1))
  have fact : affected 1 2 4 := ⟨rfl,rfl,rfl⟩
  have g : Ground packed := Tests.soundWorld _
  refine ⟨g,fact,?_,natureOfCause g.cognition (Or.inr ⟨by decide,rfl,rfl⟩),?_,?_,?_⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact ⟨3,⟨rfl,rfl,rfl⟩,Or.inr ⟨by decide,rfl,rfl⟩⟩
  · intro law
    have edge := law _ _ _ fact 1 (Or.inl rfl)
    exact (by decide : ¬ (1 = 0 ∨ (4 ≠ 0 ∧ 1 = 3 ∧ 4 = 4))) edge
  · intro hit
    have := closed (x := 4) (y := 1) hit (Or.inr (Or.inr rfl))
    omega
  · intro hit
    have := closed (x := 4) (y := 2) hit (Or.inr (Or.inr rfl))
    omega

/-- Only sources 1 and 2 together supply the bodily inputs for event
4. Neither singleton would supply them. -/
def sufficient (s : Nat → Prop) := s 1 ∧ s 2

def contributes (x : Nat) :=
  ∃ s, sufficient s ∧ ¬ sufficient (fun y => s y ∧ y ≠ x)

def joint := Tests.world (fun x e => contributes x ∧ e = 4)

theorem jointInputs :
    Ground joint ∧ PhysicalAxiom joint affected ∧ affected 1 2 4 ∧
    sufficient (fun y => y = 1 ∨ y = 2) ∧ (∀ x, ¬ sufficient (· = x)) ∧
    IncludesNature joint 4 1 ∧ IncludesNature joint 4 2 := by
  have physical : PhysicalAxiom joint affected := by
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ x member
    refine Or.inr ⟨by decide,⟨fun _ => True,⟨trivial,trivial⟩,fun less => ?_⟩,rfl⟩
    exact member.elim (fun same => less.1.2 same.symm) (fun same => less.2.2 same.symm)
  have ground : Ground joint := Tests.soundWorld _
  have fact : affected 1 2 4 := ⟨rfl,rfl,rfl⟩
  have both := p16 ground.cognition physical fact
  exact ⟨ground,physical,fact,⟨Or.inl rfl,Or.inr rfl⟩,
    fun _ eq => (by decide : (1 : Nat) ≠ 2) (eq.1.trans eq.2.symm),
    both.1,both.2.1⟩

end Ethica.Proofs.II.AffectionTests
