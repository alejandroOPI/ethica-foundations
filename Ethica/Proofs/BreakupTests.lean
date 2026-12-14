import Ethica.Proofs.Breakup
import Ethica.Proofs.Witness
import Ethica.Proofs.Independence

namespace Ethica.Proofs.I.BreakupTests

open FiniteParts Witness

def pair (x : Nat) := x = 1 ∨ x = 2

/-- Two effects both arise from the whole and fall under its
attributes. They occur together, and the whole persists. Removing
the exhaustion clause therefore changes the result of I.12. -/
theorem twoModes :
    Ground frame ∧ Divine frame 0 ∧ Pieces frame 0 pair true ∧
    (∀ a x, pair x → UnderAttribute frame x a ∧ frame.cause 0 x) ∧
    (∀ x, pair x → ModeOf frame x 0) ∧
    frame.holds true 0 ∧ ¬ FromPieces frame pair ∧ ¬ Exhausts frame 0 pair true ∧
    (∀ a, ¬ DivisibleUnder frame 0 a) := by
  have cut : Pieces frame 0 pair true :=
    ⟨⟨1,2,Or.inl rfl,Or.inr rfl,by decide⟩,
      fun x member => ⟨by unfold pair at member; omega,Or.inr rfl⟩⟩
  obtain ⟨r⟩ := ground.reasons
  obtain ⟨live,all⟩ := (p13 frame ground.classification ground.cognition ground.existing r
    ground.distinction ground.unity ground.fixed ground.abundant ground.joint ground.endowed).2 0 divine
  obtain ⟨modes,no,loss⟩ := all _ _ cut
  refine ⟨ground,divine,cut,?_,modes,live true,no,loss,?_⟩
  · exact fun a x member =>
      ⟨⟨0,.via (modes x member).2.2.2 (.self _),sub,divine.2.1 a⟩,Or.inl rfl⟩
  · exact fun a => p12 frame ground.classification ground.cognition r ground.distinction
      ground.unity ground.fixed sub ⟨true,live true⟩ a (divine.2.1 a)

def regions : Regions frame Unit where
  atPoint x a _ := frame.has x a
  expresses _ _ := ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩

def allModes (x : Nat) := x ≠ 0

/-- One point per attribute and one distinct mode per point.
This is an exact disjoint partition even though no piece supplies
its own substantial bearer. -/
theorem exactCover :
    Partition regions 0 allModes ∧
    (∀ x, allModes x → frame.holds true x) ∧
    (∀ x, allModes x → Involves frame x 0) ∧
    frame.holds true 0 ∧ ¬ FromPieces frame allModes ∧
    ∀ x, allModes x → ∃ t, ¬ allModes t ∧ ModeOf frame x t := by
  have cover : Partition regions 0 allModes := by
    refine ⟨⟨1,2,Nat.one_ne_zero,Nat.succ_ne_zero _,by decide⟩,?_,?_,?_⟩
    · rintro (_|x) h
      · exact (h rfl).elim
      · exact ⟨x,Or.inr rfl⟩
    · exact fun a _ => ⟨fun _ => ⟨a+1,Nat.succ_ne_zero _,Or.inr rfl⟩,fun _ => Or.inl rfl⟩
    · intro x y hx hy a k left right
      change x = 0 ∨ x = a+1 at left
      change y = 0 ∨ y = a+1 at right
      exact (left.resolve_left hx).trans (right.resolve_left hy).symm
  have all (x) (_ : allModes x) : frame.holds true x := Or.inr rfl
  obtain ⟨r⟩ := ground.reasons
  refine ⟨cover,all,?_,Breakup.outside ground.classification ground.cognition r
    ground.distinction ground.unity ground.fixed sub ⟨true,Or.inl rfl⟩ cover all⟩
  exact Breakup.returns ground.distinction ground.unity ground.fixed sub (divine.2.1 0)
    (fun x _ => ⟨0,.via (Or.inl rfl) (.self _),sub,divine.2.1 0⟩)

/-- Drop the link to the alleged whole instead. Two unrelated
substances on the islands would qualify as a division of a third.
The presentation model tests the same islands for individual
and joint omission of conceptual aids. -/
theorem unrelated :
    let f := Models.islands
    Substance f 0 ∧ Necessary f 0 ∧ Pieces f 0 pair true ∧
    (∀ x, pair x → Substance f x ∧ ¬ LinkedPart f 0 0 x) ∧
    FromPieces f pair ∧ Exhausts f 0 pair true ∧ ¬ DivisibleUnder f 0 0 := by
  intro f
  obtain ⟨laws,disc,unity,fixed,_⟩ := Models.withoutPairwise
  let r : Reasons f := ⟨fun _ => True,fun _ _ _ => Or.inl trivial,fun _ ⟨_,no⟩ _ => no trivial⟩
  have sx (x) : Substance f x := Models.sub _ _ _
  have proper (x) (member : pair x) : x ≠ 0 := by unfold pair at member; omega
  have fromPair := (fromPiecesIff f laws.1 pair).mpr ⟨1,Or.inl rfl,sx 1⟩
  refine ⟨sx 0,fun _ => trivial,⟨⟨1,2,Or.inl rfl,Or.inr rfl,by decide⟩,
    fun x member => ⟨proper x member,trivial⟩⟩,?_,fromPair,
    (exhaustionIff f laws.1 0 pair true).mpr (fun _ => fromPair),
    p12 f laws.1 laws.2.1 r.substances disc.substances unity fixed (sx 0) ⟨true,trivial⟩ 0 rfl⟩
  exact fun x member => ⟨sx x,(substantialPiece f laws.2.1 r.substances disc.substances unity fixed
    (sx 0) (a := 0) rfl (sx x) (proper x member) ⟨true,trivial⟩).2.2.2.2⟩

end Ethica.Proofs.I.BreakupTests
