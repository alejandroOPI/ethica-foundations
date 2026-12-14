import Ethica.Proofs.BodyVariation
import Ethica.Proofs.PerceptionGapTests
import Ethica.Proofs.BodyIdentificationTests

namespace Ethica.Proofs.II.VariationTest

open I IdeaEvents BodyVariation

namespace Joint

open IdeaEventTests PerceptionGapTests

def bodies (x : Nat) := x = 1 ∨ x = 3

/-- Two inputs to a single joint occurrence. -/
def affection (x e : Nat) := bodies x ∧ e = 2

theorem independent : switchable frame bodies := by
  rintro x (rfl|rfl) w b
  · refine ⟨(b,w.2),by simp [frame,on],?_⟩
    rintro y (rfl|rfl) ne
    · exact (ne rfl).elim
    · simp [frame,on]
  · refine ⟨(w.1,b),by simp [frame,on],?_⟩
    rintro y (rfl|rfl) ne
    · simp [frame,on]
    · exact (ne rfl).elim

theorem inputsRequired : required ideas reasons affection := by
  rintro x _ ⟨member,rfl⟩
  refine ⟨exactDates _,?_⟩
  rintro req rfl
  exact Or.inl ⟨rfl,member⟩

theorem limited : localView (listener false) bodies := by
  intro w v same
  have eq := same 1 (Or.inl rfl) rfl
  simp [frame,on] at eq
  simp [listener,ideas,eq]

/-- At the actual trial, 3 is present, acts and contributes to 2.
Although this event really occurs, it can be withdrawn without
changing the first act's information. -/
theorem omitted :
    ¬ (listener false).object 3 ∧ affection 3 2 ∧
    input reasons both 3 2 ∧ frame.holds both (ideas.idea 2) ∧
    (∃ v, (listener false).view 5 both = (listener false).view 5 v ∧
      ¬ frame.holds v 3 ∧ ¬ frame.holds v (ideas.idea 2)) ∧
    ¬ (listener false).sees (ideas.idea 2) := by
  have absent : ¬ (listener false).object 3 := (by decide : 3 ≠ 1)
  have hit : affection 3 2 := ⟨Or.inr rfl,rfl⟩
  obtain ⟨v,same,off,gone⟩ :=
    withdraw (listener false) independent limited inputsRequired (Or.inr rfl) absent
  exact ⟨absent,hit,joint.2.1,actual.2.2.2.1,⟨v,same,off,gone 2 hit⟩,
    fun seen => absent (recover _ independent limited inputsRequired (Or.inr rfl) ⟨2,hit,seen⟩)⟩

/-- Keep independent inputs but let the observer also read the
external coordinate. The affection becomes visible. -/
theorem extraInformation :
    ¬ (listener true).object 3 ∧ (listener true).sees (ideas.idea 2) ∧
    ¬ localView (listener true) bodies := by
  have missing : ¬ (listener true).object 3 := (by decide : 3 ≠ 1)
  exact ⟨missing,registered.2.2,fun locality =>
    missing (recover _ independent locality inputsRequired (Or.inr rfl)
      ⟨2,⟨Or.inr rfl,rfl⟩,registered.2.2⟩)⟩

/-- Independent of the choice of object set: a local observer
who sees this joint event must count both inputs as objects. -/
theorem seesBoth {V : Type} (o : Observer ideas V) (locality : localView o bodies)
    (felt : o.sees (ideas.idea 2)) : o.object 1 ∧ o.object 3 :=
  ⟨recover o independent locality inputsRequired (Or.inl rfl)
    ⟨2,⟨Or.inl rfl,rfl⟩,felt⟩,
   recover o independent locality inputsRequired (Or.inr rfl)
    ⟨2,⟨Or.inr rfl,rfl⟩,felt⟩⟩

/-- Both coordinates now belong to the mind's object set. -/
def pair : Observer ideas Trial := { listener true with
  object := bodies
  includes := Or.inl rfl }

theorem recovered :
    Registration pair reasons affection ∧
    (∀ x, bodies x → ∃ e, affection x e ∧ pair.sees (ideas.idea e)) ∧
    ∀ x, bodies x → pair.object x := by
  have locality : localView pair bodies := by
    intro w v agree
    have one := agree 1 (Or.inl rfl) (Or.inl rfl)
    have three := agree 3 (Or.inr rfl) (Or.inr rfl)
    simp [frame,on] at one three
    simp [pair,listener,ideas,one,three]
  have reg : Registration pair reasons affection := by
    constructor
    · exact fun _ e _ _ => exactDates e
    · rintro x e _ ⟨(rfl|rfl),rfl⟩
      · exact joint.1
      · exact joint.2.1
    · intro _ _ _ _ _ active v same
      have eq : both = v := same
      exact eq ▸ active
  have felt (x) (member : bodies x) : ∃ e, affection x e ∧ pair.sees (ideas.idea e) :=
    ⟨2,⟨member,rfl⟩,II.p12 pair ground reg x member 2 ⟨member,rfl⟩⟩
  exact ⟨reg,felt,fun x member => recover _ independent locality inputsRequired member (felt x member)⟩

end Joint

namespace Correlated

open OtherObjectTests BodyIdentificationTests

theorem inputsRequired :
    required (ideas false) (account false) (occurs false) := by
  intro x e hit
  have pos : e ≠ 0 := by
    rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega
  refine ⟨?_,fun req rule => (rule x).mpr ⟨Or.inr hit,?_⟩⟩
  · intro v
    change (e+10 = 0 ∨ v = true) ↔ (e = 0 ∨ v = true)
    simp [pos]
  · rcases hit with ⟨(eq|eq),yes⟩|⟨eq,_,yes⟩ <;> omega

theorem ownView : localView correlated candidates := by
  intro w v same
  have eq := same 4 (Or.inr rfl) rfl
  change (4 = 0 ∨ w = true) ↔ (4 = 0 ∨ v = true) at eq
  change w = v
  simpa using eq

/-- Unlike the extra-information case, the observer reads only
its own state. The law tying both coordinates together suffices
to defeat withdrawal of the omitted body. -/
theorem tied :
    localView correlated candidates ∧
    (∀ v, (world false).holds v 2 ↔ (world false).holds v 4) ∧
    ¬ correlated.object 2 ∧ occurs false 2 3 ∧ correlated.sees ((ideas false).idea 3) ∧
    ¬ switchable (world false) candidates := by
  obtain ⟨_,_,missing,hit,seen,fail⟩ := feltWithoutMembership
  exact ⟨ownView,fun v => by simp [world,Witness.frame],missing,hit,seen,
    fun free => fail (vary correlated free ownView inputsRequired (Or.inl rfl))⟩

end Correlated
end Ethica.Proofs.II.VariationTest
