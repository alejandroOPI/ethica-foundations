import Ethica.Proofs.MissingPremises
import Ethica.Proofs.ResponseProfileTests

namespace Ethica.Proofs.II.MissingPremiseTests

open I PartII Profiles IdeaParts PartKnowledgeTests ResponseProfileTests

theorem confused :
    Confused ideas external IdeaPartTests.parts individual ((observer false).view 32)
      signal (d.date 0) false 3 :=
  byMissingProfiles d ground production (evidence false) reg hit now assembly.toFormation
    (fun j => (childBuild j).toFormation) replacement limited external testedExternal varyExternal
    localExternal (fun _ eq => by simpa [observer,signal] using eq)

/-- The registered sensation presents just the idea of event 3
while the body is active. Reflection presents an idea of that idea. -/
def sensation (v : W) (z : Nat) := signal v = true ∧ z = ideas.idea 3

def reflected (n : Nat) (v : W) := repeatForm ideas (sensation v) n

theorem form (n : Nat) (v : W) :
    reflected n (d.date 0) = reflected n v ↔ signal (d.date 0) = signal v := by
  rw [reflected,reflected,sameForm]
  constructor
  · intro eq
    have member : sensation (d.date 0) 33 := ⟨rfl,rfl⟩
    rw [eq] at member
    exact member.1.symm
  · intro eq
    funext z
    simp only [sensation,eq]

theorem second :
    reflected 1 (d.date 0) 63 ∧ ¬ Settled (reflected 1) (ideasOf ideas own) (d.date 0) :=
  ⟨⟨33,⟨rfl,rfl⟩,rfl⟩,(byRepeatedProfiles d ground production (evidence false) reg hit own testedOwn
    varyOwn localOwn (form 1)).2.2.2.2.2⟩

theorem fallible (n : Nat) (read : (Nat → Prop) → Bool → Nat) :
    ∃ v k, reflected n (d.date 0) = reflected n v ∧
      read (reflected n v) k ≠ ideasOf ideas own v k :=
  disagreement ((byRepeatedProfiles d ground production (evidence false) reg hit own testedOwn
    varyOwn localOwn (form n)).2.2.2.2.2) read

/-- The same sensation remains insufficient if the full observer is
given an additional reading, even though this richer view succeeds. -/
theorem richer :
    ¬ Settled (reflected 1) (ideasOf ideas own) (d.date 0) ∧
    Settled ((observer true).view 32) (ideasOf ideas own) (d.date 0) ∧
    Settled ((observer true).view 32) external.profile (d.date 0) := by
  have full (v : W) (eq : (observer true).view 32 (d.date 0) = (observer true).view 32 v) :
      d.date 0 = v := by simp [observer] at eq; exact Prod.ext eq.1 eq.2
  exact ⟨second.2,fun v eq => congrArg _ (full v eq),fun v eq => congrArg _ (full v eq)⟩

end Ethica.Proofs.II.MissingPremiseTests
