import Ethica.Proofs.JudgmentActs
import Ethica.Proofs.EncounterJudgment

namespace Ethica.Proofs.II.ModeIdentity
open I
variable {X A W S K : Type} {f : Frame X A W} {i : Ideas f}

/-- Translate the presented content, even at an incorrect entry.
The independent table of objects must stay fixed in this test. -/
def recode (r : Reading f) (b : EvidenceBook i S K) (s : S) (k : K) :=
  r.idea (i.object (b.idea s k))

/-- An exclusion survives recoding with exactly the same accessible
stock. This does not presuppose parallelism or either direction of A4. -/
theorem excludes (r : Reading f) (b : EvidenceBook i S K)
    (can : (K → Prop) → Prop) (q : S → Prop) (s : S) :
    b.excluded can q s ↔ ∃ stock, can stock ∧
      ∀ t, (∀ k, stock k → r.object (recode r b s k) = b.about t k) → ¬ q t := by
  simp only [recode,r.faithful,EvidenceBook.excluded,EvidenceBook.licenses]

/-- A prompt must track the content of the image. A prompt keyed
to the numerical name of a token need not be preserved. -/
theorem mistake (r : Reading f) (b : EvidenceBook i S K)
    (can : (K → Prop) → Prop) (prompt : X → Prop) (k : K) (q : S → Prop) (s : S) :
    b.mistaken can (fun y => prompt (i.object y)) k q s ↔
      prompt (r.object (recode r b s k)) ∧ ¬ q s ∧
      ∀ stock, can stock → ∃ t, (∀ j, stock j →
        r.object (recode r b s j) = b.about t j) ∧ q t := by
  rw [EvidenceBook.mistaken,EvidenceBook.assents,excludes r]
  simp only [recode,r.faithful]
  constructor
  · rintro ⟨⟨hit,none⟩,wrong⟩
    refine ⟨hit,wrong,fun stock use => Classical.byContradiction fun no => ?_⟩
    exact none ⟨stock,use,fun t h yes => no ⟨t,h,yes⟩⟩
  · rintro ⟨hit,wrong,openQ⟩
    refine ⟨⟨hit,?_⟩,wrong⟩
    rintro ⟨stock,use,refute⟩
    obtain ⟨t,h,yes⟩ := openQ stock use
    exact refute t h yes

/-- II.49. Antisymmetry is needed only inside the explanatory
component of the ideas under discussion. No comparison of causal
pasts and no converse of A4 is needed on this route. -/
theorem tokenByOrder (r : Reading f) (will : X → Prop) (topic : X → X) (sign : X → Bool)
    (order : ∀ v, will v → ∀ x, Involves f (r.idea (topic v)) x →
      Involves f x (r.idea (topic v)) → x = r.idea (topic v)) :
    ((∀ u v, will u → will v → topic u = topic v → sign u = sign v → u = v) ∧
      ∀ v, will v → ∃ u, will u ∧ topic u = topic v ∧ sign u = sign v ∧
        HumanEssence.Reciprocal f u (r.idea (topic v))) ↔
      ∀ v, will v → v = r.idea (topic v) := by
  constructor
  · rintro ⟨unique,answers⟩ v act
    obtain ⟨u,other,same,agrees,pair⟩ := answers v act
    exact (unique u v other act same agrees).symm.trans (order v act u pair.2.1 pair.2.2)
  · intro all
    refine ⟨fun u v left right same _ =>
      (all u left).trans ((congrArg r.idea same).trans (all v right).symm),?_⟩
    intro v act
    refine ⟨v,act,rfl,rfl,?_⟩
    rw [← all v act]
    exact ⟨fun _ => Iff.rfl,.self _,.self _⟩

end Ethica.Proofs.II.ModeIdentity
