import Ethica.Proofs.FullAccount

namespace Ethica.Proofs.II

open I FullAccount Referral EncounterJudgment

variable {X A W S K : Type} {f : Frame X A W} {i : Ideas f}
  (b : EvidenceBook i S K) (can : (K → Prop) → Prop) (s : S)

namespace FullAccount

/-- If some feature of the contents of one accessible stock
suffices for the claim to be false, the mistake cannot persist.
A different compatible case may be used for each stock. -/
def feature (claim : S → Prop) :=
  ∃ stock, can stock ∧ ∃ prop : S → Prop, prop s ∧
    (∀ t, b.agrees s t stock → prop t) ∧ ∀ t, prop t → ¬ claim t

theorem featureIff (ok : sound b can s) (claim : S → Prop) :
    feature b can s claim ↔ b.excluded can claim s := by
  rw [exclusionAt b can s ok]
  constructor
  · rintro ⟨stock,use,P,_,holds,no⟩
    exact ⟨stock,use,fun t same => no t (holds t same)⟩
  · rintro ⟨stock,use,rule⟩
    exact ⟨stock,use,(fun t => b.agrees s t stock),fun _ _ => rfl,fun _ => id,rule⟩

end FullAccount

/-- II.35. A real positive presentation is available. Its content
survives referral to the canonical account of the presented object.
No feature settled by an accessible collection forces the error.
What is absent is a decision on the very question affirmed. -/
theorem byPromptedJudgment (h : Ground f) (fit : Fit b can s) (prompt : X → Prop)
    (image : K) (q : S → Prop)
    (available : ∃ stock, can stock ∧ stock image)
    (mental : i.aspect (b.idea s image) = i.thought)
    (mode : ¬ Substance f (b.idea s image)) :
    let z := b.idea s image
    let x := b.about s image
    (∃ g, Root f g ∧ f.inside z g ∧ f.needs z g ∧ Agreement i z x ∧
      Exhibits i (i.idea x) z ∧ Agreement i (i.idea x) x ∧
      ¬ ForcesError i (fun y u => y = i.idea u) (Agreement i) z x) ∧
    (b.mistaken can prompt image q s ↔ prompt z ∧ ¬ q s ∧ ¬ decisive b can s q) ∧
    (b.mistaken can prompt image q s → ¬ feature b can s q ∧ b.missing can q s) := by
  have ok := consulted b can s h fit
  obtain ⟨stock,use,seen⟩ := available
  have eq : i.object (b.idea s image) = b.about s image := ok stock use image seen
  obtain ⟨g,rt,all⟩ := p33 h i fit.analysis
  obtain ⟨inside,need,same,exhibits⟩ := all _ mental mode
  rw [eq] at same
  refine ⟨⟨g,rt,inside,need,same,exhibits _ (.inl eq)⟩,
    mistakeAt b can s ok prompt image q,?_⟩
  intro err
  refine ⟨fun feat => err.1.2 ((featureIff b can s ok q).mp feat),?_⟩
  intro group allowed
  apply Classical.byContradiction
  intro none
  exact err.1.2 ((exclusionAt b can s ok q).mpr
    ⟨group,allowed,fun t agree yes => none ⟨t,agree,yes⟩⟩)

end Ethica.Proofs.II
