import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.AnswerOrder
namespace Ethica.Proofs.II
open I PartII AnswerOrder
variable {X A W Act K D : Type} {f : Frame X A W}

/-- In I.A4 the consequence depends conceptually on its cause.
Here the converse requires a direct edge. -/
def MutualA4 (f : Frame X A W) :=
  ∀ x y, f.cause x y ↔ f.needs y x

theorem MutualA4.forward (law : MutualA4 f) : A4 f :=
  fun x y => (law x y).mp

theorem MutualA4.paths (law : MutualA4 f) : CausalReading f :=
  fun x y need => .edge ((law x y).mpr need)

/-- Both encodings of attributes have exactly the same obstruction
for content parallelism under one-way A4. -/
theorem contentIff (a4 : A4 f) (i : Ideas f) :
    (∀ x y, Path f.cause x y ↔ Path (IdeaOrder f i) (i.idea x) (i.idea y)) ↔
      CausalReading f :=
  (parallelCost a4 i).trans fullAnalysis

theorem MutualA4.contents (law : MutualA4 f) (r : ModeIdentity.Reading f) :
    (∀ x y, f.cause x y ↔ ModeIdentity.order r (r.idea x) (r.idea y)) ∧
    ModeIdentity.Parallel r ∧ FiniteAnalysis f (fun _ => True) := by
  refine ⟨fun x y => ?_,(ModeIdentity.cost law.forward r).mpr law.paths,fullAnalysis.mpr law.paths⟩
  simpa only [ModeIdentity.order,r.faithful] using law x y

/-- The response comparison in the primary theorem still does
independent work. It concerns causes of acts rather than contents. -/
theorem MutualA4.acts (law : MutualA4 f) (h : Ground f) (i : Ideas f)
    (modal : ∀ x, ¬ Substance f (i.idea x)) (m : Mechanism f Act K D)
    (effective : Effective m) (tests : SameTests i.idea m) :
    (∀ x y, f.cause (i.idea x) (i.idea y) ↔ IdeaOrder f i (i.idea x) (i.idea y)) ∧
    ∀ x y, Path f.cause (i.idea x) (i.idea y) ↔ Path (IdeaOrder f i) (i.idea x) (i.idea y) := by
  obtain ⟨edges,paths,_⟩ := p7 h i modal m effective tests
  obtain ⟨direct,order,_⟩ := law.contents (ModeIdentity.named i)
  exact ⟨fun x y => (edges x y).symm.trans (direct x y),
    fun x y => (paths x y).symm.trans (order x y)⟩

end Ethica.Proofs.II
