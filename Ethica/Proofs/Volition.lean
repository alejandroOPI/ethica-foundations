import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.II

open I

variable {X A W T S Point : Type} {f : Frame X A W} {i : Ideas f}

/-- A volition has a subject and a polarity. Its subject picks out
the entire content being considered, including the question at issue.
No relation between the two tokens' occurrences is built in. -/
structure Acts (i : Ideas f) (T S : Type) where
  will : X → Prop
  topic : X → X
  affirms : X → Bool
  conceived : T → X → Prop
  meaning : X → S → Prop
  question : X → S → Bool

/-- Separating two issues in II.49. It suffices that some act with
the same topic and sign be reciprocally constitutive of the idea.
II.10 identifies that act. The remaining issue is whether another
token can deliver the same answer. This applies even at fixed points. -/
theorem ModeIdentity.tokenCost (r : ModeIdentity.Reading f)
    (will : X → Prop) (topic : X → X) (sign : X → Bool)
    (separate : DistinctPasts f)
    (analysis : FiniteAnalysis f (fun x => ∃ v, will v ∧ r.idea (topic v) = x)) :
    ((∀ u v, will u → will v → topic u = topic v → sign u = sign v → u = v) ∧
      ∀ v, will v → ∃ u, will u ∧ topic u = topic v ∧ sign u = sign v ∧
        HumanEssence.Reciprocal f u (r.idea (topic v))) ↔
      ∀ v, will v → v = r.idea (topic v) := by
  constructor
  · rintro ⟨unique,answers⟩ v act
    obtain ⟨u,other,same,agrees,pair⟩ := answers v act
    exact (unique u v other act same agrees).symm.trans
      ((HumanEssence.identityByAnalysis separate analysis ⟨v,act,rfl⟩).mp pair)
  · intro all
    refine ⟨fun u v left right same _ =>
      (all u left).trans ((congrArg r.idea same).trans (all v right).symm),?_⟩
    exact fun v act => ⟨v,act,rfl,rfl,
      (HumanEssence.identityByAnalysis separate analysis ⟨v,act,rfl⟩).mpr (all v act)⟩

namespace Acts

variable (a : Acts i T S)

def present : W ⊕ T → X → Prop
  | .inl w => f.holds w
  | .inr t => a.conceived t

def Involves (v y : X) := ∀ t, a.present t v → a.present t y

def Constitutive (v y : X) := a.Involves v y ∧ a.Involves y v

def RequiresIdea := ∀ v, a.will v → a.Involves v (i.idea (a.topic v))

/-- No suspension on a question for which the mind has a volition.
This does not say which answer, if any particular one, recurs. -/
def Decides :=
  ∀ v, a.will v → ∀ t, a.present t (i.idea (a.topic v)) →
    ∃ u, a.will u ∧ a.topic u = a.topic v ∧ a.present t u

/-- Agreement concerns consequences internal to the idea. Its
description of the external world may still be mistaken. -/
def Coherent :=
  (∀ v, a.will v → ∃ s, a.meaning (a.topic v) s) ∧
  ∀ v, a.will v → ∀ s, a.meaning (a.topic v) s →
    a.question (a.topic v) s = a.affirms v

def IndividuatesActs :=
  ∀ u v, a.will u → a.will v → a.topic u = a.topic v → a.affirms u = a.affirms v → u = v

def Extensional := ∀ u v, a.Constitutive u v → u = v

/-- Even on topics for which no act has been specified, suspension
requires two readings of the content that yield opposite answers. -/
def Suspension :=
  ∀ t x, a.present t (i.idea x) →
    (¬ ∃ v, a.will v ∧ a.topic v = x ∧ a.present t v) →
    ∃ s u, a.meaning x s ∧ a.meaning x u ∧ a.question x s ≠ a.question x u

theorem active (coherent : a.Coherent) (suspend : a.Suspension) : a.Decides := by
  intro v will t here
  apply Classical.byContradiction
  intro withheld
  obtain ⟨s, u, first, second, diff⟩ := suspend t _ here withheld
  exact diff ((coherent.2 v will _ first).trans (coherent.2 v will _ second).symm)

theorem sameVerdict (coherent : a.Coherent) {u v : X}
    (hu : a.will u) (hv : a.will v) (same : a.topic u = a.topic v) :
    a.affirms u = a.affirms v := by
  obtain ⟨s, fits⟩ := coherent.1 u hu
  have answer := coherent.2 u hu s fits
  rw [same] at fits answer
  exact answer.symm.trans (coherent.2 v hv s fits)

/-- This isolates the reverse implication of the demonstration.
A3 supplies only the forward implication. -/
theorem essenceIff (a3 : a.RequiresIdea) (coherent : a.Coherent)
    (unique : a.IndividuatesActs) :
    (∀ v, a.will v → a.Constitutive v (i.idea (a.topic v))) ↔ a.Decides := by
  constructor
  · exact fun same v will t here => ⟨v, will, rfl, (same v will).2 t here⟩
  · intro chooses v will
    refine ⟨a3 v will, fun t here => ?_⟩
    obtain ⟨u, other, same, active⟩ := chooses v will t here
    exact unique _ _ other will same (a.sameVerdict coherent other will same) ▸ active

/-- Among the conceptions of a thing, one contains precisely its
Part I requirements. Other conceptions may include incidental ideas. -/
def exactAt (x : X) :=
  ∃ d, ∀ y, a.conceived d y ↔ I.Involves f x y

def tested := ∀ v, a.will v → a.exactAt v ∧ a.exactAt (i.idea (a.topic v))

def subjectIdeas (x : X) := ∃ v, a.will v ∧ i.idea (a.topic v) = x

theorem required {x y : X} (test : a.exactAt x) (dep : a.Involves x y) :
    I.Involves f x y := by
  obtain ⟨d,reads⟩ := test
  exact (reads y).mp (dep (.inr d) ((reads x).mpr (.self _)))

theorem reciprocal {x y : X} (left : a.exactAt x) (right : a.exactAt y)
    (paired : a.Constitutive x y) : HumanEssence.Reciprocal f x y :=
  ⟨fun w => ⟨paired.1 (.inl w),paired.2 (.inl w)⟩,
    a.required right paired.2,a.required left paired.1⟩

/-- Take an answer in the conception containing just the idea’s requirements. That
answer involves the idea by A3 and conceptual dependence. Hence
it is the idea. There could still be additional acts. -/
theorem ideaAnswers (a3 : a.RequiresIdea) (chooses : a.Decides)
    (separate : DistinctPasts f) (tests : a.tested)
    (analysis : FiniteAnalysis f a.subjectIdeas) {v} (will : a.will v) :
    a.will (i.idea (a.topic v)) ∧ a.topic (i.idea (a.topic v)) = a.topic v := by
  obtain ⟨d,reads⟩ := (tests v will).2
  obtain ⟨u,act,same,live⟩ := chooses v will (.inr d) ((reads _).mpr (.self _))
  have one := (reads u).mp live
  have other := a.required (tests u act).1 (a3 u act)
  rw [same] at other
  have target : a.subjectIdeas (i.idea (a.topic v)) := ⟨v,will,rfl⟩
  have eq := HumanEssence.mutualIdentity separate analysis target one other
  exact eq ▸ (show a.will u ∧ a.topic u = a.topic v from ⟨act,same⟩)

/-- Once the idea itself gives the answer, what excludes an
additional token? No assumption on the decoder or stage order. -/
theorem identityCost (a3 : a.RequiresIdea) (chooses : a.Decides) (correct : a.Coherent)
    (separate : DistinctPasts f) (tests : a.tested)
    (analysis : FiniteAnalysis f a.subjectIdeas) :
    a.IndividuatesActs ↔ ∀ v, a.will v → v = i.idea (a.topic v) := by
  have cost := ModeIdentity.tokenCost (ModeIdentity.named i) a.will a.topic a.affirms
    separate analysis
  refine ⟨fun unique => cost.mp ⟨unique,?_⟩,fun all => (cost.mpr all).1⟩
  intro v will
  have pair := (a.essenceIff a3 correct unique).mpr chooses v will
  exact ⟨v,will,rfl,rfl,a.reciprocal (tests v will).1 (tests v will).2 pair⟩

end Acts

theorem pairedWill (h : Ground f) (q : Scope f Point) (laws : DatedLaws q) (origin : Origin q) (a : Acts i T S)
    (finite : ∀ v, a.will v → ModeWithGap q v)
    (a3 : a.RequiresIdea) (coherent : a.Coherent) (unique : a.IndividuatesActs)
    (suspend : a.Suspension) (identify : a.Extensional) :
    ∀ v, a.will v →
      (¬ ∀ source, q.via source v → source = v) ∧
      a.Constitutive v (i.idea (a.topic v)) ∧ v = i.idea (a.topic v) ∧
      ∀ s, a.meaning (a.topic v) s → a.question (a.topic v) s = a.affirms v := by
  intro v will
  have same := (a.essenceIff a3 coherent unique).mpr (a.active coherent suspend) v will
  exact ⟨(limitedWill h q laws origin (finite v will)).1, same, identify _ _ same, coherent.2 v will⟩

end Ethica.Proofs.II
