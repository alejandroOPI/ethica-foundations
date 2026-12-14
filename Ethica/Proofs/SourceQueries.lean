import Ethica.Proofs.EssentialKnowledge

namespace Ethica.Proofs.II.SourceQueries

open I EssentialKnowledge

variable {X A W : Type} {f : Frame X A W}

/-- A reader of the immediate dependencies may follow just some
ordered pairs one step further. A negative answer to a question
is distinguished from a query that was never requested. -/
def record (i : Ideas f) (y : X) (ask : X → X → Prop) :=
  (fun z => IdeaOrder f i (i.idea z) y, fun z u => ask z u ∧ graph i y z u)

def compares (ask : X → X → Prop) :=
  ∀ z u, z ≠ u → ask z u ∨ ask u z

/-- Against each other candidate, either find a dependence on this
one or rule out its dependence on the rival. -/
def choose (ask : X → X → Prop) (data : (X → Prop) × (X → X → Prop)) (z : X) (_ : A) :=
  data.1 z ∧ ∀ u, data.1 u → z ≠ u →
    (ask u z ∧ data.2 u z) ∨ (ask z u ∧ ¬ data.2 z u)

theorem decode (h : Ground f) (p : Production f) (i : Ideas f) (y : X)
    {ask : X → X → Prop} (cover : compares ask) :
    choose (A := A) ask (record i y ask) = profile i y := by
  obtain ⟨g,r,_,_,_,basic,_⟩ := p46 h p i
  funext z a
  apply propext
  rw [basic]
  have needs (t : X) := ((basic t g a).mpr ⟨rfl,r.1.1.2.1 a⟩).1
  have only (u : X) (edge : IdeaOrder f i (i.idea u) (i.idea g)) : u = g :=
    r.1.1.1.2 u (by simpa only [IdeaOrder,i.faithful] using edge)
  constructor
  · rintro ⟨seen,against⟩
    have eq : z = g := by
      apply Classical.byContradiction
      intro diff
      rcases against g (needs y) diff with ⟨_,_,_,edge⟩|⟨asked,no⟩
      · exact diff (only z edge)
      · exact no ⟨asked,seen,needs _⟩
    exact ⟨eq,r.1.1.2.1 a⟩
  · rintro ⟨rfl,_⟩
    refine ⟨needs y,fun u seen diff => ?_⟩
    rcases cover u z (Ne.symm diff) with left|right
    · exact .inl ⟨left,left,seen,needs _⟩
    · exact .inr ⟨right,fun edge => diff (only _ edge.2.2).symm⟩

end Ethica.Proofs.II.SourceQueries
