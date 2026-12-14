import Ethica.Proofs.SourceQueries
import Ethica.Proofs.EssentialKnowledgeTests

namespace Ethica.Proofs.II.SourceQueriesTests

open I EssentialKnowledge SourceQueries EssentialKnowledgeTests

def universal (ask : Nat → Nat → Prop) :=
  ∃ read : ((Nat → Prop) × (Nat → Nat → Prop)) → Nat → Nat → Prop,
    ∀ {f : Frame Nat Nat Bool}, Ground f → Production f → ∀ (i : Ideas f) y,
      read (record i y ask) = profile i y

/-- At a third object all first-level readings coincide. Between
the two interpretations only the reciprocal tests can change. -/
theorem identical {ask : Nat → Nat → Prop} {g d : Nat}
    (one : ¬ ask g d) (two : ¬ ask d g) :
    record (presentation g d) ((presentation g d).idea (g+d+1)) ask =
    record (presentation d g) ((presentation d g).idea (g+d+1)) ask := by
  have all (g d s : Nat) (big : g < s) (large : d < s) (z) :
      IdeaOrder _ (presentation g d) ((presentation g d).idea z)
        ((presentation g d).idea s) := by
    rw [IdeaOrder,(presentation g d).faithful]
    exact .inr (.inr ⟨Nat.ne_of_gt big,Nat.ne_of_gt large⟩)
  apply Prod.ext
  · funext z
    exact propext (iff_of_true (all g d _ (by omega) (by omega) z)
      (all d g _ (by omega) (by omega) z))
  funext z u
  apply propext
  dsimp only [SourceQueries.record,graph]
  rw [iff_true_intro (all g d (g+d+1) (by omega) (by omega) z),
    iff_true_intro (all d g (g+d+1) (by omega) (by omega) z)]
  simp only [true_and, IdeaOrder, Ideas.faithful, model]
  by_cases a : z = g
  · subst z
    by_cases b : u = d
    · subst u; simp [one]
    simp [b]
  by_cases b : z = d
  · subst z
    by_cases c : u = g
    · subst u; simp [two]
    simp [c]
  simp [a,b]

/-- Sharp in the class of natural-number presentations. A universal
reader needs at least one direction of every distinct pair. -/
theorem exactCost (ask : Nat → Nat → Prop) : universal ask ↔ compares ask := by
  constructor
  · rintro ⟨read,law⟩ g d diff
    apply Classical.byContradiction
    intro neither
    have same := congrArg read (identical (fun yes => neither (.inl yes))
      (fun yes => neither (.inr yes)))
    rw [law (laws g d) (acts g d),law (laws d g) (acts d g)] at same
    have yes : profile (presentation g d) ((presentation g d).idea (g+d+1)) g 0 := by
      refine ⟨?_,(sole g d).2,.inl rfl⟩
      rw [IdeaOrder,Ideas.faithful,Ideas.faithful]
      exact .inl rfl
    rw [same] at yes
    exact diff (yes.2.1 d (.inl rfl)).symm
  · exact fun cover => ⟨SourceQueries.choose ask,fun h p i y => decode h p i y cover⟩

theorem ordered : universal (· < ·) ∧ ¬ universal (· = ·) := by
  rw [exactCost,exactCost]
  exact ⟨fun _ _ diff => by omega,fun bad => by have := bad 0 1 (by decide); omega⟩

end Ethica.Proofs.II.SourceQueriesTests
