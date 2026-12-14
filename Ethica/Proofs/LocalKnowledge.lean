import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.II.Profiles

open PartII

variable {W O V U J : Type}

/-- What is fixed at this world by this information? This tests
even the best possible interpretation of the signal. -/
def Settled (signal : W → O) (truth : W → V) (w : W) :=
  ∀ v, signal w = signal v → truth w = truth v

theorem clear (j : Judgment W O V) (w : W) :
    Settled j.signal j.reality w ↔ ClearAt j w := Iff.rfl

theorem globalIff (signal : W → O) (truth : W → V) :
    Determines signal truth ↔ ∀ w, Settled signal truth w := Iff.rfl

variable {signal : W → O} {truth : W → V} {w : W}

theorem unsettled :
    ¬ Settled signal truth w ↔ ∃ v, signal w = signal v ∧ truth w ≠ truth v := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no (fun v eq => Classical.byContradiction fun diff => none ⟨v,eq,diff⟩)
  · exact fun ⟨v,eq,diff⟩ yes => diff (yes v eq)

theorem Settled.map (known : Settled signal truth w) (project : V → U) :
    Settled signal (fun v => project (truth v)) w :=
  fun v eq => congrArg project (known v eq)

theorem Settled.refine (known : Settled signal truth w) {more : W → U}
    (preserves : ∀ v, more w = more v → signal w = signal v) :
    Settled more truth w :=
  fun v eq => known v (preserves v eq)

theorem coordinates {profile : W → J → V} :
    Settled signal profile w ↔ ∀ j, Settled signal (fun v => profile v j) w :=
  ⟨fun all j v eq => congrFun (all v eq) j,fun each v eq => funext fun j => each j v eq⟩

/-- This identifies a missing question within a single fibre. -/
theorem missing {profile : W → J → V} :
    ¬ Settled signal profile w ↔
      ∃ v j, signal w = signal v ∧ profile w j ≠ profile v j := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no (coordinates.mpr (fun j v eq =>
      Classical.byContradiction fun diff => none ⟨v,j,eq,diff⟩))
  · exact fun ⟨v,j,eq,diff⟩ yes => diff (congrFun (yes v eq) j)

end Ethica.Proofs.II.Profiles
