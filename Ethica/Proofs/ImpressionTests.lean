import Ethica.Proofs.Impressions

namespace Ethica.Proofs.II.ImpressionTests

open Impressions

/-- A two-stroke preparation. The turns of the circuit are at
(0,2), (-3,2), (-3,0), and finally the original site. -/
theorem twoStrokes :
    (drive 1 (initial 2)).fluid = ⟨origin,west⟩ ∧
    (history 2 3 2 2).fluid = launch ∧
    (history 2 3 2 4).fluid = ⟨(0,2),west⟩ ∧
    (history 2 3 2 7).fluid = ⟨(-3,2),south⟩ ∧
    (history 2 3 2 9).fluid = ⟨(-3,0),east⟩ ∧
    (∀ n, 2 ≤ n → ¬ forced 2 n) ∧
    (∀ k, (history 2 3 2 (2+k*10)).fluid = launch) := by
  refine ⟨beforeSet 2 1 (by decide) (by decide),rfl,rfl,rfl,rfl,
    fun n le => Nat.not_lt_of_ge le,?_⟩
  intro k
  rw [freeMotion,driven 2 (by decide)]
  exact recurs 3 2 (by decide) (by decide) k

/-- Leave the impressed facet intact and remove the return path.
Continued motion now carries the particle away from the surface
at every positive time. -/
def isolated (p : Vec) : Option Plane :=
  if p = origin then some .rising else none

theorem noReturn (t : Nat) (positive : 0 < t) :
    isolated origin = some .rising ∧
    (runOn isolated t (release 2)).velocity = north ∧
    (runOn isolated t (release 2)).position ≠ origin := by
  have clear (j) (pos : 0 < j) (_ : j ≤ t) : isolated (travel north origin j) = none := by
    simp [isolated,travel,north,origin]
    omega
  rw [driven 2 (by decide),launch,straight _ _ _ _ clear]
  simp [isolated,travel,north,origin]
  omega

/-- Instead place a horizontal reflector above the same mark.
The particle now returns from the north. -/
def reversed (h : Nat) (p : Vec) : Option Plane :=
  if p = origin then some .rising
  else if p = (0,(h : Int)) then some .horizontal
  else none

theorem wrongAngle (h : Nat) (positive : 0 < h) :
    reversed h origin = some .rising ∧
    runOn (reversed h) (h+h) (release 2) = ⟨origin,west⟩ ∧
    runOn (reversed h) (h+h) (release 2) ≠ release 2 := by
  have up := leg (reversed h) origin north h .horizontal positive
    (by intro j pos lt; simp [reversed,travel,north,origin] <;> repeat' first | rfl | split | omega)
    (by simp [reversed,travel,north,origin] <;> repeat' first | rfl | split | omega)
  have down := leg (reversed h) (0,(h : Int)) south h .rising positive
    (by intro j pos lt; simp [reversed,travel,south,origin] <;> repeat' first | rfl | split | omega)
    (by simp [reversed,travel,south,origin] <;> repeat' first | rfl | split | omega)
  simp [travel,north,south,origin,reflect,Int.add_right_neg] at up down
  have route : runOn (reversed h) (h+h) launch = ⟨origin,west⟩ := by
    rw [runAdd,launch]
    simp only [origin,north,up,down,west]
  rw [driven 2 (by decide),route]
  exact ⟨rfl,rfl,by decide⟩

theorem escape (h : Nat) (positive : 0 < h) (later : Nat) :
    runOn (reversed h) (h+h+later) (release 2) ≠ release 2 := by
  have clear (j) (pos : 0 < j) (_ : j ≤ later) : reversed h (travel west origin j) = none := by
    simp [reversed,travel,west,origin] <;> repeat' first | rfl | split | omega
  rw [runAdd,(wrongAngle h positive).2.1,straight _ _ _ _ clear,driven 2 (by decide)]
  exact fun same => (by decide : west ≠ north) (congrArg State.velocity same)

/-- Restore the old surface while leaving the whole approach intact.
A detector of position alone reports recurrence, but the full
physical state has changed. -/
theorem lostMark (width height : Nat) (hw : 0 < width) (hh : 0 < height) :
    let arrival := runOn (walls width height .vertical) (period width height) launch
    arrival.position = launch.position ∧ arrival.velocity ≠ launch.velocity := by
  intro arrival
  unfold arrival
  rw [circuit width height hw hh]
  exact ⟨rfl,by decide⟩

/-- Two different visitors imparting identical impulses generate
the same physical record. Reproducing an affection is not enough
by itself to recover a unique external source. -/
theorem indistinct (t : Nat) :
    visitor false 2 0 ≠ visitor true 2 0 ∧
    withSource (visitor false 2) 2 3 2 t = withSource (visitor true 2) 2 3 2 t :=
  ⟨by decide,(visit false 2 3 2 t).trans (visit true 2 3 2 t).symm⟩

end Ethica.Proofs.II.ImpressionTests
