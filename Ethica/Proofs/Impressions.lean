import Ethica.Proofs.Foundations

namespace Ethica.Proofs.II.Impressions

/-- A planar model of the reflection axiom immediately following
Lemma III's corollary. Directions here are integer vectors. -/
abbrev Vec := Int × Int

inductive Plane where
  | vertical
  | horizontal
  | rising
  | falling
  deriving DecidableEq

def tangent : Plane → Vec → Int
  | .vertical, (_,y) => y
  | .horizontal, (x,_) => x
  | .rising, (x,y) => x+y
  | .falling, (x,y) => x-y

def normal : Plane → Vec → Int
  | .vertical, (x,_) => x
  | .horizontal, (_,y) => y
  | .rising, (x,y) => x-y
  | .falling, (x,y) => x+y

def reflect : Plane → Vec → Vec
  | .vertical, (x,y) => (-x,y)
  | .horizontal, (x,y) => (x,-y)
  | .rising, (x,y) => (y,x)
  | .falling, (x,y) => (-y,-x)

/-- Equal angles, expressed through the components along and
perpendicular to the reflecting plane. For either diagonal the
two components use the same unnormalized scale. -/
theorem reflection (p : Plane) (v : Vec) :
    tangent p (reflect p v) = tangent p v ∧
    normal p (reflect p v) = -normal p v ∧
    reflect p (reflect p v) = v := by
  obtain ⟨x,y⟩ := v
  cases p <;> simp [reflect,tangent,normal] <;> omega

theorem incidentIff (p : Plane) (u v : Vec) :
    reflect p u = reflect p v ↔ u = v :=
  ⟨fun same => (reflection p u).2.2.symm.trans
    ((congrArg (reflect p) same).trans (reflection p v).2.2),congrArg _⟩

structure State where
  position : Vec
  velocity : Vec
  deriving DecidableEq

def east : Vec := (1,0)
def north : Vec := (0,1)
def west : Vec := (-1,0)
def south : Vec := (0,-1)
def origin : Vec := (0,0)

def launch : State := ⟨origin,north⟩

/-- A discrete realization of Postulate V. The material takes a
specified number of driven strokes to acquire a permanent facet.
Each stroke resets the incoming velocity to east. Deformation
precedes reflection at the newly stationary face. -/
structure Scene where
  remaining : Nat
  fluid : State
  deriving DecidableEq

def initial (threshold : Nat) : Scene := ⟨threshold,⟨origin,(0,0)⟩⟩

def plane (remaining : Nat) : Plane := if remaining = 0 then .rising else .vertical

def stroke (s : Scene) : Scene :=
  let left := s.remaining - 1
  ⟨left,⟨origin,reflect (plane left) east⟩⟩

def drive : Nat → Scene → Scene
  | 0, s => s
  | n+1, s => stroke (drive n s)

theorem wear (threshold n : Nat) :
    (drive n (initial threshold)).remaining = threshold - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drive,stroke,ih]
    omega

theorem beforeSet (threshold n : Nat) (positive : 0 < n) (early : n < threshold) :
    (drive n (initial threshold)).fluid = ⟨origin,west⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [drive,stroke,wear]
    rw [show plane (threshold - n - 1) = .vertical by simp [plane]; omega]
    rfl

def release (threshold : Nat) : State :=
  (drive threshold (initial threshold)).fluid

theorem driven (threshold : Nat) (positive : 0 < threshold) :
    release threshold = launch := by
  cases threshold with
  | zero => omega
  | succ n =>
    simp only [release,drive,stroke,wear]
    rw [show n+1-n-1 = 0 by omega]
    rfl

/-- At a free tick the particle moves by its velocity. Only contact
changes that velocity. Constant displacement per tick is an extra
kinematic assumption beyond persistence of motion. -/
def travel (v : Vec) (p : Vec) (n : Nat) : Vec :=
  (p.1 + n*v.1,p.2 + n*v.2)

abbrev Layout := Vec → Option Plane

def tick (walls : Layout) (s : State) : State :=
  let next := travel s.velocity s.position 1
  ⟨next,match walls next with
    | none => s.velocity
    | some p => reflect p s.velocity⟩

def runOn (walls : Layout) : Nat → State → State
  | 0, s => s
  | n+1, s => tick walls (runOn walls n s)

theorem runAdd (walls : Layout) (m n : Nat) (s : State) :
    runOn walls (m+n) s = runOn walls n (runOn walls m s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tick walls) ih

theorem nextPoint (p v : Vec) (n : Nat) :
    travel v (travel v p n) 1 = travel v p (n+1) := by
  simp [travel,Int.add_mul,Int.add_assoc]

theorem straight (walls : Layout) (p v : Vec) (n : Nat)
    (clear : ∀ j, 0 < j → j ≤ n → walls (travel v p j) = none) :
    runOn walls n ⟨p,v⟩ = ⟨travel v p n,v⟩ := by
  induction n with
  | zero => simp [runOn,travel]
  | succ n ih =>
    rw [runOn,ih (fun j pos le => clear j pos (by omega))]
    simp only [tick,nextPoint,clear _ (by omega) (Nat.le_refl _)]

theorem leg (walls : Layout) (p v : Vec) (n : Nat) (face : Plane)
    (positive : 0 < n)
    (clear : ∀ j, 0 < j → j < n → walls (travel v p j) = none)
    (hit : walls (travel v p n) = some face) :
    runOn walls n ⟨p,v⟩ = ⟨travel v p n,reflect face v⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rw [runOn,straight walls p v n (fun j pos le => clear j pos (by omega))]
    simp only [tick,nextPoint,hit]

/-- The post-impression course. The particle travels north, west,
south and east between four stationary facets. No additional force
or reset occurs on this path. Away from the facets it travels freely. -/
def walls (width height : Nat) (mark : Plane) (p : Vec) : Option Plane :=
  if p = origin then some mark
  else if p = (0,(height : Int)) then some .falling
  else if p = (-(width : Int),(height : Int)) then some .rising
  else if p = (-(width : Int),0) then some .falling
  else none

def run (width height : Nat) := runOn (walls width height .rising)
def period (width height : Nat) := height + width + height + width

theorem periodLength (width height : Nat) :
    period width height = 2 * (width + height) := by unfold period; omega

/-- A return to the impressed plane is constructed, not assumed.
The first three reflections are independent of its present tilt. -/
theorem approach (width height : Nat) (hw : 0 < width) (hh : 0 < height) (mark : Plane) :
    runOn (walls width height mark) (height + width + height) launch =
      ⟨(-(width : Int),0),east⟩ := by
  have a := leg (walls width height mark) origin north height .falling hh
    (by intro j pos lt; simp [walls,travel,origin,north] <;> repeat' first | rfl | split | omega)
    (by simp [walls,travel,origin,north] <;> repeat' first | rfl | split | omega)
  have b := leg (walls width height mark) (0,(height : Int)) west width .rising hw
    (by intro j pos lt; simp [walls,travel,origin,west] <;> repeat' first | rfl | split | omega)
    (by simp [walls,travel,origin,west] <;> repeat' first | rfl | split | omega)
  have c := leg (walls width height mark) (-(width : Int),(height : Int)) south height .falling hh
    (by intro j pos lt; simp [walls,travel,origin,south] <;> repeat' first | rfl | split | omega)
    (by simp [walls,travel,origin,south] <;> repeat' first | rfl | split | omega)
  simp [travel,north,west,south,origin,reflect] at a b c
  unfold launch
  rw [runAdd _ (_+_) _,runAdd _ height width]
  simp only [origin,north,a,b,c,east,Int.add_right_neg]

theorem lastLeg (width height : Nat) (hw : 0 < width) (mark : Plane) :
    runOn (walls width height mark) width ⟨(-(width : Int),0),east⟩ =
      ⟨origin,reflect mark east⟩ := by
  have d := leg (walls width height mark) (-(width : Int),0) east width mark hw
    (by intro j pos lt; simp [walls,travel,origin,east] <;> repeat' first | rfl | split | omega)
    (by simp [walls,travel,origin,east] <;> repeat' first | rfl | split | omega)
  simpa [travel,origin,east,Int.add_left_neg] using d

theorem circuit (width height : Nat) (hw : 0 < width) (hh : 0 < height) (mark : Plane) :
    runOn (walls width height mark) (period width height) launch =
      ⟨origin,reflect mark east⟩ := by
  rw [period,runAdd,approach width height hw hh,lastLeg width height hw]

theorem recurs (width height : Nat) (hw : 0 < width) (hh : 0 < height) (k : Nat) :
    run width height (k * period width height) launch = launch := by
  unfold run
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul,runAdd,ih,circuit width height hw hh]
    rfl

theorem pattern {P : Type} (read : State → P) (threshold width height : Nat)
    (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height) (k : Nat) :
    read (run width height (k * period width height) (release threshold)) =
      read (release threshold) := by
  rw [driven threshold positive,recurs width height hw hh]

/-- At the tick just before each new reflection the particle is a
unit west of the impressed facet and is moving toward it. -/
theorem approaching (width height : Nat) (hw : 0 < width) (hh : 0 < height) (k : Nat) :
    run width height ((k+1) * period width height - 1) launch = ⟨(-1,0),east⟩ := by
  have time : (k+1) * period width height - 1 =
      k * period width height + ((height + width + height) + (width-1)) := by
    rw [Nat.succ_mul]
    unfold period
    omega
  have clear : ∀ j, 0 < j → j ≤ width-1 →
      walls width height .rising (travel east (-(width : Int),0) j) = none := by
    intro j pos le
    simp [walls,travel,origin,east] <;> repeat' first | rfl | split | omega
  have finish : travel east (-(width : Int),0) (width-1) = (-1,0) := by
    simp [travel,east]
    omega
  have previous := recurs width height hw hh k
  unfold run at previous ⊢
  rw [time,runAdd,previous,runAdd,approach width height hw hh,straight _ _ _ _ clear,finish]

/-- One clock for the driven strokes and the subsequent free motion.
The switch records whether the original external body is acting
during this tick. The internal reflecting surfaces remain. -/
def forced (threshold t : Nat) := t < threshold

def update (width height : Nat) (force : Prop) [Decidable force] (s : Scene) : Scene :=
  if force then stroke s
  else ⟨s.remaining,tick (walls width height (plane s.remaining)) s.fluid⟩

def history (threshold width height : Nat) : Nat → Scene
  | 0 => initial threshold
  | t+1 => update width height (t < threshold) (history threshold width height t)

theorem imprint (threshold width height t : Nat) (early : t ≤ threshold) :
    history threshold width height t = drive t (initial threshold) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,ih (by omega)]
    simp [update,drive,show t < threshold by omega]

theorem freeMotion (threshold width height n : Nat) :
    history threshold width height (threshold+n) =
      ⟨0,run width height n (release threshold)⟩ := by
  induction n with
  | zero =>
    rw [Nat.add_zero,imprint _ _ _ _ (Nat.le_refl _)]
    have mark : (drive threshold (initial threshold)).remaining = 0 := by
      rw [wear,Nat.sub_self]
    exact congrArg (fun rem => Scene.mk rem (release threshold)) mark
  | succ n ih =>
    rw [Nat.add_succ,history,ih]
    simp [update,show ¬ threshold+n < threshold by omega,run,runOn,plane]

/-- Distinguish a repeated event from persistence. A fresh impact
occurs after an intervening different position, with the initiating
body no longer applying any impulse. -/
theorem reactivated (threshold width height : Nat)
    (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height) (k : Nat) :
    let t := (k+1) * period width height - 1
    ¬ forced threshold (threshold+t) ∧
    (history threshold width height (threshold+t)).fluid = ⟨(-1,0),east⟩ ∧
    history threshold width height (threshold+t+1) = history threshold width height threshold := by
  intro t
  have eq : t+1 = (k+1) * period width height := by
    have pos := Nat.mul_pos (Nat.succ_pos k)
      (show 0 < period width height by unfold period; omega)
    exact Nat.sub_add_cancel pos
  refine ⟨by unfold forced; omega,?_,?_⟩
  · rw [freeMotion,driven threshold positive]
    exact approaching width height hw hh k
  · rw [Nat.add_assoc,eq,freeMotion,driven threshold positive,recurs width height hw hh]
    have atStart := freeMotion threshold width height 0
    rw [Nat.add_zero,driven threshold positive] at atStart
    exact atStart.symm

/-- An explicit scenario with an absent external body. A visitor
delivers one eastward impulse per tick while present. The model
can describe departure without inferring it from lack of force. -/
def visitor {X : Type} (x : X) (threshold t : Nat) : Option X :=
  if t < threshold then some x else none

def withSource {X : Type} (source : Nat → Option X) (threshold width height : Nat) :
    Nat → Scene
  | 0 => initial threshold
  | t+1 => update width height ((source t).isSome = true)
      (withSource source threshold width height t)

theorem visit {X : Type} (x : X) (threshold width height t : Nat) :
    withSource (visitor x threshold) threshold width height t = history threshold width height t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [withSource,history,ih]
    by_cases here : t < threshold <;> simp [update,visitor,here]

theorem afterDeparture {X : Type} (x : X) (threshold width height : Nat)
    (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height) (k : Nat) :
    let path := withSource (visitor x threshold) threshold width height
    let t := threshold + (k+1) * period width height
    visitor x threshold (threshold-1) = some x ∧
    (∀ u, threshold ≤ u → visitor x threshold u = none) ∧
    threshold < t ∧ path t = path threshold ∧ path threshold = ⟨0,launch⟩ := by
  intro path t
  have later : 0 < (k+1) * period width height :=
    Nat.mul_pos (Nat.succ_pos k) (by unfold period; omega)
  have first : path threshold = ⟨0,launch⟩ := by
    unfold path
    rw [visit]
    have eq := freeMotion threshold width height 0
    rw [Nat.add_zero,driven threshold positive] at eq
    exact eq
  refine ⟨by simp [visitor,show threshold-1 < threshold by omega],
    fun u le => by simp [visitor,Nat.not_lt_of_ge le],by unfold t; omega,?_,first⟩
  rw [first]
  unfold path t
  rw [visit,freeMotion,driven threshold positive,recurs width height hw hh]

end Ethica.Proofs.II.Impressions
