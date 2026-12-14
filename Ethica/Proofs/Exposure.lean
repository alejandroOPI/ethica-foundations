import Ethica.Proofs.Encounters

namespace Ethica.Proofs.IV

open PartIV

variable {X V : Type}

/-- Add one unit to each of the two powers. -/
def Shift (r : Nat → Nat → V) := ∀ i j, r (i+1) (j+1) = r i j

/-- Equality of signed differences, with no truncation below zero. -/
def Relative (r : Nat → Nat → V) :=
  ∀ i j k l : Nat, j+k = l+i → r i j = r k l

def atPower (r : Nat → Nat → V) (i : Nat) : II.Judgment Nat Nat V where
  signal _ := i
  reality := r i
  interpret k := r k 0
  supported _ := ⟨0,rfl,rfl⟩

theorem relativeIff (r : Nat → Nat → V) : Relative r ↔ Shift r := by
  refine ⟨fun rel i j => rel _ _ _ _ (by omega),fun one => ?_⟩
  have many (i j n) : r (i+n) (j+n) = r i j := by
    induction n with
    | zero => rfl
    | succ n ih => exact (one (i+n) (j+n)).trans ih
  intro i j k l same
  exact (many i j k).symm.trans (by rw [Nat.add_comm i k,same]; exact many k l i)

/-- IV.5. V can record force, growth, duration or the entire course.
One difference at a common baseline suffices to refute determination
by the subject alone at every level of its power. -/
theorem gapResponse (r : Nat → Nat → V) (one : Shift r) :
    Relative r ∧ ((∃ a b, r 0 a ≠ r 0 b) →
      ∀ i, III.Passive (atPower r i) ∧ ¬ III.Active (atPower r i)) := by
  have rel := (relativeIff r).mpr one
  refine ⟨rel,?_⟩
  rintro ⟨a,b,diff⟩ i
  have passive : III.Passive (atPower r i) := by
    refine ⟨a+i,b+i,rfl,fun eq => diff ?_⟩
    exact (rel 0 a i (a+i) (by omega)).trans
      (eq.trans (rel i (b+i) 0 b (by omega)))
  exact ⟨passive,(reportLimits _ passive).1⟩

/-- A course of intensities after a fixed exposure. A greater
external input cannot lower the response at the same delay. -/
abbrev Course := Nat → Nat → Nat → Nat

def MonotoneOutside (r : Course) :=
  ∀ i j k : Nat, j ≤ k → ∀ t, r i j t ≤ r i k t

def PersistsAbove (field : Field X) (r : Course) (x : X) :=
  ∀ horizon, ∃ y, y ≠ x ∧ ∀ t, t ≤ horizon → ∀ effort, effort ≤ field.power x →
    effort < r (field.power x) (field.power y) t

theorem commonInput (r : Course) (mono : MonotoneOutside r) (bound : Nat)
    (each : ∀ t, ∃ d, bound < r 0 d t) (h : Nat) :
    ∃ d, ∀ t, t ≤ h → bound < r 0 d t := by
  induction h with
  | zero =>
    obtain ⟨d,gt⟩ := each 0
    exact ⟨d,fun t early => (Nat.eq_zero_of_le_zero early).symm ▸ gt⟩
  | succ h ih =>
    obtain ⟨d,old⟩ := ih
    obtain ⟨e,last⟩ := each (h+1)
    refine ⟨max d e,fun t early => ?_⟩
    by_cases eq : t = h+1
    · subst t
      exact Nat.lt_of_lt_of_le last (mono _ _ _ (Nat.le_max_right _ _) _)
    · exact Nat.lt_of_lt_of_le (old _ (by omega)) (mono _ _ _ (Nat.le_max_left _ _) _)

/-- IV.6. For an arbitrary finite horizon the same external agent
must suffice throughout. The right side tests just one date at a
time, at zero resistance, and need not give unbounded intensities. -/
theorem dominatesIff (field : Field X) (r : Course) (one : Shift r)
    (mono : MonotoneOutside r) (x : X) :
    PersistsAbove field r x ↔ ∀ t, ∃ d, field.power x < r 0 d t := by
  have rel := (gapResponse r one).1
  constructor
  · intro all t
    obtain ⟨y,_,gt⟩ := all t
    refine ⟨field.power y,?_⟩
    rw [rel 0 _ (field.power x) (field.power y + field.power x) (by omega)]
    exact Nat.lt_of_lt_of_le (gt t (Nat.le_refl _) _ (Nat.le_refl _))
      (mono _ _ _ (Nat.le_add_right _ _) _)
  · intro each h
    obtain ⟨d,high⟩ := commonInput r mono _ each h
    obtain ⟨y,ne,large⟩ := margin field x d
    refine ⟨y,ne,fun t early effort small => ?_⟩
    have success := high t early
    rw [rel 0 d (field.power x) (field.power x + d) (by omega)] at success
    exact Nat.lt_of_le_of_lt small (Nat.lt_of_lt_of_le success (mono _ _ _ (Nat.le_of_lt large) _))

section

variable {A W : Type} {f : I.Frame X A W} {i : II.Ideas f}
  (m : II.Mind i) (field : Field X) (r : Course)

/-- A contact is an event of the body caused jointly by it and another
thing. No intensity, visibility or dependence of ideas is assumed. -/
structure Contact (y e : X) : Prop where
  other : y ≠ m.body
  mode : ¬ I.Substance f y
  here : f.holds m.now y
  occurs : m.event m.body e
  joint : f.cause m.body e ∧ f.cause y e

def Reaches := ∀ z, ∃ y e, Contact m y e ∧ field.power z ≤ field.power y

def HoldsSway :=
  ∀ horizon, ∃ y e, Contact m y e ∧ m.sees (i.idea e) ∧
    II.IdeaOrder f i (i.idea m.body) (i.idea e) ∧ II.IdeaOrder f i (i.idea y) (i.idea e) ∧
    ∀ t, t ≤ horizon → ∀ effort, effort ≤ field.power m.body →
      effort < r (field.power m.body) (field.power y) t

theorem byContact (h : I.Ground f) (mono : MonotoneOutside r) (access : Reaches m field)
    (capacity : PersistsAbove field r m.body) : HoldsSway m field r := by
  intro horizon
  obtain ⟨z,_,prevails⟩ := capacity horizon
  obtain ⟨y,e,contact,large⟩ := access z
  obtain ⟨seen,left,right⟩ := II.perceivedAffection m h contact.occurs contact.joint
  exact ⟨y,e,contact,seen,left,right,fun t early a small =>
    Nat.lt_of_lt_of_le (prevails t early a small) (mono _ _ _ large t)⟩

/-- IV.6. Once every fixed input eventually falls below or ties
the subject, the ability to meet arbitrarily powerful sources is
necessary too. Different contacts can realize different horizons. -/
theorem dominantContact (h : I.Ground f) (one : Shift r) (mono : MonotoneOutside r)
    (wanes : ∀ z, ∃ t, r (field.power m.body) (field.power z) t ≤ field.power m.body) :
    HoldsSway m field r ↔ Reaches m field ∧
      ∀ t, ∃ d, field.power m.body < r 0 d t := by
  have criterion := dominatesIff field r one mono m.body
  refine ⟨fun sway => ⟨?_,criterion.mp ?_⟩,
    fun both => byContact m field r h mono both.1 (criterion.mpr both.2)⟩
  · intro z
    obtain ⟨t,faded⟩ := wanes z
    obtain ⟨y,e,contact,_,_,_,high⟩ := sway t
    refine ⟨y,e,contact,Nat.le_of_not_gt fun less => ?_⟩
    exact Nat.not_le_of_gt (high t (Nat.le_refl _) _ (Nat.le_refl _))
      (Nat.le_trans (mono _ _ _ (Nat.le_of_lt less) t) faded)
  · intro horizon
    obtain ⟨y,_,contact,_,_,_,high⟩ := sway horizon
    exact ⟨y,contact.other,high⟩

end

variable (field : Field X)

/-- Each exposure adds the excess over resistance. Once the source
is withdrawn the stored effect falls by one unit per tick. -/
def trace (ours outside : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => trace ours outside n + pressure ours outside

def remains (ours outside n t : Nat) := trace ours outside n - t

theorem accumulated (ours outside n : Nat) :
    trace ours outside n = n * pressure ours outside := by
  induction n with
  | zero => simp [trace]
  | succ n ih => rw [trace, ih, Nat.succ_mul]

def residual (x : X) (n t : Nat) : II.Judgment X Nat Nat where
  signal _ := field.power x
  reality y := remains (field.power x) (field.power y) n t
  interpret _ := 0
  supported _ := ⟨x,rfl,by simp [remains, accumulated, pressure]⟩

theorem decay (x : X) (n : Nat) (exposed : 0 < n) :
    (∀ y t, 0 < remains (field.power x) (field.power y) n t ↔
      t < n * pressure (field.power x) (field.power y)) ∧
    (∀ t, III.Passive (residual field x n t) ∧ ¬ III.Active (residual field x n t)) ∧
    ∀ bound, ∃ y, y ≠ x ∧ bound < pressure (field.power x) (field.power y) ∧
      ∀ t, t ≤ bound → 0 < remains (field.power x) (field.power y) n t := by
  have persists (bound : Nat) : ∃ y, y ≠ x ∧ bound < pressure (field.power x) (field.power y) ∧
      ∀ t, t ≤ bound → 0 < remains (field.power x) (field.power y) n t := by
    obtain ⟨y, ne, more⟩ := margin field x bound
    have high : bound < pressure (field.power x) (field.power y) := by unfold pressure; omega
    refine ⟨y,ne,high,fun t early => ?_⟩
    rw [remains, accumulated]
    have atLeast := Nat.mul_le_mul_right (pressure (field.power x) (field.power y)) exposed
    rw [Nat.one_mul] at atLeast
    omega
  refine ⟨fun y t => by rw [remains, accumulated]; omega, fun t => ?_, persists⟩
  obtain ⟨y,_,_,felt⟩ := persists t
  have passive : III.Passive (residual field x n t) := by
    refine ⟨x,y,rfl,?_⟩
    change remains _ _ _ _ ≠ remains _ _ _ _
    have nil : remains (field.power x) (field.power x) n t = 0 := by
      simp [remains, accumulated, pressure]
    rw [nil]
    exact Nat.ne_of_lt (felt t (Nat.le_refl _))
  exact ⟨passive,(reportLimits _ passive).1⟩

def oneExposure : Course := fun i j => remains i j 1

theorem singleShift : Shift oneExposure := by
  intro i j
  funext t
  simp [oneExposure,remains,accumulated,pressure]

theorem singleMono : MonotoneOutside oneExposure := by
  intro i j k le t
  simp only [oneExposure,remains,accumulated,Nat.one_mul,pressure]
  omega

theorem decayWins (x : X) (activity : Nat → Nat) (bounded : ∀ t, activity t ≤ field.power x)
    (horizon : Nat) : ∃ y, y ≠ x ∧ ∀ t, t ≤ horizon →
      activity t < remains (field.power x) (field.power y) 1 t := by
  have all : PersistsAbove field oneExposure x := by
    apply (dominatesIff field oneExposure singleShift singleMono x).mpr
    intro t
    refine ⟨field.power x + t + 1,?_⟩
    simp only [oneExposure,remains,accumulated,Nat.one_mul,pressure]
    omega
  obtain ⟨y,ne,gt⟩ := all horizon
  exact ⟨y,ne,fun t early => gt t early _ (bounded t)⟩

end Ethica.Proofs.IV
