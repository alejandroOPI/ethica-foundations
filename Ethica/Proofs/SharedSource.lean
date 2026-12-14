import Ethica.Proofs.EmbodimentAudit

namespace Ethica.Proofs.II.SharedSource
open I ModeIdentity AnswerOrder III.EssentialInputs PartII
variable {X A W Act K D : Type} {f : Frame X A W} {g : X}
  {r : Reading f} {m : Mechanism f Act K D}

/-- Compare the same two assignments on both sides, including any
variation of the source. This changes the comparison in SameTests,
which replaces the source by one common row only on the ideal side. -/
def Paired (r : Reading f) (m : Mechanism f Act K D) :=
  ∀ g, Root f g → ∀ x k v w,
    m.answer g x k (pull r.idea v) = m.answer g x k (pull r.idea w) ↔
    m.answer g (r.idea x) k v = m.answer g (r.idea x) k w

/-- Unlike ClosedCopy this includes the substantial input. -/
def Incoming (r : Reading f) :=
  ∀ u x, f.cause u (r.idea x) ↔ ∃ z, r.idea z = u ∧ f.cause z x

theorem sensitivity (law : Paired r m) (u x : X) (j k : K) :
    sensitive m (u,j) (r.idea x,k) ↔
      ∃ z, r.idea z = u ∧ sensitive m (z,j) (x,k) := by
  constructor
  · rintro ⟨s,rs,v,w,same,diff⟩
    have ne := mt (law s rs x k v w).mp diff
    have hit : r.idea (r.object u) = u := by
      apply Classical.byContradiction
      intro outside
      apply ne
      have agree : pull r.idea v = pull r.idea w := by
        funext z h
        apply same
        intro e
        have atU : r.idea z = u := congrArg Prod.fst e
        exact outside (by rw [← atU,r.faithful])
      rw [agree]
    refine ⟨r.object u,hit,s,rs,pull r.idea v,pull r.idea w,?_,ne⟩
    intro z h no
    exact same _ _ fun eq => no (Prod.ext
      ((r.faithful z).symm.trans (congrArg r.object (congrArg Prod.fst eq))) (Prod.mk.inj eq).2)
  rintro ⟨z,rfl,s,rs,v,w,same,diff⟩
  refine ⟨s,rs,push r.idea r.object v,push r.idea r.object w,?_,?_⟩
  · intro y h apart
    unfold push
    split
    · rename_i hit
      exact same _ _ fun e => apart (Prod.ext
        (hit.symm.trans (congrArg r.idea (congrArg Prod.fst e))) (Prod.mk.inj e).2)
    rfl
  intro eq
  have yes := (law s rs x k _ _).mpr eq
  rw [cancel r.faithful,cancel r.faithful] at yes
  exact diff yes

theorem incoming (law : Paired r m) (effective : Effective m) : Incoming r := by
  intro u x
  constructor
  · intro edge
    obtain ⟨j,k,hit⟩ := effective _ _ edge
    obtain ⟨z,eq,used⟩ := (sensitivity law u x j k).mp hit
    exact ⟨z,eq,m.causal _ _ (necessary used)⟩
  rintro ⟨z,eq,edge⟩
  obtain ⟨j,k,hit⟩ := effective _ _ edge
  exact m.causal _ _ (necessary ((sensitivity law u x j k).mpr ⟨z,eq,hit⟩))

theorem paths (copy : Incoming r) (x y : X) :
    Path f.cause x y ↔ Path f.cause (r.idea x) (r.idea y) := by
  have back {u v} (path : Path f.cause u v) :
      ∀ y, r.idea y = v → ∃ x, r.idea x = u ∧ Path f.cause x y := by
    induction path with
    | @edge a b edge =>
      rintro y rfl
      obtain ⟨x,eq,e⟩ := (copy a y).mp edge
      exact ⟨x,eq,.edge e⟩
    | @step a b c edge _ ih =>
      intro y ey
      obtain ⟨z,rfl,rest⟩ := ih y ey
      obtain ⟨x,eq,e⟩ := (copy a z).mp edge
      exact ⟨x,eq,.step e rest⟩
  refine ⟨map_path r.idea _ _ (fun a b e => (copy _ _).mpr ⟨a,rfl,e⟩),fun p => ?_⟩
  obtain ⟨z,eq,e⟩ := back p y rfl
  have same : z = x := (r.faithful z).symm.trans ((congrArg r.object eq).trans (r.faithful x))
  exact same ▸ e

theorem cost (h : Ground f) :
    (∃ l : Mechanism f Prop Unit Prop, Effective l ∧ Paired r l) ↔ Incoming r := by
  refine ⟨fun ⟨_,eff,law⟩ => incoming law eff, fun copy =>
    ⟨_,active h (fun _ => True),?_⟩⟩
  intro s _ x k v w
  have compare (a : Table X Unit Prop) :
      (∃ z, f.cause z x ∧ pull r.idea a z () True) ↔
        ∃ u, f.cause u (r.idea x) ∧ a u () True := by
    constructor
    · rintro ⟨z,e,yes⟩
      exact ⟨_,(copy _ _).mpr ⟨z,rfl,e⟩,yes⟩
    rintro ⟨u,e,yes⟩
    obtain ⟨z,rfl,edge⟩ := (copy u x).mp e
    exact ⟨z,edge,yes⟩
  simp only [anyCause,propext (compare v),propext (compare w)]

/-- The two readings put opposite requirements on exactly one
individual when closed copying of modal inputs is held fixed. -/
theorem sourceCost (h : Ground f) (p : Production f) (rt : Root f g) :
    Incoming r ↔ r.idea g = g ∧ ClosedCopy f r.idea := by
  obtain ⟨a,ra,causes⟩ := I.p18 h p
  rw [rt.1.2 _ ra.1.1.1] at causes
  constructor
  · intro copy
    obtain ⟨x,eq,edge⟩ := (copy g g).mp (causes (r.idea g)).1
    have e : x = g := Classical.byContradiction fun ne => I.p6 f h.cognition rt.1.1.1 ne edge
    exact ⟨e ▸ eq,fun u x _ => copy u x⟩
  rintro ⟨fixed,copy⟩ u x
  by_cases sub : Substance f u
  · rw [rt.1.2 u sub]
    exact iff_of_true (causes _).1 ⟨g,fixed,(causes _).1⟩
  exact copy u x sub

theorem exclusive (h : Ground f) (p : Production f) (rt : Root f g)
    (law : Paired r m) (eff : Effective m) :
    r.idea g = g ∧ ¬ ∃ l : Mechanism f Prop Unit Prop, Effective l ∧ SameTests r.idea l := by
  have fix := ((sourceCost h p rt).mp (incoming law eff)).1
  exact ⟨fix,fun old => ((EmbodimentAudit.actCost h p rt).mp old).1 fix⟩

open JointFoundation PrivationTests

theorem literalLaw (l : Mechanism F Act K D) : Paired literal l :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem namedFails : ¬ Incoming (named sight) :=
  fun copy => (by decide : sight.idea 0 ≠ 0) ((sourceCost foundation production rooted).mp copy).1

/-- The positive modes of the joint frame are linearly ordered by
causation. A complete copy can shift the start of this order, but
cannot skip a position above it. -/
theorem shift {d : Reading F} (copy : Incoming d) :
    d.idea 0 = 0 ∧ ∀ n, d.idea (n+1) = d.idea 1 + n := by
  have fixed := ((sourceCost foundation production rooted).mp copy).1
  have inj : Function.Injective d.idea :=
    fun _ _ eq => (d.faithful _).symm.trans ((congrArg d.object eq).trans (d.faithful _))
  have pos (n : Nat) (hn : 0 < n) : d.idea n ≠ 0 :=
    fun eq => (Nat.ne_of_gt hn) (inj (eq.trans fixed.symm))
  have mono (a b : Nat) (ha : 0 < a) (lt : a < b) : d.idea a < d.idea b :=
    ((copy _ _).mpr ⟨b,rfl,.inr ⟨Nat.ne_of_gt ha,lt⟩⟩).resolve_left
      (pos b (by omega)) |>.2
  refine ⟨fixed,fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt := mono (n+1) (n+2) (by omega) (by omega)
    have step : F.cause (d.idea (n+1)+1) (d.idea (n+1)) :=
      .inr ⟨pos _ (by omega),Nat.lt_succ_self _⟩
    obtain ⟨z,eq,edge⟩ := (copy _ _).mp step
    have other : z ≠ 0 := by
      intro e
      rw [e,fixed] at eq
      omega
    have greater : n+1 < z := (edge.resolve_left other).2
    have upper : d.idea (n+2) ≤ d.idea z :=
      if hit : n+2 = z then by rw [hit]; exact Nat.le_refl _ else Nat.le_of_lt (mono _ _ (by omega) (by omega))
    change d.idea (n+2) = d.idea 1 + (n+1)
    omega

theorem rigidity {d : Reading F} (copy : Incoming d) (body : Nat) (mode : body ≠ 0)
    (same : d.idea body = body) : ∀ x, d.idea x = x := by
  obtain ⟨zero,all⟩ := shift copy
  cases body with
  | zero => contradiction
  | succ n =>
    have hit := all n
    rintro (_|x)
    · exact zero
    have := all x
    omega

/-- Effective inputs require simultaneous availability of every
cause of an exercising actor. A date with 1 but without 2 rules
this out on the original joint calendar. -/
theorem oldCalendar {Act K D : Type} (t : History F (Bool × Bool) Act)
    (l : Mechanism F Act K D) (work : DatedExercise calendar t l) : ¬ Effective l := by
  intro eff
  obtain ⟨a,act⟩ := (work.dates 1 false false).mp (.inl (by decide))
  obtain ⟨j,k,s⟩ := eff 2 1 (.inr ⟨by decide,show 1 < 2 by decide⟩)
  have supply := work.supply _ _ _ act k 2 j (necessary s)
  have here := (work.dates 2 false false).mpr supply
  change 2 ≤ 1 ∨ false = true ∨ (false = true ∧ 3 ≤ 2) at here
  simp at here

end Ethica.Proofs.II.SharedSource
