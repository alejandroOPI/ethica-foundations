import Ethica.Proofs.Strength
import Ethica.Proofs.Exposure

namespace Ethica.Proofs.IV

open PartIII PartIV Affect

variable {S X O V A W Act : Type} (field : Field X)

def Checks (r a : Impulse) := Overcomes r a ∨ balance a + balance r = 0

theorem opposingImpulses (r a : Impulse) (felt : 0 < a.force) :
    (Checks r a ↔ r.direction ≠ a.direction ∧ a.force ≤ r.force) ∧
    (Overcomes r a ↔ r.direction ≠ a.direction ∧ a.force < r.force) := by
  refine ⟨?_, e4p7 _ _⟩
  obtain ⟨d, _⟩ := r
  obtain ⟨v, n⟩ := a
  change 0 < n at felt
  cases d <;> cases v <;> simp [Checks, balance, e4p7] <;> omega

def Valued (a : Impulse) (perceived : Bool) (direction : Bool) :=
  0 < a.force ∧ judgment perceived a = some direction

theorem balanceIff (a : Impulse) (perceived : Bool) :
    (Valued a perceived true ↔ perceived = true ∧ 0 < balance a) ∧
    (Valued a perceived false ↔ perceived = true ∧ balance a < 0) := by
  obtain ⟨d, n⟩ := a
  cases d <;> cases perceived <;> simp [Valued, judgment, balance] <;> omega

section Appraisal

variable {c : III.Scene X} (e : II.Experience c.viewer S) (image : S → X)

/-- The image describes the apparent effect of retaining the object.
Only that represented effect is evaluated. -/
def shift (b : Bool) (score : X → Nat) (base x : X) :=
  if b then score base < score x else score x < score base

def evaluates (b : Bool) :=
  III.knows (II.Reflection e) e.here fun t =>
    e.occurs t c.event ∧ shift b c.a.body c.a.neutral (image t)

def conscious (b : Bool) :=
  II.Reflection e e.here (c.a.ideas.idea (c.a.ideas.idea c.event)) ∧
    shift b c.a.mind c.a.neutral (c.option true)

theorem consciousJudgment (here : image e.here = c.option true)
    (represented : PartII.Determines e.signal image) (b : Bool) :
    evaluates (c := c) e image b ↔ conscious (c := c) e b := by
  have order : shift b c.a.body c.a.neutral (c.option true) ↔
      shift b c.a.mind c.a.neutral (c.option true) := by
    have paired := III.parallelScales c.a.toMeasures c.a.neutral (c.option true)
    cases b
    · exact paired.2.1
    · exact paired.1
  constructor
  · intro known
    have now := (known e.here rfl).2
    rw [here] at now
    exact ⟨(II.reflectionReport e c.a.ground c.occurs).2.2, order.mp now⟩
  · intro felt t same
    have eq := (II.reflectionIff e _ _).mp same
    have occur := (II.recoverForm c.a.ideas (e.signal t) _).mp (same ▸ felt.1)
    refine ⟨(e.report t _).mp occur, ?_⟩
    rw [← represented _ _ eq, here]
    exact order.mpr felt.2

end Appraisal

def vivid (base : Nat) (links : List X) := base * links.length

theorem presentSalience (base : Nat) (felt : 0 < base) (links : List X) (cue : X) :
    vivid base links < vivid base (cue :: links) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) felt

theorem datedSalience (base : Nat) (felt : 0 < base) (links : List X) (near far : Nat)
    (before : near < far) (visible : near < links.length) :
    vivid base (links.drop far) < vivid base (links.drop near) := by
  unfold vivid
  exact Nat.mul_lt_mul_of_pos_left (by simp only [List.length_drop]; omega) felt

theorem modalSalience (base : Nat) (felt : 0 < base) (common : List X) (proofs : List X)
    (support : proofs ≠ []) :
    vivid base common < vivid base (proofs ++ common) := by
  have pos := List.length_pos_iff.mpr support
  exact Nat.mul_lt_mul_of_pos_left (by rw [List.length_append]; omega) felt

theorem possibleSalience (base : Nat) (felt : 0 < base) (common : List X) (cause : X) :
    vivid base common < vivid base ([cause] ++ common) :=
  modalSalience base felt common _ (by simp)

theorem memorySalience (base : Nat) (felt : 0 < base) (common : List X) (memory : X) :
    vivid base common < vivid base (memory :: common) :=
  presentSalience base felt common memory

theorem truthWithoutForce (knowledge passion : Impulse) (felt : 0 < passion.force)
    (checks : Checks knowledge passion) : 0 < knowledge.force :=
  Nat.lt_of_lt_of_le felt (((opposingImpulses knowledge passion felt).1.mp checks).2)

section Rivals

/-- The judgment and the competing affect use a common positive
responsiveness. Direction is independent of intensity. -/
def pull (k : Nat) (b : Bool) (v : Nat) : Impulse :=
  ⟨b,(III.scale k (if b then positive v else negative v)).desire⟩

theorem pullForce (k b v) : (pull k b v).force = k*v := by
  cases b <;> simp [pull,III.scale,desire,positive,negative]

theorem strongerPull {k : Nat} (pos : 0 < k) (b d : Bool) (u v : Nat) (gt : u < v) :
    (pull k b u).force < (pull k d v).force := by
  apply III.scaledDesire pos
  cases b <;> cases d <;> simpa [positive,negative,desire]

def feltChange (c : III.Scene X) (b : Bool) :=
  if b then c.a.mind (c.option true) - c.a.mind c.a.neutral
  else c.a.mind c.a.neutral - c.a.mind (c.option true)

/-- Which series of contacts can occur and which way the resulting
desire points. A large power alone fixes neither. -/
structure Encounters (Y : Type) where
  possible : Y → Y → Nat → Prop
  direction : Y → Y → Nat → Bool

variable {A' W' Y : Type} {f : I.Frame Y A' W'} {i : II.Ideas f}
  (m : II.Mind i) (p : Field Y) (a : Encounters Y)

def OppositionRange (b : Bool) :=
  ∀ limit, ∃ y e n, Contact m y e ∧ a.possible y e n ∧ a.direction y e n ≠ b ∧
    limit < trace (p.power m.body) (p.power y) n

def rival (k : Nat) (y e : Y) (n : Nat) :=
  pull k (a.direction y e n) (trace (p.power m.body) (p.power y) n)

/-- Distinguish rival desires by force. Even a fixed source can
produce more than one desire. -/
def ManyChecks (k : Nat) (wish : Impulse) :=
  ∀ bound, ∃ y e n, Contact m y e ∧ a.possible y e n ∧
    Overcomes (rival m p a k y e n) wish ∧ bound < (rival m p a k y e n).force

theorem rangeIff {k : Nat} (pos : 0 < k) (b : Bool) (v : Nat) (felt : 0 < v) :
    ManyChecks m p a k (pull k b v) ↔ OppositionRange m p a b := by
  have live : 0 < (pull k b v).force := by rw [pullForce]; exact Nat.mul_pos pos felt
  constructor
  · intro many limit
    obtain ⟨y,e,n,hit,possible,win,high⟩ := many (k*limit)
    refine ⟨y,e,n,hit,possible,((opposingImpulses _ _ live).2.mp win).1,?_⟩
    unfold rival at high
    rw [pullForce] at high
    exact (Nat.mul_lt_mul_left pos).mp high
  · intro range bound
    obtain ⟨y,e,n,hit,possible,opposite,high⟩ := range (v+bound)
    refine ⟨y,e,n,hit,possible,((opposingImpulses _ _ live).2.mpr
      ⟨opposite,strongerPull pos b _ v _ (by omega)⟩),?_⟩
    unfold rival
    rw [pullForce]
    exact Nat.lt_of_lt_of_le (by omega : bound < trace _ _ n) (Nat.le_mul_of_pos_left _ pos)

/-- IV.15. Under veridical identification of the object of appraisal,
IV.8 supplies the sign of a nonzero felt change. The exact condition
for arbitrarily strong contrary desires concerns available contacts. -/
theorem rivalsIff {c : III.Scene X} (e : II.Experience c.viewer S) (image : S → X)
    (here : image e.here = c.option true)
    (represented : PartII.Determines e.signal image) (b : Bool)
    (value : evaluates (c := c) e image b) (powers : Field c.a.Entity)
    (contacts : Encounters c.a.Entity) {k : Nat} (pos : 0 < k) :
    conscious (c := c) e b ∧ 0 < (pull k b (feltChange c b)).force ∧
    (ManyChecks c.viewer powers contacts k (pull k b (feltChange c b)) ↔
      OppositionRange c.viewer powers contacts b) := by
  have feeling := (consciousJudgment (c := c) e image here represented b).mp value
  have vivid : 0 < feltChange c b := by
    have change := feeling.2
    cases b <;> exact Nat.sub_pos_of_lt change
  exact ⟨feeling,by rw [pullForce]; exact Nat.mul_pos pos vivid,
    rangeIff _ _ _ pos b _ vivid⟩

theorem repeated {y e : Y} (hit : Contact m y e) (high : p.power m.body < p.power y)
    (b : Bool) (available : ∀ n, 0 < n → a.possible y e n ∧ a.direction y e n ≠ b) :
    OppositionRange m p a b := by
  intro limit
  obtain ⟨yes,opposite⟩ := available (limit+1) (Nat.zero_lt_succ _)
  refine ⟨y,e,limit+1,hit,yes,opposite,?_⟩
  rw [accumulated]
  exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt high)

theorem varied (b : Bool) (access : ∀ z, ∃ y e, Contact m y e ∧ p.power z ≤ p.power y ∧
    a.possible y e 1 ∧ a.direction y e 1 ≠ b) : OppositionRange m p a b := by
  intro limit
  obtain ⟨z,_,large⟩ := margin p m.body limit
  obtain ⟨y,e,hit,high,yes,opposite⟩ := access z
  refine ⟨y,e,1,hit,yes,opposite,?_⟩
  rw [accumulated,Nat.one_mul]
  unfold pressure
  omega

/-- Unbounded force is equivalent to escaping every finite list of
forces. No requirement that the rival sources also be distinct. -/
theorem manyIff (k : Nat) (wish : Impulse) :
    ManyChecks m p a k wish ↔ ∀ xs : List Nat, ∃ y e n, Contact m y e ∧ a.possible y e n ∧
      Overcomes (rival m p a k y e n) wish ∧ (rival m p a k y e n).force ∉ xs := by
  constructor
  · intro many xs
    have bound (ys : List Nat) : ∀ v, v ∈ ys → v ≤ ys.sum := by
      induction ys with
      | nil => simp
      | cons u ys ih =>
        intro v mem
        rw [List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | old
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih _ old) (Nat.le_add_left _ _)
    obtain ⟨y,e,n,hit,ok,win,high⟩ := many xs.sum
    exact ⟨y,e,n,hit,ok,win,fun mem => Nat.not_le_of_gt high (bound _ _ mem)⟩
  · intro fresh bound
    obtain ⟨y,e,n,hit,ok,win,miss⟩ := fresh (List.range (bound+1))
    exact ⟨y,e,n,hit,ok,win,Nat.lt_of_not_ge fun le =>
      miss (List.mem_range.mpr (Nat.lt_succ_of_le le))⟩

/-- When encounters happen only once, unbounded opposing strength
requires access to arbitrarily powerful sources of that sign. -/
theorem onceIff (b : Bool) (once : ∀ y e n, a.possible y e n → n = 1) :
    OppositionRange m p a b ↔ ∀ z, ∃ y e, Contact m y e ∧ p.power z ≤ p.power y ∧
      a.possible y e 1 ∧ a.direction y e 1 ≠ b := by
  refine ⟨fun high z => ?_,varied m p a b⟩
  obtain ⟨y,e,n,hit,ok,opposite,large⟩ := high (p.power z)
  have eq := once y e n ok
  subst n
  rw [accumulated,Nat.one_mul] at large
  unfold pressure at large
  exact ⟨y,e,hit,by omega,ok,opposite⟩

/-- Two sufficient routes. The first compares distinct available
sources as in IV.3. The second needs only one stronger source,
together with the law of additive exposure. -/
def RivalAccess (b : Bool) :=
  (∀ z, ∃ y e, Contact m y e ∧ p.power z ≤ p.power y ∧
    a.possible y e 1 ∧ a.direction y e 1 ≠ b) ∨
  (∃ y e, Contact m y e ∧ p.power m.body < p.power y ∧
    ∀ n, 0 < n → a.possible y e n ∧ a.direction y e n ≠ b)

theorem manySources {c : III.Scene X} (e : II.Experience c.viewer S) (image : S → X)
    (here : image e.here = c.option true)
    (represented : PartII.Determines e.signal image) (b : Bool)
    (value : evaluates (c := c) e image b) (powers : Field c.a.Entity)
    (contacts : Encounters c.a.Entity) {k : Nat} (pos : 0 < k)
    (access : RivalAccess c.viewer powers contacts b) :
    conscious (c := c) e b ∧ 0 < (pull k b (feltChange c b)).force ∧
    ManyChecks c.viewer powers contacts k (pull k b (feltChange c b)) := by
  obtain ⟨seen,high,test⟩ := rivalsIff (c := c) e image here represented b value powers contacts pos
  refine ⟨seen,high,test.mpr ?_⟩
  rcases access with many | ⟨y,event,hit,more,repeatable⟩
  · exact varied _ _ _ _ many
  · exact repeated _ _ _ hit more b repeatable

end Rivals

theorem abstractRivals (x : X) (original : Impulse) (felt : 0 < original.force) :
    ∀ margin, ∃ y, y ≠ x ∧ Checks ⟨!original.direction, pressure (field.power x) (field.power y)⟩
      original ∧ original.force + margin < pressure (field.power x) (field.power y) := by
  intro extra
  obtain ⟨y,ne,large⟩ := margin field x (original.force + extra)
  have strong : original.force + extra < pressure (field.power x) (field.power y) := by
    unfold pressure; omega
  refine ⟨y, ne, ((opposingImpulses _ _ felt).1).mpr ⟨?_, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt strong)⟩, strong⟩
  simp

theorem vulnerability {low high : Nat} (gap : low < high) :
    ∃ rival, Overcomes rival ⟨true, low⟩ ∧ ¬ Overcomes rival ⟨true, high⟩ :=
  ⟨⟨false, high⟩, (e4p7 _ _).mpr ⟨by simp, gap⟩,
    fun h => Nat.lt_irrefl _ ((e4p7 _ _).mp h).2⟩

theorem discountedWish (base : Nat) (felt : 0 < base) (links : List X) (near far : Nat)
    (before : near < far) (visible : near < links.length) :
    ∃ r, Overcomes r ⟨true, vivid base (links.drop far)⟩ ∧
      ¬ Overcomes r ⟨true, vivid base (links.drop near)⟩ :=
  vulnerability (datedSalience base felt links near far before visible)

theorem contingentWish (base : Nat) (felt : 0 < base) (common : List X) (cause : X) :
    ∃ r, Overcomes r ⟨true, vivid base common⟩ ∧
      ¬ Overcomes r ⟨true, vivid base (cause :: common)⟩ :=
  vulnerability (possibleSalience base felt common cause)

/-- Compare equally intense, oppositely directed stimuli from a
common baseline. Responsiveness scales with the power available
after the transition. Raw feeling by itself would give a tie. -/
def drive (c : III.Scene X) (a : Affect) :=
  (III.scale (c.a.mind (c.option true)) a).desire

theorem uniformDrive (up down : III.Scene X) (gain : up.gain) (loss : down.loss)
    (equal : up.a.mind up.a.neutral = down.a.mind down.a.neutral)
    {k : Nat} (felt : 0 < k) :
    (negative k).desire = (positive k).desire ∧ drive down (negative k) < drive up (positive k) := by
  have rise := (III.parallelScales up.a.toMeasures _ _).1.mp gain
  have fall := (III.parallelScales down.a.toMeasures _ _).1.mp loss
  rw [equal] at rise
  have more := III.scaledDesire felt (negative (down.a.mind (down.option true)))
    (positive (up.a.mind (up.option true))) (by
      simpa [negative, positive, desire] using Nat.lt_trans fall rise)
  simp [drive, III.scale, desire, negative, positive, Nat.mul_comm] at more ⊢
  exact more

open III.Recruitment

/-- Pair the first gain with the first loss, and so on. The
contribution of an act is fixed at the step it answers. -/
theorem pairedWork (s : III.Scene X) (n : Nat) (felt : 0 < n) :
    work s false n < work s true n := by
  induction n with
  | zero => omega
  | succ k ih =>
    have prior : work s false k ≤ work s true k := by
      cases k with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_of_lt (ih (Nat.succ_pos k))
    rw [work,work]
    exact Nat.add_lt_add_of_le_of_lt prior (s.a.mindScale _ _ (by simp; omega))

/-- IV.18. The two encounters start from the same condition of
the same subject and cross equally many tests in opposite directions. -/
theorem pairedSteps {M : Type} (r : III.Recruitment c M) {prod : I.Production c.a.frame}
    (laws : III.Embodiment r.life r.order prod) (up down : X)
    (gain : c.a.body c.a.neutral < c.a.body up) (loss : c.a.body down < c.a.body c.a.neutral)
    (relief : c.restores) (equal : span c true up = span c false down)
    (retain : r.separate true up) (restore : r.separate false down) :
    III.Capacity (r.engaged true up) (span c true up) ∧
    III.Capacity (r.engaged false down) (span c false down) ∧
    work c false (span c false down) < work c true (span c true up) := by
  have joy := (III.parallelScales c.a.toMeasures _ _).1.mp gain
  have pain := (III.parallelScales c.a.toMeasures _ _).1.mp loss
  refine ⟨r.measure laws true up (Nat.sub_pos_of_lt joy) (by simp) retain,
    r.measure laws false down (Nat.sub_pos_of_lt pain) (fun _ => relief) restore,?_⟩
  rw [← equal]
  exact pairedWork c _ (Nat.sub_pos_of_lt ((III.scaleComparison c.a.bodyScale _ _).mp gain))

/-- A rival reading charges every act at the final power. In
linear units the force of a loss of k from N is k times (N-k). -/
def finalForce (base k : Nat) := k * (base - k)

theorem finalForceOrder {base a b : Nat} (more : a < b) (possible : b ≤ base) :
    finalForce base a < finalForce base b ↔ a + b < base := by
  have gap : 0 < b-a := Nat.sub_pos_of_lt more
  have split : base-a = (base-b) + (b-a) := by omega
  have factor : b * (base-b) = a * (base-b) + (b-a) * (base-b) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt more)]
  unfold finalForce
  rw [split,factor,Nat.mul_add,Nat.add_lt_add_iff_left,Nat.mul_comm a (b-a),
    Nat.mul_lt_mul_left gap]
  omega

theorem directionByImage {c : III.Scene X} (e : II.Experience c.viewer S) (image : S → X)
    (here : image e.here = c.option true)
    (represented : PartII.Determines e.signal image) (r : III.Means c)
    (back : r.analyzed) (b : Bool) (relief : b = false → c.restores)
    (value : evaluates (c := c) e image b) :
    (if b then c.affirms else c.denies) ∧ (r.tries b ↔ r.imagined b) := by
  have felt := ((consciousJudgment (c := c) e image here represented b).mp value).2
  have paired := III.parallelScales c.a.toMeasures c.a.neutral (c.option true)
  have motive : c.motive b := by
    cases b
    · exact ⟨paired.2.1.mpr felt,relief rfl⟩
    · exact paired.1.mpr felt
  have effort : (if b then c.affirms else c.denies) ∧ c.a.effort (c.option b) := by
    cases b
    · have move := (III.reliefOption c motive.1 motive.2).1
      exact ⟨move,move.1⟩
    · have move := III.gainOption c motive
      exact ⟨move,move.1⟩
  exact ⟨effort.1,fun tryIt => (r.effortIff back effort.2).mp tryIt,
    fun route => (III.representedMeans r back b motive route).2⟩

theorem minimumForce {e f a b : Nat} (effort : e < f) (ability : a < b) :
    capacity e a < capacity f b := by unfold capacity; omega

def Aims (plans : X → Prop) (goal : X → Prop) :=
  (∃ x, plans x) ∧ ∀ x, plans x → goal x

theorem lifePlans (plans living blessed : X → Prop) (needs : ∀ x, blessed x → living x)
    (wish : Aims plans blessed) : Aims plans living :=
  ⟨wish.1, fun x chosen => needs x (wish.2 x chosen)⟩

def Earlier (a b : X → Prop) := (∀ x, b x → a x) ∧ ∃ x, a x ∧ ¬ b x

variable {N H Rule : Type} {world : World X} {f : I.Frame X A W} {p : I.Production f}
  {o : I.Order f H Rule} {l : III.Life world S Act} (d : III.Dynamics l o N)

/-- IV D8 reads virtue as power exercised from one's own laws.
Test the whole disposition, including its response to partners. -/
def ownPower (x : X) (n : N) :=
  ∀ c, III.Exercise d x c (d.response n c)

theorem priorityOfEffort (b : III.Embodiment l o p) (x : X) :
    ownPower d x = III.Striving d x ∧
    ¬ Earlier (ownPower d x) (III.Striving d x) := by
  have same : ownPower d x = III.Striving d x := by
    funext n
    apply propext
    rw [III.strivingProfile d b]
    constructor
    · intro acts
      exact funext fun c => ((III.determinedExercise d b _ _ _).mp (acts c)).symm
    · intro same c
      exact (III.determinedExercise d b _ _ _).mpr (congrFun same c).symm
  refine ⟨same, ?_⟩
  rw [same]
  rintro ⟨_, n, yes, no⟩
  exact no yes

theorem passiveReport (j : II.Judgment S O V) (unclear : ¬ II.Adequate j) :
    ¬ III.Active j ∧ III.Passive j :=
  ⟨fun active => unclear ((III.reportIff j).1.mp active), (III.fromReport j).2 unclear⟩

theorem rationalSurvival {T : Type} {world : World X} (l : III.Life world S Act) (j : II.Judgment T O V)
    (x : X) (a : Act) :
    (III.Active j ∧ l.internal x a) ↔ (II.Adequate j ∧ III.Safeguard l x a) := by
  rw [III.internalPreservation, (III.reportIff j).1]

/-- The response actually prescribed in a given history,
including what the subject would contribute with each partner. -/
def disposition (x : X) (n : N) (w : H) :=
  ∃ rule, o.acts w x rule ∧ d.perform rule = d.response n

/-- Test an alleged motivating ground by withdrawing the purpose.
Holding the subject's nature fixed does not fix the chosen partner. -/
def decisive (purpose effort : H → Prop) :=
  ∃ w v, purpose w ∧ ¬ purpose v ∧ effort w ∧ ¬ effort v

theorem instrumentalSurvival (b : III.Embodiment l o p) (x : X) :
    (∀ n w, disposition d x n w ↔ III.Striving d x n) ∧
    (∀ purpose n, ¬ decisive purpose (disposition d x n)) ∧
    ∀ endInView : S → Prop, (∃ s, l.alive x s ∧ ¬ endInView s) →
      ∀ n, ownPower d x n → ∃ s, III.Continues d x n s ∧ ¬ endInView s := by
  obtain ⟨_,_,rules⟩ := I.uniqueActions b.ground p o b.real
  have fixed (n w) : disposition d x n w ↔ III.Striving d x n := by
    constructor
    · rintro ⟨rule,given,eq⟩
      rw [← (priorityOfEffort d b x).1]
      exact fun c => ⟨w,rule,given,congrFun eq c⟩
    · intro strive
      obtain ⟨rule,determined,_⟩ := rules w x
      refine ⟨rule,determined.1,?_⟩
      rw [(III.strivingProfile d b x n).mp strive,((o.rule w x rule).mp determined.1).2]
      exact (d.nature _ x (o.divine w)).symm
  refine ⟨fixed,?_,?_⟩
  · rintro purpose n ⟨w,v,_,_,acted,stopped⟩
    exact stopped ((fixed n v).mpr ((fixed n w).mp acted))
  · rintro endInView ⟨s,alive,absent⟩ n power
    rw [(priorityOfEffort d b x).1] at power
    exact ⟨s,(III.continuesProfile d b x n s).mpr
      ⟨alive,(III.strivingProfile d b x n).mp power⟩,absent⟩

def Refines (fine coarse : S → O) := ∀ x y, fine x = fine y → coarse x = coarse y

end Ethica.Proofs.IV
