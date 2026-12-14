import Ethica.Proofs.Striving
import Ethica.Proofs.Outlook
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open PartIII

variable {X M : Type} {c : Scene X}

theorem finiteCapacity {items : M → Prop} (xs : List M) (all : ∀ a, items a → a ∈ xs) :
    ∃ n, Capacity items n := by
  have bound (k) (fit : Fits items k) : k ≤ xs.length := by
    obtain ⟨f,ok,inj⟩ := fit
    have nodup : ((List.finRange k).map f).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange k)
    have sub : (List.finRange k).map f ⊆ xs := by
      intro a mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact all _ (ok i)
    simpa using nodup.length_le_of_subset sub
  generalize xs.length = n at bound
  induction n with
  | zero => exact ⟨0,⟨Fin.elim0,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩,bound⟩
  | succ n ih =>
    by_cases full : Fits items (n+1)
    · exact ⟨_,full,bound⟩
    apply ih
    intro k ok
    have := bound k ok
    have ne : k ≠ n+1 := fun h => full (h ▸ ok)
    omega

namespace Scene

variable (s : Scene X)

def magnitude (b : Bool) (x : X) :=
  if b then (s.transition s.a.neutral x).joy else (s.transition s.a.neutral x).pain

/-- Which tests for the power to be modified have changed their answers? -/
def affected (b : Bool) (x : X) (i : Nat) :=
  if b then Fits (s.activity x) i ∧ ¬ Fits (s.activity s.a.neutral) i
  else Fits (s.activity s.a.neutral) i ∧ ¬ Fits (s.activity x) i

theorem affectedIff (b : Bool) (x : X) (i : Nat) :
    s.affected b x i ↔ if b then s.a.events s.a.neutral < i ∧ i ≤ s.a.events x
    else s.a.events x < i ∧ i ≤ s.a.events s.a.neutral := by
  cases b <;> simp [affected,activity,fitsIffCount (s.a.countBody _),and_comm]

theorem greaterChange (b : Bool) (x y : X) (felt : 0 < s.magnitude b x) :
    s.magnitude b x < s.magnitude b y ↔
    (∀ i, s.affected b x i → s.affected b y i) ∧
      ∃ i, s.affected b y i ∧ ¬ s.affected b x i := by
  have link (u v : X) : s.a.mind u < s.a.mind v ↔ s.a.events u < s.a.events v :=
    (parallelScales s.a.toMeasures u v).1.symm.trans (scaleComparison s.a.bodyScale _ _)
  have up := link s.a.neutral x
  have down := link x s.a.neutral
  have xy := link x y
  have yx := link y x
  cases b <;> simp only [magnitude,transition,affectedIff,ite_true,Bool.false_eq_true,ite_false]
    at felt ⊢
  · exact ⟨fun h => ⟨by intros; omega,s.a.events x,by omega⟩,by rintro ⟨_,i,_,_⟩; omega⟩
  · exact ⟨fun h => ⟨by intros; omega,s.a.events y,by omega⟩,by rintro ⟨_,i,_,_⟩; omega⟩

theorem directedEffort (b : Bool) (x : X) (felt : 0 < s.magnitude b x)
    (relief : b = false → s.restores) : s.a.effort (if b then x else s.option false) := by
  have paired := parallelScales s.a.toMeasures s.a.neutral x
  cases b with
  | true => exact pursueGain s.a (paired.1.mpr (Nat.lt_of_sub_pos felt))
  | false =>
    have drop := paired.2.1.mpr (Nat.lt_of_sub_pos felt)
    have ne : x ≠ s.option false := by
      intro eq
      rw [eq] at drop
      rcases relief rfl with same | higher
      · rw [same] at drop
        exact Nat.lt_irrefl _ drop
      · exact Nat.lt_asymm drop higher
    let loss : Scene X := { s with
      option := fun z => if z then x else s.option false
      different := ne }
    exact (reliefOption loss drop (relief rfl)).1.1

end Scene

/-- One fixed response to each setting. Different demands can confront
the same partner or call for the same move. The purpose of a move
(retaining or recovering power) is recorded independently. -/
structure Recruitment (c : Scene X) (M : Type) where
  State : Type
  History : Type
  Rule : Type
  Nature : Type
  world : World c.a.Entity
  life : Life world State M
  order : I.Order c.a.frame History Rule
  dynamics : Dynamics life order Nature
  setting : Bool → Nat → Option c.a.Entity
  serves : Bool → M → Prop

namespace Recruitment

variable (r : Recruitment c M) {p : I.Production c.a.frame}

def move (b : Bool) (i : Nat) :=
  r.dynamics.response (r.dynamics.essence c.viewer.body) (r.setting b i)

def engaged (b : Bool) (x : X) (a : M) :=
  c.a.effort (if b then x else c.option false) ∧ r.serves b a ∧
    ∃ i, c.affected b x i ∧ Exertion (profiles r.dynamics) c.viewer.body (r.setting b i) a

theorem engagedIff (laws : Embodiment r.life r.order p) (b : Bool) (x : X)
    (felt : 0 < c.magnitude b x) (relief : b = false → c.restores) (a : M) :
    r.engaged b x a ↔ r.serves b a ∧ ∃ i, c.affected b x i ∧ r.move b i = a := by
  have strives := (strivingMoves r.dynamics laws c.viewer.body _).mpr rfl
  have actual (i) : Exertion (profiles r.dynamics) c.viewer.body (r.setting b i) a ↔
      r.move b i = a := (strives.2.2 _ _).symm
  simp only [engaged,c.directedEffort b x felt relief,true_and,actual]

theorem finite (laws : Embodiment r.life r.order p) (b : Bool) (x : X) :
    ∃ n, Capacity (r.engaged b x) n := by
  have strives := (strivingMoves r.dynamics laws c.viewer.body _).mpr rfl
  apply finiteCapacity ((List.range (c.a.events x + c.a.events c.a.neutral + 1)).map (r.move b))
  rintro a ⟨_,_,i,hit,acts⟩
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,(strives.2.2 _ _).mpr acts⟩
  rw [c.affectedIff] at hit
  split at hit <;> omega

/-- A newly crossed level has a useful response distinct from every
response to an old level. No comparison of desires occurs here. -/
def fresh (b : Bool) (x y : X) :=
  ∃ i, c.affected b y i ∧ ¬ c.affected b x i ∧ r.serves b (r.move b i) ∧
    ∀ j, c.affected b x j → r.move b j ≠ r.move b i

end Recruitment

variable {p : I.Production c.a.frame}

/-- III.37 under the reading of strength as the breadth of directed
exertion. The exact condition also covers collisions between settings. -/
theorem recruitmentCount (r : Recruitment c M) (laws : Embodiment r.life r.order p)
    (b : Bool) (x y : X) (felt : 0 < c.magnitude b x) (more : c.magnitude b x < c.magnitude b y)
    (relief : b = false → c.restores) {n m : Nat}
    (small : Capacity (r.engaged b x) n) (large : Capacity (r.engaged b y) m) :
    n ≤ m ∧ (n < m ↔ r.fresh b x y) := by
  have keep := ((c.greaterChange b x y felt).mp more).1
  have old := r.engagedIff laws b x felt relief
  have next := r.engagedIff laws b y (Nat.lt_trans felt more) relief
  have kept (a) (h : r.engaged b x a) : r.engaged b y a := by
    obtain ⟨ok,i,hit,eq⟩ := (old a).mp h
    exact (next a).mpr ⟨ok,i,keep i hit,eq⟩
  refine ⟨compareEvents small large ⟨id,kept,fun _ _ _ _ h => h⟩,?_⟩
  rw [freshMovement small large kept]
  constructor
  · rintro ⟨a,yes,no⟩
    obtain ⟨ok,i,hit,rfl⟩ := (next a).mp yes
    exact ⟨i,hit,fun h => no ((old _).mpr ⟨ok,i,h,rfl⟩),ok,
      fun j h eq => no ((old _).mpr ⟨ok,j,h,eq⟩)⟩
  · rintro ⟨i,hit,_,ok,diff⟩
    refine ⟨_,(next _).mpr ⟨ok,i,hit,rfl⟩,fun prev => ?_⟩
    obtain ⟨_,j,h,eq⟩ := (old _).mp prev
    exact diff j h eq

namespace Recruitment

variable (r : Recruitment c M)

/-- Distinct, useful responses suffice even when the power scales
are nonlinear and a single transition crosses several thresholds. -/
theorem strict (laws : Embodiment r.life r.order p) (b : Bool) (x y : X)
    (felt : 0 < c.magnitude b x) (more : c.magnitude b x < c.magnitude b y)
    (relief : b = false → c.restores)
    (useful : ∀ i, c.affected b y i → r.serves b (r.move b i))
    (separate : ∀ i j, c.affected b y i → c.affected b y j → r.move b i = r.move b j → i = j) :
    ∃ n m, Capacity (r.engaged b x) n ∧ Capacity (r.engaged b y) m ∧ n < m := by
  obtain ⟨n,small⟩ := r.finite laws b x
  obtain ⟨m,large⟩ := r.finite laws b y
  obtain ⟨keep,i,hit,new⟩ := (c.greaterChange b x y felt).mp more
  refine ⟨n,m,small,large,(recruitmentCount r laws b x y felt more relief small large).2.mpr
    ⟨i,hit,new,useful i hit,fun j old eq => new ?_⟩⟩
  exact (separate j i (keep j old) hit eq) ▸ old

theorem attachment (laws : Embodiment r.life r.order p) (b : Bool) (x y : X)
    (external : c.object ≠ c.viewer.body)
    (initial : if b then (c.attitude x).love c.object () else (c.attitude x).hate c.object ())
    (more : c.magnitude b x < c.magnitude b y) (relief : b = false → c.restores)
    {n m : Nat} (small : Capacity (r.engaged b x) n) (large : Capacity (r.engaged b y) m) :
    (if b then (c.attitude y).love c.object () else (c.attitude y).hate c.object ()) ∧
      (n < m ↔ r.fresh b x y) := by
  have felt : 0 < c.magnitude b x := by cases b <;> exact initial.1
  refine ⟨?_,(recruitmentCount r laws b x y felt more relief small large).2⟩
  have changed := Nat.lt_trans felt more
  have link := parallelScales c.a.toMeasures c.a.neutral y
  cases b
  · exact (c.attitudeIff y external).2.mpr (link.2.1.mpr (Nat.lt_of_sub_pos changed))
  · exact (c.attitudeIff y external).1.mpr (link.1.mpr (Nat.lt_of_sub_pos changed))

def separate (b : Bool) (x : X) :=
  (∀ i, c.affected b x i → r.serves b (r.move b i)) ∧
  ∀ i j, c.affected b x i → c.affected b x j → r.move b i = r.move b j → i = j

def span (s : Scene X) (b : Bool) (x : X) :=
  if b then s.a.events x - s.a.events s.a.neutral else s.a.events s.a.neutral - s.a.events x

/-- Count the acts by exhibiting a bijection with the changed tests. -/
theorem measure (laws : Embodiment r.life r.order p) (b : Bool) (x : X)
    (felt : 0 < c.magnitude b x) (relief : b = false → c.restores) (distinct : r.separate b x) :
    Capacity (r.engaged b x) (span c b x) := by
  let first := if b then c.a.events c.a.neutral else c.a.events x
  let level (i : Fin (span c b x)) := first + i.val + 1
  have hit (i) : c.affected b x (level i) := by
    have h := i.isLt
    rw [c.affectedIff]
    cases b <;> simp only [span,level,first,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;> omega
  apply (listCapacity _ _).mp
  refine ⟨fun i => r.move b (level i),?_,fun a => ?_⟩
  · intro i j eq
    have same := distinct.2 _ _ (hit i) (hit j) eq
    unfold level at same
    exact Fin.ext (by omega)
  rw [r.engagedIff laws b x felt relief]
  constructor
  · rintro ⟨_,k,h,rfl⟩
    rw [c.affectedIff] at h
    have index : k - first - 1 < span c b x ∧ first + (k - first - 1) + 1 = k := by
      cases b <;> simp only [span,first,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;> omega
    exact ⟨⟨_,index.1⟩,congrArg (r.move b) index.2⟩
  · rintro ⟨i,rfl⟩
    exact ⟨distinct.1 _ (hit i),_,hit i,rfl⟩

/-- In the separate response model, credit each act with power
at the step when it is recruited. The first loss takes the subject
one level below baseline, the first gain one level above. -/
def work (s : Scene X) (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => work s b n + s.a.mental (if b then s.a.events s.a.neutral + (n+1)
      else s.a.events s.a.neutral - (n+1))

theorem workGrows (b : Bool) (positive : 0 < c.a.mental 0) {n m : Nat} (lt : n < m) :
    work c b n < work c b m := by
  have step (k) : work c b k < work c b (k+1) := by
    rw [work]
    apply Nat.lt_add_of_pos_right
    generalize (if b then _ else _) = i
    cases i with
    | zero => exact positive
    | succ i => exact Nat.lt_trans positive (c.a.mindScale _ _ (Nat.succ_pos _))
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
    · subst n; exact step m
    · exact Nat.lt_trans (ih less) (step m)

theorem weightedGrowth (laws : Embodiment r.life r.order p) (b : Bool) (x y : X)
    (felt : 0 < c.magnitude b x) (more : c.magnitude b x < c.magnitude b y)
    (relief : b = false → c.restores) (distinct : r.separate b y) (positive : 0 < c.a.mental 0) :
    Capacity (r.engaged b x) (span c b x) ∧ Capacity (r.engaged b y) (span c b y) ∧
    work c b (span c b x) < work c b (span c b y) := by
  have keep := ((c.greaterChange b x y felt).mp more).1
  have small := r.measure laws b x felt relief ⟨fun i h => distinct.1 i (keep i h),
    fun i j left right => distinct.2 _ _ (keep i left) (keep j right)⟩
  have large := r.measure laws b y (Nat.lt_trans felt more) relief distinct
  obtain ⟨n,m,lo,hi,moreActs⟩ := r.strict laws b x y felt more relief distinct.1 distinct.2
  exact ⟨small,large,workGrows b positive (Nat.lt_of_le_of_lt (lo.2 _ small.1)
    (Nat.lt_of_lt_of_le moreActs (large.2 _ hi.1)))⟩

end Recruitment

end Ethica.Proofs.III
