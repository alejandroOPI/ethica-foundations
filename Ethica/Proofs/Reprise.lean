import Ethica.Proofs.Loss

namespace Ethica.Proofs.III

open PartIII Affect

variable {X F E : Type} {c : Scene X}

theorem adjoinMovement {old next : E → Prop} {n : Nat} {z : E}
    (prior : Fits old n) (kept : ∀ y, old y → next y) (yes : next z) (new : ¬ old z) :
    Fits next (n+1) := by
  obtain ⟨f,inside,inj⟩ := prior
  refine ⟨Fin.cases z f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact yes
    | succ i => exact kept _ (inside i)
  · intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero,Fin.cases_succ] at eq
    · rfl
    · exact (new (eq.symm ▸ inside _)).elim
    · exact (new (eq ▸ inside _)).elim
    · exact congrArg Fin.succ (inj eq)


theorem listMovements {items : E → Prop} {n : Nat} (count : Capacity items n) :
    ∃ xs : List E, ∀ z, items z → z ∈ xs := by
  obtain ⟨f,inside,inj⟩ := count.1
  refine ⟨List.ofFn f,fun z yes => List.mem_ofFn.mpr ?_⟩
  apply Classical.byContradiction
  intro no
  have full : Fits (fun u => ∃ i, f i = u) n := ⟨f,fun i => ⟨i,rfl⟩,inj⟩
  exact Nat.not_succ_le_self n (count.2 _
    (adjoinMovement full (by rintro _ ⟨i,rfl⟩; exact inside i) yes no))

/-- When no old possibility is displaced, strict growth requires
and suffices for a genuinely new bodily modification. -/
theorem freshMovement {old next : E → Prop} {n m : Nat}
    (prior : Capacity old n) (later : Capacity next m)
    (kept : ∀ z, old z → next z) :
    n < m ↔ ∃ z, next z ∧ ¬ old z := by
  constructor
  · intro more
    apply Classical.byContradiction
    intro none
    have back (z) (h : next z) : old z :=
      Classical.byContradiction fun no => none ⟨z,h,no⟩
    exact Nat.not_le_of_gt more (compareEvents later prior ⟨id,back,fun _ _ _ _ h => h⟩)
  · rintro ⟨z,yes,new⟩
    exact later.2 (n+1) (adjoinMovement prior.1 kept yes new)

/-- One person's earlier states, later recollection and alternatives
for picturing parts of the episode. F includes the thing itself. -/
structure Reprise (c : Scene X) (F : Type) where
  seen : Nat → F → Prop
  excluded : Nat → F → Prop
  item : F
  credited : Nat → F → Prop
  state : Nat → X
  now : Nat
  picture : (F → Prop) → X
  different : ∀ goal, picture goal ≠ c.option false
  blocked : (F → Prop) → c.a.Entity → Prop

namespace Reprise

variable (e : Reprise c F)

def feeling (t : Nat) := c.transition c.a.neutral (e.state t)
def delighted (t : Nat) := e.seen t e.item ∧ e.credited t e.item ∧ seeks (e.feeling t)
def first (t : Nat) := t < e.now ∧ e.delighted t ∧ ∀ j, j < t → ¬ e.delighted j
def remembers := II.Recalled e.seen e.excluded e.now e.item

theorem earliest (once : ∃ t, t < e.now ∧ e.delighted t) : ∃ t, e.first t := by
  obtain ⟨t,prior,enjoyed⟩ := once
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases before : ∃ j, j < t ∧ e.delighted j
    · obtain ⟨j,lt,h⟩ := before
      exact ih j lt (Nat.lt_trans lt prior) h
    · exact ⟨t,prior,enjoyed,fun j lt h => before ⟨j,lt,h⟩⟩

/-- Treat the image called to mind as a new cue in an isolated
probe. Plain II.18 does not iterate recall by itself. -/
def details (x : F) :=
  stirred (fun t => Sum.elim (e.seen t) (e.seen t)) e.now
    (fun y => y = e.item ∧ e.remembers) x

theorem detailsIff (x : F) :
    e.details x ↔ e.remembers ∧ ∃ t, t < e.now ∧ e.seen t e.item ∧ e.seen t x := by
  unfold details
  rw [(featureHistory _ _ _ _).1]
  exact ⟨fun ⟨_,t,⟨rfl,memory⟩,lt,a,b⟩ => ⟨memory,t,lt,a,b⟩,
    fun ⟨memory,t,lt,a,b⟩ => ⟨_,t,⟨rfl,memory⟩,lt,a,b⟩⟩

/-- The episodic record pairs the state with its change in power.
Rehearsing the cues supplies no new instance of either. -/
def history (t : Nat) : F ⊕ (X × Affect) → Prop :=
  Sum.elim (e.seen t) (fun pair => pair = (e.state t,e.feeling t))

def cues (goal : F → Prop) (x : F) := goal x ∧ e.details x
def revives (goal : F → Prop) := stirred e.history e.now (e.cues goal)

theorem association (goal : F → Prop) (pair : X × Affect) :
    e.revives goal pair ↔ ∃ x t, goal x ∧ e.details x ∧
      t < e.now ∧ e.seen t x ∧ pair = (e.state t,e.feeling t) := by
  unfold revives
  rw [(featureHistory _ _ _ _).1]
  exact ⟨fun ⟨x,t,⟨selected,detail⟩,lt,seen,h⟩ => ⟨x,t,selected,detail,lt,seen,h⟩,
    fun ⟨x,t,selected,detail,lt,seen,h⟩ => ⟨x,t,⟨selected,detail⟩,lt,seen,h⟩⟩

def part (t : Nat) (goal : F → Prop) := (∃ x, goal x) ∧ ∀ x, goal x → e.seen t x

theorem recalled {t : Nat} (past : e.first t) (memory : e.remembers)
    (goal : F → Prop) (some : e.part t goal) :
    e.revives goal (e.state t,e.feeling t) := by
  obtain ⟨x,chosen⟩ := some.1
  have seen := some.2 x chosen
  exact (e.association _ _).mpr ⟨x,t,chosen,
    (e.detailsIff x).mpr ⟨memory,t,past.1,past.2.1.1,seen⟩,past.1,seen,rfl⟩

theorem incidental {t : Nat} (past : e.first t) (memory : e.remembers) (x : F)
    (seen : e.seen t x) :
    e.details x ∧ seeks (e.feeling t) ∧
    e.revives (· = x) (e.state t,e.feeling t) ∧
    ¬ e.revives (fun _ => False) (e.state t,e.feeling t) ∧
    ¬ probe e.history e.now (e.cues (· = x)) e.now (.inr (e.state t,e.feeling t)) := by
  refine ⟨(e.detailsIff _).mpr ⟨memory,t,past.1,past.2.1.1,seen⟩,past.2.1.2.2,
    e.recalled past memory _ ⟨⟨x,rfl⟩,by rintro _ rfl; exact seen⟩,?_,
    (featureHistory _ _ _ _).2.2⟩
  exact fun h => (e.association _ _).mp h |>.elim fun _ ⟨_,impossible,_⟩ => impossible

def scene (goal : F → Prop) : Scene X := { c with
  option b := if b then e.picture goal else c.option false
  different := e.different goal }

def stirredMovement (goal : F → Prop) (z : c.a.Entity) :=
  ∃ pair, e.revives goal pair ∧ c.activity pair.1 z

/-- Replay preserves the neutral repertoire, adding movements of
revived states unless another influence inhibits them. -/
def replay (goal : F → Prop) := ∀ z, c.activity (e.picture goal) z ↔
  c.activity c.a.neutral z ∨ (e.stirredMovement goal z ∧ ¬ e.blocked goal z)

theorem gainIff (goal : F → Prop) (law : e.replay goal) :
    (e.scene goal).gain ↔
    ∃ z, e.stirredMovement goal z ∧ ¬ e.blocked goal z ∧ ¬ c.activity c.a.neutral z := by
  have kept (z) (h : c.activity c.a.neutral z) := (law z).mpr (Or.inl h)
  have change := freshMovement (c.a.countBody c.a.neutral)
    (c.a.countBody (e.picture goal)) kept
  change c.a.body c.a.neutral < c.a.body (e.picture goal) ↔ _
  rw [Measures.body, Measures.body,scaleComparison c.a.bodyScale,change]
  constructor
  · rintro ⟨z,h,new⟩
    obtain ⟨hit,openTo⟩ := ((law z).mp h).resolve_left new
    exact ⟨z,hit,openTo,new⟩
  · rintro ⟨z,hit,openTo,new⟩
    exact ⟨z,(law z).mpr (Or.inr ⟨hit,openTo⟩),new⟩

/-- The first pleasure entails at least one movement unavailable
at neutral. The old repertoire need not contain the neutral one. -/
theorem novelty {t : Nat} (past : e.first t) :
    ∃ z, c.activity (e.state t) z ∧ ¬ c.activity c.a.neutral z := by
  have rise := (c.transitionIff c.a.neutral (e.state t)).1.mp past.2.1.2.2
  apply Classical.byContradiction
  intro none
  exact Nat.not_le_of_gt rise (c.bodyOrder ⟨id,
    fun z h => Classical.byContradiction fun no => none ⟨z,h,no⟩,fun _ _ _ _ h => h⟩)

def openAt (t : Nat) (goal : F → Prop) :=
  ∀ z, c.activity (e.state t) z → ¬ c.activity c.a.neutral z → ¬ e.blocked goal z

theorem gain {t : Nat} (past : e.first t) (memory : e.remembers)
    (goal : F → Prop) (some : e.part t goal) (law : e.replay goal)
    (free : e.openAt t goal) : (e.scene goal).gain := by
  obtain ⟨z,was,new⟩ := e.novelty past
  exact (e.gainIff goal law).mpr
    ⟨z,⟨_,e.recalled past memory goal some,was⟩,free z was new,new⟩

theorem dependence {t : Nat} (past : e.first t) (goal : F → Prop)
    (subset : ∀ x, goal x → e.seen t x) (law : e.replay goal)
    (free : e.openAt t goal) :
    (e.scene goal).gain ↔ e.remembers ∧ ∃ x, goal x := by
  constructor
  · intro rise
    obtain ⟨_,⟨pair,hit,_⟩,_⟩ := (e.gainIff goal law).mp rise
    obtain ⟨x,_,chosen,known,_⟩ := (e.association goal pair).mp hit
    exact ⟨((e.detailsIff x).mp known).1,x,chosen⟩
  · exact fun ⟨memory,nonempty⟩ => e.gain past memory goal ⟨nonempty,subset⟩ law free

end Reprise
end Ethica.Proofs.III
