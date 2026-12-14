import Ethica.Proofs.OtherObjects
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.OtherObjectTests

open I OtherObjects

/-- Candidates 2 and 4 both produce 3. Switching on a second
contribution from 4 produces 5 as well. -/
def candidates (x : Nat) := x = 2 ∨ x = 4

def occurs (split : Bool) (x e : Nat) :=
  (candidates x ∧ e = 3) ∨ (x = 4 ∧ split = true ∧ e = 5)

def world (split : Bool) : Frame Nat Nat Bool :=
  { Witness.frame with
    cause := fun x y => x = 0 ∨ occurs split x y
    needs := fun y x => x = 0 ∨ occurs split x y }

theorem source (split) : Substance (world split) 0 := by
  refine ⟨Or.inl rfl,?_⟩
  rintro x (zero | ⟨_,bad⟩ | ⟨_,_,bad⟩)
  · exact zero
  · exact ((by decide : 0 ≠ 3) bad).elim
  · exact ((by decide : 0 ≠ 5) bad).elim

theorem onlyRoot {split x} (s : Substance (world split) x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

theorem foundation (split : Bool) : Ground (world split) where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ source split)
    · exact Or.inr ⟨0,source split,eq,Or.inr rfl,Or.inl rfl⟩
  cognition := fun _ _ edge => edge
  existing := ⟨true,1,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨(sourceAccount _ 0 (fun w _ => w = true)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨0,source split,Or.inl rfl,Or.inl rfl⟩
  endowed := fun _ sub => ⟨0,Or.inl (onlyRoot sub)⟩

/-- One test per event, recording whether any active input contributes. -/
def probe (split : Bool) : Probe Nat Unit :=
  fun u e _ => ∃ x, u x ∧ occurs split x e

theorem localTest (split) : LocalProbe (world split) (probe split) := by
  intro u v e agree _
  exact ⟨fun ⟨x,h,hit⟩ => ⟨x,(agree x (Or.inr hit)).mp h,hit⟩,
    fun ⟨x,h,hit⟩ => ⟨x,(agree x (Or.inr hit)).mpr h,hit⟩⟩

theorem additive (split) : Additive (probe split) := by
  intro u e _
  constructor
  · rintro ⟨x,h,hit⟩
    exact ⟨x,h,x,rfl,hit⟩
  · rintro ⟨x,h,y,rfl,hit⟩
    exact ⟨y,h,hit⟩

theorem effect (split x e) : DifferentOutput (probe split) x e ↔ occurs split x e := by
  constructor
  · rintro ⟨_,diff⟩
    apply Classical.byContradiction
    intro no
    apply diff
    constructor
    · rintro ⟨y,rfl,hit⟩
      exact (no hit).elim
    · rintro ⟨_,impossible,_⟩
      exact impossible.elim
  · exact fun hit => detected (additive split) (k := ()) ⟨x,rfl,hit⟩

def production (split) : Production (world split) where
  express x a := a = 1 ∨ (x = 4 ∧ split = true ∧ a = 3)
  articulate _ _ _ _ := ⟨1,Or.inl rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (onlyRoot sub)

theorem reads (split) : ReadsPower (production split) candidates (probe split) := by
  intro _ _ u v left right equal a _
  have iff (s : Nat → Prop) (domain : ∀ x, s x → candidates x) :
      Displays (production split) s a ↔ probe split s (a+2) () := by
    constructor
    · rintro ⟨x,h,rfl | ⟨rfl,yes,rfl⟩⟩
      · exact ⟨x,h,Or.inl ⟨domain x h,rfl⟩⟩
      · exact ⟨4,h,Or.inr ⟨rfl,yes,rfl⟩⟩
    · rintro ⟨x,h,⟨_,eq⟩ | ⟨rfl,yes,eq⟩⟩
      · exact ⟨x,h,Or.inl (by omega)⟩
      · exact ⟨4,h,Or.inr ⟨rfl,yes,by omega⟩⟩
  exact (iff u left).trans ((equal _ ()).trans (iff v right).symm)

def ideas (split) : Ideas (world split) where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+10
  object y := y-10
  faithful := by intro x; omega
  aspect x := if 10 ≤ x then 0 else if x = 5 then 3 else 1
  thinking := by intro x; simp [show 10 ≤ x+10 by omega]

def sees (y : Nat) := y = 13

theorem restricted (split) : A5 (ideas split) sees := by
  intro e _ seen
  change e+10 = 13 at seen
  have eq : e = 3 := by omega
  subst e
  exact Or.inl rfl

theorem realized (split) (obj : Nat → Prop) :
    Realized (f := world split) obj (occurs split) (probe split) := by
  intro x e _ diff
  have hit := (effect split x e).mp diff
  refine ⟨hit,fun sub => ?_⟩
  have zero := onlyRoot sub
  rcases hit with ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> omega

theorem permitted (split) : ¬ Allowed (ideas split) 5 :=
  fun h => h.elim (by decide : 3 ≠ 1) (by decide : 3 ≠ 0)

theorem channels (split) :
    ∀ x, candidates x → ∀ e k, Allowed (ideas split) e →
      probe split (· = x) e k → probe split (· = 2) e k := by
  rintro x _ e k ok ⟨y,rfl,⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩
  · exact ⟨2,rfl,Or.inl ⟨Or.inl rfl,rfl⟩⟩
  · exact (permitted split ok).elim

theorem liveEvents (split x e) (_ : occurs split x e) :
    (world split).holds true e := Or.inr rfl

/-- The two sources satisfy the coverage condition even though the
identification premise fails. Each expresses exactly the same power. -/
theorem indistinguishable :
    (∀ e, occurs false 2 e ↔ occurs false 4 e) ∧
    (∀ a, (production false).express 2 a ↔ (production false).express 4 a) ∧
    (∀ x, candidates x → ∀ e k, Allowed (ideas false) e →
      probe false (· = x) e k → probe false (· = 2) e k) ∧
    ¬ (∀ x, candidates x →
      (∃ e, DifferentOutput (probe false) x e ∧ DifferentOutput (probe false) 2 e) →
      (∀ a, (production false).express x a → (production false).express 2 a) → x = 2) := by
  have same (a) : (production false).express 2 a ↔ (production false).express 4 a := by
    simp [production]
  refine ⟨fun e => by simp [occurs,candidates],same,channels false,?_⟩
  intro identifies
  exact (by decide : 4 ≠ 2) (identifies 4 (Or.inr rfl)
    ⟨3,(effect false 4 3).mpr (Or.inl ⟨Or.inr rfl,rfl⟩),
      (effect false 2 3).mpr (Or.inl ⟨Or.inl rfl,rfl⟩)⟩ (fun a => (same a).mpr))

/-- Both candidates are actual transient modes. All of 4's effects
are bodily events perceived under precisely the same idea as for 2.
There is no missed event even though I.36 supplies a genuine effect. -/
theorem shared :
    Ground (world false) ∧ LocalProbe (world false) (probe false) ∧
    ReadsPower (production false) candidates (probe false) ∧
    (∀ x, candidates x → (world false).holds true x ∧ ¬ (world false).holds false x ∧
      ¬ Substance (world false) x ∧ (ideas false).aspect x = (ideas false).extension) ∧
    Realized (f := world false) candidates (occurs false) (probe false) ∧
    Perceives (ideas false) candidates (occurs false) sees ∧ A5 (ideas false) sees ∧
    (∀ e, (world false).cause 4 e → occurs false 2 e ∧ sees ((ideas false).idea e)) ∧
    (∃ e, DifferentOutput (probe false) 4 e ∧ (world false).cause 4 e ∧
      (world false).needs e 4 ∧ occurs false 4 e ∧ sees ((ideas false).idea e) ∧
      Allowed (ideas false) e) ∧
    candidates 2 ∧ ¬ (∀ x, candidates x → x = 2) := by
  have perception : Perceives (ideas false) candidates (occurs false) sees := by
    rintro _ _ _ (⟨_,rfl⟩ | ⟨_,bad,_⟩)
    · rfl
    · exact (Bool.false_ne_true bad).elim
  refine ⟨foundation _,localTest _,reads _,?_,realized _ _,perception,restricted _,?_,
    perceivedEffect (ideas false) candidates (occurs false) sees (foundation _) (production _)
      (localTest _) (reads _) (fun _ => id) (realized _ _) perception (restricted _) 4 (Or.inr rfl),
    Or.inl rfl,fun eq => (by decide : 4 ≠ 2) (eq 4 (Or.inr rfl))⟩
  · rintro x (rfl|rfl) <;>
      exact ⟨Or.inr rfl,fun h => h.elim (by decide) Bool.false_ne_true,
        fun sub => by have := onlyRoot sub; omega,rfl⟩
  · rintro e (bad | ⟨_,rfl⟩ | ⟨_,bad,_⟩)
    · exact (show 4 ≠ 0 by decide) bad |>.elim
    · exact ⟨Or.inl ⟨Or.inl rfl,rfl⟩,rfl⟩
    · exact (Bool.false_ne_true bad).elim

/-- Distinguish the powers of the two contributors while keeping
their common bodily effect. The individual trace criterion fails.
The profile argument does not need it. -/
theorem distinguished :
    DifferentOutput (probe true) 2 3 ∧ DifferentOutput (probe true) 4 3 ∧
    ¬ (∀ x e, DifferentOutput (probe true) x e → Allowed (ideas true) e → x = 2) ∧
    (∀ obj, (∀ x, obj x → candidates x) →
      Perceives (ideas true) obj (occurs true) sees → ∀ x, obj x → x = 2) ∧
    Perceives (ideas true) (· = 2) (occurs true) sees := by
  have body := (effect true 2 3).mpr (Or.inl ⟨Or.inl rfl,rfl⟩)
  have rival := (effect true 4 3).mpr (Or.inl ⟨Or.inr rfl,rfl⟩)
  refine ⟨body,rival,fun trace => (by decide : 4 ≠ 2) (trace 4 3 rival (Or.inl rfl)),?_,?_⟩
  · intro obj eligible perception
    apply byProfile (ideas true) obj (occurs true) sees 2 (foundation _) (production _)
      (localTest _) (reads _) eligible (realized _ _) perception (restricted _)
      (Or.inl rfl) (additive _) (channels _)
    rintro x (rfl|rfl) _ included
    · rfl
    · rcases included 3 (Or.inr ⟨rfl,rfl,rfl⟩) with no | ⟨bad,_⟩
      · exact ((by decide : 3 ≠ 1) no).elim
      · exact ((by decide : 2 ≠ 4) bad).elim
  · rintro x rfl e (⟨_,rfl⟩ | ⟨bad,_⟩)
    · rfl
    · exact ((by decide : 2 ≠ 4) bad).elim

/-- In the same causal frame, a more selective probe records just
the successor output of each eligible contributor. Causation of 3
by 4 remains, but it is not a response of this particular probe. -/
def singleProbe : Probe Nat Unit :=
  fun u e _ => ∃ x, u x ∧ candidates x ∧ x+1 = e

def singleProduction : Production (world true) where
  express := Witness.production.express
  articulate := by
    intro x _ _ _
    cases x with
    | zero => exact ⟨0,Or.inl rfl⟩
    | succ n => exact ⟨n,Or.inr rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (onlyRoot sub)

theorem singleCause (x : Nat) (eligible : candidates x) : occurs true x (x+1) := by
  rcases eligible with rfl|rfl
  · exact Or.inl ⟨Or.inl rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl,rfl⟩

theorem singleLocal : LocalProbe (world true) singleProbe := by
  intro u v e same _
  have kept (x) (ok : candidates x) (eq : x+1 = e) : u x ↔ v x :=
    same x (Or.inr (eq ▸ singleCause x ok))
  exact ⟨fun ⟨x,yes,ok,eq⟩ => ⟨x,(kept x ok eq).mp yes,ok,eq⟩,
    fun ⟨x,yes,ok,eq⟩ => ⟨x,(kept x ok eq).mpr yes,ok,eq⟩⟩

theorem singleReads : ReadsPower singleProduction candidates singleProbe := by
  intro _ _ u v left right same a _
  have iff (s : Nat → Prop) (domain : ∀ x, s x → candidates x) :
      Displays singleProduction s a ↔ singleProbe s (a+2) () := by
    constructor
    · rintro ⟨x,h,zero | eq⟩
      · have := domain x h
        unfold candidates at this
        omega
      · exact ⟨x,h,domain x h,by omega⟩
    · rintro ⟨x,h,_,eq⟩
      exact ⟨x,h,Or.inr (by omega)⟩
  exact (iff u left).trans ((same _ ()).trans (iff v right).symm)

theorem successor {x e} (diff : DifferentOutput singleProbe x e) :
    candidates x ∧ x+1 = e := by
  obtain ⟨k,ne⟩ := diff
  apply Classical.byContradiction
  intro no
  apply ne
  constructor
  · rintro ⟨y,rfl,ok⟩
    exact (no ok).elim
  · rintro ⟨_,impossible,_⟩
    exact impossible.elim

theorem singleRealized (obj) :
    Realized (f := world true) obj (occurs true) singleProbe := by
  intro x e _ diff
  obtain ⟨ok,rfl⟩ := successor diff
  exact ⟨singleCause x ok,fun sub => Nat.succ_ne_zero _ (onlyRoot sub)⟩

theorem singleTrace :
    ∀ x e, DifferentOutput singleProbe x e → Allowed (ideas true) e → x = 2 := by
  intro x e diff allowed
  obtain ⟨eq|eq,rfl⟩ := successor diff
  · exact eq
  · subst x
    exact (permitted true allowed).elim

theorem singlePerception :
    Perceives (ideas true) (· = 2) (occurs true) sees :=
  distinguished.2.2.2.2

theorem single :
    (world true).holds true 2 ∧ (ideas true).aspect 2 = (ideas true).extension ∧
    Perceives (ideas true) (· = 2) (occurs true) sees ∧
    ∀ obj : Nat → Prop, (∀ x, obj x → candidates x) →
      Perceives (ideas true) obj (occurs true) sees → ∀ x, obj x → x = 2 :=
  ⟨Or.inr rfl,rfl,singlePerception,fun obj cover perception =>
    OtherObjects.only (ideas true) obj (occurs true) sees 2 (foundation true)
      singleProduction singleLocal singleReads cover (singleRealized _)
      perception (restricted true) singleTrace⟩

end Ethica.Proofs.II.OtherObjectTests
