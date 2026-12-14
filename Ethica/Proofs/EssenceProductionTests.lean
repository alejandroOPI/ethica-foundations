import Ethica.Proofs.EssenceProduction
import Ethica.Proofs.IdentityTests

namespace Ethica.Proofs.I.EssenceProductionTests

open PartII Witness EssenceProduction

/-- Keep the frame and all causes of existence fixed. Each positive
number has its successor as an essential producer. We vary only
which positive numbers also receive an input from zero. -/
def makes (entry : Nat → Prop) (y x : Nat) :=
  (y = 0 ∧ (x = 0 ∨ entry x)) ∨ (x ≠ 0 ∧ y = x + 1)

theorem causal (entry : Nat → Prop) {y x} (link : makes entry y x) :
    frame.cause y x := by
  rcases link with ⟨zero,_⟩ | ⟨pos,next⟩
  · exact .inl zero
  exact .inr ⟨pos,.inl next⟩

theorem forward (entry : Nat → Prop) : ∀ y x, makes entry y x → frame.needs x y :=
  fun y x link => ground.cognition y x (causal entry link)

theorem provision (entry : Nat → Prop) :
    (∀ x, ∃ y, makes entry y x) ∧
    ∀ n : Nat, makes entry (n+2) (n+1) ∧ n+2 ≠ n+1 := by
  refine ⟨?_,fun n => ⟨.inr ⟨Nat.succ_ne_zero _,rfl⟩,Nat.succ_ne_self _⟩⟩
  rintro (_|n)
  · exact ⟨0,.inl ⟨rfl,.inl rfl⟩⟩
  exact ⟨n+2,.inr ⟨Nat.succ_ne_zero _,rfl⟩⟩

/-- Test the identification on the existing attribute profiles.
A positive mode is absent in the false state but has a constitutive
attribute. The identity test therefore applies only to zero. -/
theorem identity (entry : Nat → Prop) (y x : Nat)
    (same : (profiles frame).essence x = (profiles frame).existence x)
    (cause : frame.cause y x) : makes entry y x := by
  cases x with
  | zero => exact .inl ⟨sub.2 _ (ground.cognition y 0 cause),.inl rfl⟩
  | succ n =>
    have here : (profiles frame).essence (n+1) n := .inr rfl
    rw [same] at here
    exact ((here false).1.elim (Nat.succ_ne_zero n) Bool.false_ne_true).elim

/-- In the first case every positive number has a distinct
essential cause. Even admitting all finite compositions of these
causes leaves every positive number beyond the reach of zero. -/
theorem closedModes :
    let rel := makes (fun _ => False)
    Ground frame ∧ (∀ x, frame.cause 0 x) ∧
    (∀ x, ∃ y, rel y x) ∧ (∀ y x, rel y x → frame.cause y x) ∧
    (∀ y x, rel y x → frame.needs x y) ∧
    (∀ x, x ≠ 0 → ¬ Path rel 0 x) ∧ ¬ Crosses frame rel ∧
    ¬ ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path rel g x := by
  intro rel
  obtain ⟨g,r,all⟩ := p18 ground production
  have zero := only r.1.1.1
  subst g
  have stay {y x} (path : Path rel y x) (start : y = 0) : x = 0 := by
    have step {a b} (edge : rel a b) (eq : a = 0) : b = 0 := by
      rcases edge with ⟨_,done|no⟩ | ⟨_,next⟩
      · exact done
      · contradiction
      omega
    induction path with
    | edge edge => exact step edge start
    | step edge _ ih => exact ih (step edge start)
  have miss (x) (pos : x ≠ 0) (path : Path rel 0 x) := pos (stay path rfl)
  refine ⟨ground,fun x => (all x).1,(provision _).1,fun _ _ => causal _,forward _,
    miss,fun cross => miss 1 Nat.one_ne_zero ((crossesIff r).mp cross 1 ?_),?_⟩
  · exact fun s => Nat.one_ne_zero (only s)
  rintro ⟨z,rz,all'⟩
  exact miss 1 Nat.one_ne_zero (only rz.1.1.1 ▸ (all' 1).2)

/-- Leave every upward chain intact. All numbers except 1 admit a
direct input from zero. Nature 1 is mediated through 2. -/
def openOrder := makes (· ≠ 1)

theorem lower : Crosses frame openOrder := by
  apply ranked (fun n => if n = 0 then 0 else if n = 1 then 2 else 1)
  intro x mode
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  by_cases one : x = 1
  · subst x
    exact ⟨2,.inr ⟨Nat.one_ne_zero,rfl⟩,by decide⟩
  exact ⟨0,.inl ⟨rfl,.inr one⟩,by simp [pos,one]⟩

/-- A genuine mediated instance of I.25, including an infinite
regress of distinct modal causes. The same instance refutes the
inference to an immediate cause, even for mode 1. -/
theorem mediatedOnly :
    (∀ n, openOrder (n+2) (n+1)) ∧
    (∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path openOrder g x) ∧
    frame.needs 1 0 ∧ ¬ openOrder 0 1 ∧
    ¬ ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ openOrder g x := by
  have miss : ¬ openOrder 0 1 := by
    rintro (⟨_,eq|ne⟩ | ⟨_,eq⟩)
    · contradiction
    · exact ne rfl
    contradiction
  refine ⟨fun n => ((provision _).2 n).1,
    (viaIdentity ground production (profiles frame) (fun _ _ eq => eq)
      openOrder (identity _)).mp lower,
    .inl rfl,miss,?_⟩
  rintro ⟨g,r,all⟩
  exact miss (only r.1.1.1 ▸ (all 1).2)

/-- On the same frame, count every finite chain as efficient
causation. A4 still holds for this enlarged relation. -/
theorem finiteComposition :
    (∀ y x, Path openOrder y x → frame.needs x y) ∧
    ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path openOrder g x := by
  have sound {y x} (path : Path openOrder y x) : frame.needs x y := by
    induction path with
    | edge link => exact forward _ _ _ link
    | step link _ ih =>
      rcases ih with zero|pos
      · exact .inl (sub.2 _ (zero ▸ forward _ _ _ link))
      exact .inr pos
  have chain {y z x} (first : Path openOrder y z) (last : Path openOrder z x) :
      Path openOrder y x := by
    induction first with
    | edge e => exact .step e last
    | step e _ ih => exact .step e (ih last)
  have cross : Crosses frame (Path openOrder) := by
    intro group some modes
    obtain ⟨x,y,yes,no,link⟩ := lower group some modes
    exact ⟨x,y,yes,no,.edge link⟩
  exact ⟨fun _ _ => sound,(composed ground production (profiles frame)
    (fun _ _ eq => eq) (Path openOrder) (fun y x same cause => .edge (identity (· ≠ 1) y x same cause))
    (fun _ _ _ => chain)).mp cross⟩

/-- The same expression and existence data in both cases.
Each attribute has a private effect. The positive multiples of
three express *all* attributes and have the regress 3 ← 6 ← 9 ... -/
def spread : Production frame where
  express x a := x % 3 = 0 ∨ a = x / 3
  articulate x _ _ _ := ⟨x/3,.inr rfl⟩
  efficacy _ _ _ s _ _ := .inl (only s)

theorem growth : FiniteGrowth spread.express := by
  apply growthOfDistinctive
  intro a
  refine ⟨3*a+1,.inr (by omega),fun b hit => ?_⟩
  change (3*a+1) % 3 = 0 ∨ b = (3*a+1)/3 at hit
  omega

/-- Every rule calls for a single input. When access is on,
attribute zero has another route to the multiples starting at 6. -/
def input (access : Bool) (a x y : Nat) :=
  (x % 3 = 0 ∧ y = x+3) ∨
  (y = 0 ∧ ((x % 3 ≠ 0 ∧ a = x/3) ∨ (access = true ∧ a = 0 ∧ x % 3 = 0 ∧ x ≠ 3)))

def equations (access : Bool) : Rules Nat Nat :=
  fun a x req => ∃ y, input access a x y ∧ req = (· = y)

def link (access : Bool) (y x : Nat) :=
  (y = 0 ∧ x = 0) ∨ (x ≠ 0 ∧ ∃ a, input access a x y)

theorem compatible (access : Bool) (y x : Nat) (edge : link access y x) :
    frame.cause y x := by
  rcases edge with ⟨zero,_⟩ | ⟨pos,_,next|direct⟩
  · exact .inl zero
  · exact .inr ⟨pos,.inr (.inr next)⟩
  exact .inl direct.1

theorem solutionTest (access : Bool) (e : Nat → Nat → Prop)
    (base : ∀ a, e 0 a)
    (law : ∀ x, x ≠ 0 → ∀ a, e x a ↔
      (x % 3 = 0 ∧ e (x+3) a) ∨ (x % 3 ≠ 0 ∧ a = x/3) ∨
        (access = true ∧ a = 0 ∧ x % 3 = 0 ∧ x ≠ 3)) :
    Solution spread (equations access) e := by
  constructor
  · intro s hs a
    rw [only hs]
    exact ⟨fun _ => .inl rfl,fun _ => base a⟩
  intro x mode a
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  rw [law x pos a]
  constructor
  · rintro (⟨three,prev⟩|direct)
    · exact ⟨_,⟨x+3,.inl ⟨three,rfl⟩,rfl⟩,fun _ eq => eq.symm ▸ prev⟩
    exact ⟨_,⟨0,.inr ⟨rfl,direct⟩,rfl⟩,fun _ eq => eq.symm ▸ base a⟩
  rintro ⟨_,⟨y,edge,rfl⟩,supplied⟩
  rcases edge with ⟨three,rfl⟩|direct
  · exact .inl ⟨three,supplied _ rfl⟩
  exact .inr direct.2

theorem actualSpread (access : Bool) : Solution spread (equations access) spread.express := by
  apply solutionTest access _ (fun _ => .inl rfl)
  intro x _ a
  simp only [spread]
  omega

def sparse (access : Bool) (x a : Nat) :=
  x = 0 ∨ (x % 3 ≠ 0 ∧ a = x/3) ∨ (access = true ∧ a = 0 ∧ x % 3 = 0)

theorem reduced (access : Bool) : Solution spread (equations access) (sparse access) := by
  apply solutionTest access _ (fun _ => .inl rfl)
  intro x pos a
  unfold sparse
  cases access <;> simp <;> omega

theorem everyInput (access : Bool) :
    Productive spread (equations access) (Path (link access)) := by
  rintro a x _ mode ⟨y,edge,rfl⟩ _
  exact ⟨y,rfl,.edge (.inr ⟨fun eq => mode (eq.symm ▸ sub),a,edge⟩)⟩

theorem transfer (access : Bool) (y x : Nat)
    (same : (profiles frame).essence x = (profiles frame).existence x)
    (cause : frame.cause y x) : Path (link access) y x := by
  cases x with
  | zero => exact .edge (.inl ⟨sub.2 _ (ground.cognition y 0 cause),rfl⟩)
  | succ n =>
    have here : (profiles frame).essence (n+1) n := .inr rfl
    rw [same] at here
    exact ((here false).1.elim (Nat.succ_ne_zero n) Bool.false_ne_true).elim

theorem transitive (access : Bool) (y z x : Nat) (first : Path (link access) y z)
    (last : Path (link access) z x) : Path (link access) y x := by
  induction first with
  | edge e => exact .step e last
  | step e _ ih => exact .step e (ih last)

/-- Every solution covers the modes, even though solutions disagree
at attribute 1. Derive 3 through 6, without an immediate edge. -/
theorem allCovered : ForcedCoverage spread (equations true) := by
  intro e sol x _ _ _
  have zero (a) := (sol.1 0 sub a).mpr (.inl rfl)
  have step (z a y : Nat) (pos : z ≠ 0) (edge : input true a z y) (given : e y a) : e z a :=
    (sol.2 z (fun s => pos (only s)) a).mpr
      ⟨_,⟨y,edge,rfl⟩,fun _ eq => eq.symm ▸ given⟩
  by_cases three : x = 3
  · subst x
    have six := step 6 0 0 (by decide) (.inr ⟨rfl,.inr ⟨rfl,rfl,rfl,by decide⟩⟩) (zero 0)
    exact ⟨0,step 3 0 6 (by decide) (.inl ⟨rfl,rfl⟩) six⟩
  by_cases pos : x = 0
  · exact ⟨0,pos.symm ▸ zero 0⟩
  by_cases div : x % 3 = 0
  · exact ⟨0,step x 0 0 pos (.inr ⟨rfl,.inr ⟨rfl,rfl,div,three⟩⟩) (zero 0)⟩
  exact ⟨x/3,step x (x/3) 0 pos (.inr ⟨rfl,.inl ⟨div,rfl⟩⟩) (zero _)⟩

theorem multipleSolutions :
    FiniteGrowth spread.express ∧ Solution spread (equations true) (sparse true) ∧
    sparse true ≠ spread.express ∧ ¬ link true 0 3 ∧
    ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path (link true) g x := by
  refine ⟨growth,reduced true,?_,?_,p25 ground spread (profiles frame)
    (fun _ _ eq => eq) _ (transfer true) (transitive true) _
    (actualSpread true) (everyInput true) allCovered⟩
  · intro eq
    have hit : spread.express 3 1 := .inl rfl
    rw [← eq] at hit
    simp [sparse] at hit
  · rintro (⟨_,bad⟩|⟨_,a,edge⟩)
    · contradiction
    simp [input] at edge

theorem missesThree (path : Path (link false) 0 3) : False := by
  let group := fun x : Nat => x ≠ 0 ∧ x % 3 = 0
  obtain ⟨x,y,inside,out,edge⟩ := enters (group := group) path
    (fun mem => mem.1 rfl) ⟨by decide,rfl⟩
  rcases edge with ⟨_,zero⟩|⟨_,a,⟨_,next⟩|⟨_,other|bad⟩⟩
  · exact inside.1 zero
  · have := inside.2
    exact out ⟨by omega,by omega⟩
  · exact other.1 inside.2
  exact Bool.false_ne_true bad.1

/-- Growth, the actual solution, a producer for each determination,
identity at the source and composition all survive. Removing only
the extra routes leaves a whole regress outside the source's reach. -/
theorem unsupported :
    Ground frame ∧ FiniteGrowth spread.express ∧
    Solution spread (equations false) spread.express ∧
    Productive spread (equations false) (Path (link false)) ∧
    (∀ x, ∃ y, link false y x) ∧ ¬ ForcedCoverage spread (equations false) ∧
    ¬ ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path (link false) g x := by
  refine ⟨ground,growth,actualSpread false,everyInput false,?_,?_,?_⟩
  · intro x
    by_cases pos : x = 0
    · exact ⟨0,.inl ⟨rfl,pos⟩⟩
    by_cases three : x % 3 = 0
    · exact ⟨x+3,.inr ⟨pos,0,.inl ⟨three,rfl⟩⟩⟩
    exact ⟨0,.inr ⟨pos,x/3,.inr ⟨rfl,.inl ⟨three,rfl⟩⟩⟩⟩
  · intro force
    obtain ⟨a,hit⟩ := force _ (reduced false) 3 0 sub (.inr rfl)
    simp [sparse] at hit
  rintro ⟨g,r,all⟩
  exact missesThree (only r.1.1.1 ▸ (all 3).2)

/-- Exchange only the essential relation between the two tests.
Coverage alone cannot make a productive rule. Conversely even
I.25 does not force coverage of every solution when some of the
actual causes are omitted from the explanatory rules. -/
theorem independent :
    (ForcedCoverage spread (equations true) ∧
      ¬ Productive spread (equations true) (Path (link false)) ∧
      ¬ ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path (link false) g x) ∧
    (Productive spread (equations false) (Path (link true)) ∧
      ¬ ForcedCoverage spread (equations false) ∧
      ∃ g, Root frame g ∧ ∀ x, frame.cause g x ∧ Path (link true) g x) := by
  obtain ⟨_,_,_,_,_,fails,miss⟩ := unsupported
  refine ⟨⟨allCovered,fun law => miss (p25 ground spread (profiles frame)
    (fun _ _ eq => eq) _ (transfer false) (transitive false) _
    (actualSpread true) law allCovered),miss⟩,?_,fails,multipleSolutions.2.2.2.2⟩
  intro a x req mode rule used
  apply everyInput true a x req mode _ used
  obtain ⟨y,edge,eq⟩ := rule
  exact ⟨y,by simp [input] at edge ⊢; grind,eq⟩

end Ethica.Proofs.I.EssenceProductionTests
