import Ethica.Proofs.ImitationTests
import Ethica.Proofs.Endeavour
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.III.EndeavourTests

open PartIII Affect I I.Witness V CapacityTests PartII

/-- Positive modes in the Part I witness reach one another in
both directions by successive neighbours. -/
theorem back : II.CausalReading frame := by
  have down (n : Nat) : Path frame.cause (n+1) 1 := by
    induction n with
    | zero =>
      exact .step (middle := 2) (Or.inr ⟨by decide, Or.inr (Or.inl rfl)⟩)
        (.edge (Or.inr ⟨by decide, Or.inl rfl⟩))
    | succ n ih => exact .step (Or.inr ⟨Nat.succ_ne_zero _, Or.inl rfl⟩) ih
  have up (n : Nat) : Path frame.cause 1 (n+1) := by
    induction n with
    | zero => exact down 0
    | succ n ih => exact II.joinPath ih (.edge
        (Or.inr ⟨Nat.succ_ne_zero _, Or.inr (Or.inl rfl)⟩))
  intro x y need
  rcases need with zero | target
  · exact .edge (Or.inl zero)
  cases x with
  | zero => exact .edge (Or.inl rfl)
  | succ x =>
    cases y with
    | zero => exact (target rfl).elim
    | succ y => exact II.joinPath (down x) (up y)

/-- Multiple options may yield the same capacity. Effort extends
strictly above the reference level and includes the reference itself. -/
abbrev Choice := Bool × Bool

def counts : Measures Choice := { scales with
  observer := fun x => scales.observer x.1
  reports := fun x => scales.reports x.1
  events := fun x => scales.events x.1
  thoughts := fun x => scales.thoughts x.1
  countBody := fun x => scales.countBody x.1
  countMind := fun x => scales.countMind x.1 }

def preferences (base : Bool) : Appraisal Choice where
  toMeasures := counts
  neutral := (base,false)
  effort x := x = (base,false) ∨ counts.mind (base,false) < counts.mind x
  prefers := by
    rintro x y (rfl | above) higher
    · exact Or.inr higher
    · exact Or.inr (Nat.lt_trans above higher)
  baseline := Or.inl rfl

def scene (base extra : Bool) : Scene Choice where
  a := preferences base
  viewer := observer
  sameBody x := by cases x with | mk b _ => cases b <;> rfl
  object := (3 : Nat)
  event := (2 : Nat)
  occurs := rfl
  causes := ⟨Or.inr ⟨by decide, Or.inr (Or.inl rfl)⟩, Or.inr ⟨by decide, Or.inl rfl⟩⟩
  record := II.Tests.brief
  time := 0
  entry := ⟨rfl, rfl⟩
  veto b t x := b = false ∧ t = 1 ∧ x = (3 : Nat)
  openNow _ h := Nat.zero_ne_one h.2.1
  next b := ⟨And.left, fun eq => ⟨eq,rfl,rfl⟩⟩
  option b := if b then (!base,false) else (base,extra)
  different := by cases base <;> simp

abbrev good := scene false false
abbrev bad := scene true false

def reactions : Responses Choice := ⟨good, bad, HEq.rfl, HEq.rfl, rfl⟩

theorem gain : good.gain := (by decide : 0 < 2)
theorem loss : bad.loss := (by decide : 0 < 2)
theorem registers (a : Affect) : reactions.registers a :=
  ⟨fun _ => gain, fun _ => ⟨loss, Or.inl rfl⟩⟩

theorem ambivalence :
    reactions.favors ⟨1,1⟩ ∧ reactions.opposes ⟨1,1⟩ ∧
    good.affirms ∧ bad.denies ∧ ¬ bad.affirms := by
  have loved := (weightedAffirmation Nat.zero_lt_one ⟨1,1⟩ reactions reactions (registers _) (registers _)).2
  have hated := weightedDenial Nat.zero_lt_one ⟨1,1⟩ reactions (registers _)
  refine ⟨loved, hated, loved.1 Nat.zero_lt_one, loved.2 Nat.zero_lt_one, fun h => ?_⟩
  exact (show ¬ ((false,false) = (true,false) ∨ 5 < 4) by decide) h.1

theorem equalRelief :
    let c := scene true true
    c.loss ∧ c.a.body (c.option false) = c.a.body c.a.neutral ∧
      ¬ c.seen false (c.time+1) ∧ ¬ c.denies := by
  refine ⟨loss, rfl, fun h => Bool.false_ne_true (((scene true true).appearances false).2.mp h),
    fun h => ?_⟩
  exact (show ¬ ((true,true) = (true,false) ∨ 5 < 5) by decide) h.1

def toolsFor (base : Bool) : Means (scene base false) where
  serves b u := u = if b then (2 : Nat) else (3 : Nat)

theorem available (base b : Bool) : (toolsFor base).imagined b := by
  apply ((toolsFor base).routeIff (back.onTargets _) b).mpr
  refine ⟨if b then (2 : Nat) else (3 : Nat), rfl, back 1 _ (Or.inr ?_)⟩
  cases b <;> simp

def limited : Means good where
  serves b u := b = false ∧ u = (3 : Nat)

theorem missingMeans :
    II.CausalReading good.a.frame ∧ good.affirms ∧ limited.imagined false ∧
      ¬ limited.imagined true ∧ ¬ limited.tries true := by
  have no : ¬ limited.imagined true := fun ⟨_, ⟨eq,_⟩, _⟩ => Bool.false_ne_true eq.symm
  exact ⟨back, ambivalence.2.2.1, (limited.routeIff (back.onTargets _) false).mpr
    ⟨(3 : Nat), ⟨rfl,rfl⟩, back 1 3 (Or.inr (by decide))⟩,
    no, fun h => no ((limited.routeIff (back.onTargets _) true).mpr h.2)⟩

theorem attempts :
    (toolsFor false).tries true ∧ (toolsFor true).tries false ∧ ¬ (toolsFor true).tries true :=
  ⟨(representedMeans (toolsFor false) (back.onTargets _) true gain (available false true)).2,
   (representedMeans (toolsFor true) (back.onTargets _) false ⟨loss, Or.inl rfl⟩ (available true false)).2,
   fun h => ambivalence.2.2.2.2 ⟨h.1, (bad.appearances true).1, (bad.appearances true).2.mpr rfl⟩⟩

def expect (_ : Nat) (w : Bool) := w = true

def holds (shared w person : Bool) := w = person ∨ shared = true ∧ w = true

theorem competition :
    (toolsFor false).aims true expect (fun w => w = true ∧ w ≠ false) ∧
    (toolsFor false).aims true expect (fun w => holds true w true ∧ holds true w false) ∧
    ¬ (toolsFor false).aims true expect (fun w => ¬ holds true w false) := by
  refine ⟨forecastScarcity (ImitationTests.sample true) Nat.zero_lt_one (by rw [ImitationTests.sampleObserved]; exact Nat.zero_lt_one) (toolsFor false) (back.onTargets _) (fun _ => gain)
    (available false true) true false (Ne.symm Bool.false_ne_true) expect Eq
    (fun _ _ => ⟨true,rfl⟩) (fun _ _ _ h => h) (fun _ _ _ h1 h2 => h1.symm.trans h2),
    (toolsFor false).aimsAt attempts.1 expect _ (fun _ _ => ⟨true,rfl⟩)
      (fun _ _ _ h => ⟨Or.inl h, Or.inr ⟨rfl,h⟩⟩), ?_⟩
  rintro ⟨_, _, _, ⟨w, yes⟩, excludes⟩
  exact excludes w yes (Or.inr ⟨rfl,yes⟩)

/-- The represented agent and the person credited for the joy
can diverge even when both the joy and the encounter are certain. -/
def visit (agent source : Bool) : Encounter Bool Unit where
  seen _ y := y = agent
  feature _ _ := False
  felt _ a := a = positive 1
  credits _ y a := y = source ∧ a = positive 1

def affection (source : Bool) (_ : Bool) (w : Bool) := visit w source

theorem creditMatters :
    (toolsFor false).aims true expect (fun w => (affection true false w).love 0 true) ∧
    (toolsFor false).aims true expect (fun w =>
      (affection false false w).seen 0 true ∧ (affection false false w).felt 0 (positive 1)) ∧
    ¬ (toolsFor false).aims true expect (fun w => (affection false false w).love 0 true) := by
  have loves : (visit false false).love 0 false :=
    ⟨positive 1, Or.inl ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, Nat.zero_lt_one⟩
  refine ⟨forecastReciprocity (ImitationTests.sample true) (by rw [ImitationTests.sampleObserved]; exact Nat.zero_lt_one)
      (toolsFor false) (back.onTargets _) (available false true) true false
      (visit false false) 0 loves (fun _ _ _ _ => gain) expect (affection true)
      (fun _ _ => ⟨true,rfl⟩) (fun _ _ _ expected => ⟨Eq.symm expected,ImitationTests.sampleObserved true⟩)
      (fun _ _ _ _ => ⟨true,rfl,ImitationTests.sampleObserved true⟩) (fun _ _ _ _ source => source.1),
    (toolsFor false).aimsAt attempts.1 expect _ (fun _ _ => ⟨true,rfl⟩)
      (fun _ _ _ expected => ⟨Eq.symm expected,rfl⟩), ?_⟩
  · rintro ⟨_, _, _, ⟨w, yes⟩, returned⟩
    obtain ⟨_, _, credit, _⟩ := returned w yes
    exact Bool.false_ne_true credit.1.symm

end Ethica.Proofs.III.EndeavourTests
