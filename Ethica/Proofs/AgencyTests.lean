import Ethica.Proofs.AwarenessTests
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.IV.AgencyTests

open I I.Witness V II.Tests III.StrivingTests III.EndeavourTests PartIII Affect

def powers : Field Nat := ⟨id, fun n => ⟨n+1,Nat.lt_succ_self _⟩⟩

/-- The external report records which other thing was present. -/
def visitor (s y : Nat) := s = y

theorem external (x t : Nat) :
    let j := residual powers x 1 t
    WithOthers j x visitor ∧
    (∃ s u y, y ≠ x ∧ j.signal s = j.signal u ∧ j.reality s ≠ j.reality u ∧
      visitor s y ≠ visitor u y) ∧
    ¬ WithOthers j x (fun _ _ => ()) := by
  intro j
  have joint : WithOthers j x visitor := by
    intro s u _ same
    have equal : s = u := by
      by_cases ne : s = x
      · subst s
        by_cases other : u = x
        · exact other.symm
        · exact Eq.mpr (same u other) rfl
      · exact Eq.symm (Eq.mp (same s ne) rfl)
    rw [equal]
  have test := reportLimits j (((decay powers x 1 Nat.zero_lt_one).2.1 t).1)
  refine ⟨joint,test.2 x visitor joint,fun empty => ?_⟩
  obtain ⟨_,_,_,_,_,_,diff⟩ := test.2 x _ empty
  exact diff rfl

theorem vulnerable (shield : Nat) :
    ∃ y, y ≠ observer.body ∧ ¬ contest.internalTo y observer.body ∧
      ¬ living.internal observer.body (y,none) ∧
      living.alive observer.body (living.step 1 (1,none)) ∧
      ¬ living.alive observer.body (living.step 1 (y,none)) := by
  apply (protectedEncounter powers observer ground living 1 rfl (1,none) rfl (fun y => (y,none))
    shield (fun _ => rfl) ?_).2
  intro y safe
  change y = 1 at safe
  subst y
  exact Nat.le_add_right _ _

/-- All agents can send a move, and none changes the state. -/
def insulated : World Nat where
  internalTo := Eq
  canDestroy _ _ := False
  expressesPower _ := True
  resists _ _ := False

def protectedLife : III.Life insulated Nat Nat where
  alive := Eq
  internal := Eq
  step s _ := s
  preserves _ _ _ yes _ := yes
  source := Eq
  inclusion _ _ _ same origin := same.symm.trans origin
  destruction _ _ threat := threat.elim

theorem protection (x : Nat) :
    (∀ k, ∃ y, powers.power x + k < powers.power y) ∧
    (∀ y, protectedLife.source y y ∧ protectedLife.alive x (protectedLife.step x y)) ∧
    ¬ ∃ shield, ∀ y, protectedLife.alive x (protectedLife.step x y) →
      powers.power y ≤ powers.power x + shield := by
  refine ⟨fun k => ?_,fun _ => ⟨rfl,rfl⟩,?_⟩
  · obtain ⟨y,_,yes⟩ := margin powers x k
    exact ⟨y,yes⟩
  · rintro ⟨shield,limit⟩
    obtain ⟨y,_,more⟩ := margin powers x shield
    exact Nat.not_le_of_gt more (limit y rfl)

/-- Every fixed source fades. Arbitrarily long domination is
compatible with there being no single permanent victor. -/
theorem fades (x n : Nat) :
    (∀ horizon, ∃ y, y ≠ x ∧ ∀ t, t ≤ horizon →
      x < remains x y 1 t) ∧
    ∀ y, ∃ t, ∀ u, t ≤ u → remains x y n u = 0 := by
  refine ⟨decayWins powers x (fun _ => x) (fun _ => Nat.le_refl _),
    fun y => ⟨trace x y n,fun u later => Nat.sub_eq_zero_of_le later⟩⟩

def apparent (base : Bool) (_ : TestCase) := (scene base false).option true

theorem bothDirections :
    evaluates (c := good) experience (apparent false) true ∧
    evaluates (c := bad) experience (apparent true) false := by
  have seen := (II.reflectionReport experience ground (e := 2) rfl).2.2
  exact ⟨(consciousJudgment (c := good) experience _ rfl (fun _ _ _ => rfl) true).mpr
    ⟨seen,(III.parallelScales good.a.toMeasures _ _).1.mp gain⟩,
    (consciousJudgment (c := bad) experience _ rfl (fun _ _ _ => rfl) false).mpr
    ⟨seen,(III.parallelScales bad.a.toMeasures _ _).1.mp loss⟩⟩

def hidden (s : TestCase) := if s.2 then good.a.neutral else good.option true

theorem hiddenEffect :
    hidden experience.here = good.option true ∧ conscious (c := good) experience true ∧
    ¬ evaluates (c := good) experience hidden true := by
  refine ⟨rfl,(consciousJudgment (c := good) experience _ rfl (fun _ _ _ => rfl) true).mp
    bothDirections.1,fun known => ?_⟩
  exact Nat.lt_irrefl (good.a.body good.a.neutral) (known (true,true) rfl).2

theorem noRoute :
    good.affirms ∧ ¬ limited.tries true ∧ (toolsFor true).tries false := by
  have pursue := directionByImage (c := good) experience _ rfl (fun _ _ _ => rfl)
    limited (back.onTargets _) true (fun h => by cases h) bothDirections.1
  have avoid := directionByImage (c := bad) experience _ rfl (fun _ _ _ => rfl)
    (toolsFor true) (back.onTargets _) false (fun _ => Or.inl rfl) bothDirections.2
  exact ⟨pursue.1,fun h => missingMeans.2.2.2.1 (pursue.2.mp h),
    avoid.2.mpr (available true false)⟩

/-- Shift the scale by one so the two trials start at five.
The upward transition goes to six and the downward one to four. -/
def lifted : III.Scene Choice := { good with
  a := { good.a with
    mental := fun n => n + 5
    mindScale := by intros; omega
    prefers := by
      intro x y effort more
      exact good.a.prefers x y effort (Nat.add_lt_add_right (Nat.lt_of_add_lt_add_right more) 4) } }

theorem equalStimuli (k : Nat) (pos : 0 < k) :
    (negative k).desire = (positive k).desire ∧
    drive bad (negative k) < drive lifted (positive k) ∧
    drive bad (negative (2*k)) > drive lifted (positive k) := by
  have result := uniformDrive lifted bad gain loss rfl pos
  refine ⟨result.1,result.2,?_⟩
  change 4 * 0 + 4 * (2*k) > 6 * k + 6 * 0
  omega

theorem independent (x y : Nat) (other : x ≠ y) :
    ownPower play x x ∧ ∃ s, III.Continues play x x s ∧ ¬ living.alive y s := by
  have power : ownPower play x x := by
    rw [(priorityOfEffort play laws x).1]
    exact (III.strivingProfile play laws x _).mpr rfl
  exact ⟨power,(instrumentalSurvival play laws x).2.2 (living.alive y) ⟨x,rfl,other⟩ x power⟩

/-- The project leads the agent to work with a partner. Removing
it ends that particular effort, yet leaves the disposition to
preserve oneself intact and exercised in both circumstances. -/
theorem project :
    let purpose := fun w : Bool => w = true
    let partner := fun w : Bool => if w then some 2 else none
    let attempt := fun w => play.response 1 (partner w) = (1,some 2)
    decisive purpose attempt ∧ ¬ decisive purpose (disposition play 1 1) ∧
      ∀ w, disposition play 1 1 w ∧
        III.Safeguard living 1 (play.response 1 (partner w)) := by
  intro purpose partner attempt
  have result := instrumentalSurvival play laws 1
  have strive := (III.strivingProfile play laws 1 1).mpr rfl
  exact ⟨⟨true,false,rfl,Bool.false_ne_true,rfl,by decide⟩,result.2.1 purpose 1,
    fun w => ⟨(result.1 1 w).mpr strive,((strive.2.2 (partner w) _).mp rfl).2⟩⟩

/-- Ends chosen in a plan can coexist even when one can be
removed without disabling the subject's striving. -/
theorem compatiblePlans :
    (∃ plans : (Nat × Bool) → Prop, Aims plans (fun x => x.1 = 1) ∧
      Aims plans (fun x => x.2 = true)) ∧
    ∃ s : Nat × Bool, III.Continues play 1 1 s.1 ∧ s.2 ≠ true :=
  ⟨⟨fun x => x = (1,true), ⟨⟨_,rfl⟩,fun _ h => congrArg Prod.fst h⟩,
    ⟨⟨_,rfl⟩,fun _ h => congrArg Prod.snd h⟩⟩,
    (1,false),(III.continuesProfile play laws _ _ _).mpr ⟨rfl,rfl⟩,Bool.false_ne_true⟩

def forgotten : II.Judgment TestCase (Nat → Prop) ((Nat → Prop) × Bool) where
  signal := reflected
  reality s := (reflected s,s.2)
  interpret r := (r,false)
  supported s := ⟨(s.1,false),rfl,rfl⟩

def decline : Episode Choice TestCase ((Nat → Prop) × Bool) :=
  ⟨bad,experience,apparent true,rfl,fun _ _ _ => rfl,forgotten,rfl⟩

theorem drops : decline.loses := by
  intro _
  refine ⟨fun _ old t same => old t (congrArg Prod.fst same),fun s => s.2 = false,
    fun _ same => (congrArg Prod.snd same).symm,fun known => ?_⟩
  exact Bool.false_ne_true (known (true,true) rfl).symm

/-- One can recognize the painful event and its apparent effect,
yet fail to recover the prior power that was lost. -/
theorem reportOnly :
    decline.verdict false ∧ PartII.Determines reflected
      (fun s => ((experience.occurs s 2), apparent true s)) ∧
    ¬ PartII.Determines reflected decline.full := by
  refine ⟨bothDirections.2,fun s t eq => ?_,(p64 decline bothDirections.2 drops).1⟩
  exact congrArg (fun q => (q, apparent true s)) (III.reflectedEvent experience 2 s t eq)

noncomputable def retained : Episode Choice TestCase Bool :=
  ⟨bad,experience,apparent true,rfl,fun _ _ _ => rfl,clear,rfl⟩

theorem powerWithoutForgetting :
    retained.verdict false ∧ III.Active retained.prior ∧ ¬ retained.loses := by
  have active : III.Active retained.prior := ⟨answer,correct⟩
  exact ⟨bothDirections.2,active,fun linked =>
    (p64 retained bothDirections.2 linked).2.1 ((III.reportIff _).1.mp active)⟩

end Ethica.Proofs.IV.AgencyTests
