import Ethica.Proofs.Striving
import Ethica.Proofs.Witness

namespace Ethica.Proofs.III.StrivingTests

open I I.Witness PartIII

/-- A single position can be occupied by any one of the agents.
A contribution records both the claimant and its possible partner. -/
abbrev Claim := Nat × Option Nat

def contest : World Nat where
  internalTo := Eq
  canDestroy y x := y ≠ x
  expressesPower x := ∃ y, frame.cause x y
  resists x y := x ≠ y ∧ ∃ a : Claim, a.1 = x ∧ a.1 ≠ y

def living : Life contest Nat Claim where
  alive x s := s = x
  internal x a := a.1 = x
  step _ a := a.1
  preserves _ _ _ _ own := own
  source y a := a.1 = y
  inclusion _ _ _ inside source := source.trans inside
  destruction y x threat := ⟨x, (y, none), rfl, rfl, threat⟩

theorem laws : Embodiment living order production where
  ground := ground
  real := consistent.2.1
  effective := consistent.2.2.2.2.1
  manifests _ _ y _ _ effect := ⟨y, effect⟩
  lift _ _ _ same diff := fun equal => diff (equal.trans (Eq.symm same))
  response x _ _ diff _ := ⟨Ne.symm diff, (x, none), rfl, Ne.symm diff⟩

def play : Dynamics living order Nat where
  essence := id
  response x c := (x, c)
  perform rule c := (rule-1, c)
  nature _ _ _ := rfl
  internal := by
    intro w x rule acted c
    change rule = x+1 at acted
    subst rule
    rfl

/-- Withhold all active resistance. Even then every threat has a
distinct, life-preserving alternative move from the same state. -/
def silent : World Nat := { contest with resists := fun _ _ => False }

def quiet : Life silent Nat Claim where
  alive := living.alive
  internal := living.internal
  step := living.step
  preserves := living.preserves
  source := living.source
  inclusion := living.inclusion
  destruction := living.destruction

def plays : Dynamics quiet order Nat where
  essence := play.essence
  response := play.response
  perform := play.perform
  nature := play.nature
  internal := play.internal

theorem passiveAlternative :
    (∀ x y, silent.canDestroy y x → ∃ s a, quiet.alive x s ∧ quiet.source y a ∧
      ¬ quiet.alive x (quiet.step s a) ∧ ∀ c, ∃ b, Exercise plays x c b ∧ b ≠ a ∧
        quiet.alive x (quiet.step s b)) ∧ ¬ ActiveStriving silent :=
  ⟨fun _ _ => alternative plays ground laws.real, fun active => (active 1).2 2 (by
    change (2 : Nat) ≠ 1
    decide)⟩

/-- An unimpeded path of internal acts is compatible with total
absence of active resistance. -/
theorem quietPersistence :
    ¬ ActiveStriving silent ∧ ∀ partners : Nat → Option Nat,
    ∃ path : Nat → Nat, ∃ acts : Nat → Claim, path 0 = 1 ∧ ∀ t,
      quiet.alive 1 (path t) ∧ path (t+1) = quiet.step (path t) (acts t) ∧
      Exertion plays 1 (partners t) (acts t) :=
  ⟨passiveAlternative.2,unimpededMoves plays ground laws.real 1 1 rfl⟩

theorem identified : Distinguishes play :=
  fun _ _ eq => congrArg Prod.fst (congrFun eq none)

theorem shared :
    Embodiment living order production ∧ Distinguishes play ∧
    (∀ x n, Striving play x n ↔ n = x) ∧
    Exertion play 1 none (1, none) ∧ Exertion play 1 (some 2) (1, some 2) ∧
    contest.canDestroy 2 1 ∧ contest.resists 1 2 ∧
    ¬ living.alive 1 (living.step 1 (2, none)) := by
  have threat : contest.canDestroy 2 1 := (by decide : 2 ≠ 1)
  exact ⟨laws, identified, identityOfDistinction play laws identified,
    (contribution play laws _ _ _).mpr rfl, (contribution play laws _ _ _).mpr rfl,
    threat, ((activeMoves play laws).1 1).2 2 threat, (by decide : 2 ≠ 1)⟩

/-- Even complete evidence about solitary and shared contributions
leaves an additional unobservable label undetermined. -/
def tagged : Dynamics living order (Nat × Bool) where
  essence x := (x, false)
  response n := play.response n.1
  perform := play.perform
  nature := play.nature
  internal := play.internal

theorem indistinguishable :
    Embodiment living order production ∧ ¬ Distinguishes tagged ∧
    ∀ x, Striving tagged x (x, false) ∧ Striving tagged x (x, true) ∧
      (x, true) ≠ tagged.essence x := by
  have diff (x) : (x, true) ≠ tagged.essence x := fun same =>
    Bool.false_ne_true (congrArg Prod.snd same.symm)
  exact ⟨laws, fun sep => diff 0 (sep _ _ rfl), fun x =>
    ⟨(strivingProfile tagged laws _ _).mpr rfl,
     (strivingProfile tagged laws _ _).mpr rfl, diff x⟩⟩

/-- Observing a thing alone need not determine how it contributes
in company, even when the full response is injective. -/
def cooperative : Dynamics living order (Nat × Bool) where
  essence x := (x, false)
  response n partner := (n.1, if n.2 then none else partner)
  perform := play.perform
  nature := play.nature
  internal := play.internal

theorem solitaryInsufficient :
    Distinguishes cooperative ∧
    ∃ n, cooperative.response n none = cooperative.response (cooperative.essence 1) none ∧
      ¬ Striving cooperative 1 n := by
  constructor
  · rintro x ⟨y, flag⟩ eq
    have first : y = x := congrArg Prod.fst (congrFun eq none)
    subst y
    cases flag with
    | false => rfl
    | true => cases congrArg Prod.snd (congrFun eq (some 0))
  · refine ⟨(1, true), rfl, fun strive => ?_⟩
    have eq := (strivingProfile cooperative laws _ _).mp strive
    cases congrArg Prod.snd (congrFun eq (some 0))

end Ethica.Proofs.III.StrivingTests
