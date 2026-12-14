import Ethica.Proofs.HistoryTests
import Ethica.Proofs.Growth

namespace Ethica.Proofs.I.PowerTests

open Witness

/-- With complete coverage saturation of this profile is as
strong as possessing every attribute. -/
theorem fullCost {X A : Type} {expr : X → A → Prop} {s : A → Prop}
    (full : ∀ x, Effects expr s x) : Saturated expr s ↔ ∀ a, s a :=
  ⟨fun sat a => sat a (fun x _ => full x),fun all a _ => all a⟩

open GrowthTests in
theorem restoresOmission :
    let partialPower := fun a : Nat => a ≠ 0
    FiniteGrowth shared ∧ ¬ Distinctive shared ∧
    Effects shared partialPower = Power frame 0 ∧ ¬ Saturated shared partialPower ∧
    completeProfile shared partialPower = (profiles frame).essence 0 ∧
    Saturated shared (completeProfile shared partialPower) := by
  intro partialPower
  have full (x) : Effects shared partialPower x :=
    ⟨x+1,Nat.succ_ne_zero _,above _ _ (by omega)⟩
  have eq : Effects shared partialPower = Power frame 0 :=
    funext fun x => propext ⟨fun _ => Or.inl rfl,fun _ => full x⟩
  have no : ¬ Saturated shared partialPower := fun sat => (fullCost full).mp sat 0 rfl
  obtain ⟨g,r,_,_,same⟩ := profilePower ground sharedProduction
  have zero := only r.1.1.1
  subst g
  obtain ⟨unchanged,closed,_⟩ := completion shared partialPower
  have test := same (profiles frame) (fun _ _ h => h)
    (completeProfile shared partialPower) (unchanged.trans eq)
  exact ⟨sharedGrowth,fun priv => no ((saturatedIff _).mpr priv _),eq,no,test.1.mpr closed,closed⟩

open HistoryTests LimitTests in
theorem separateOnly :
    Governed empty incompatible ∧ Conceivable incompatible 0 2 ∧
    ¬ ExerciseLaw empty incompatible ∧ ¬ Acting empty true 2 := by
  obtain ⟨governed,_,_,_,_,each,_,missing⟩ := impossibleAnswers
  refine ⟨governed,⟨trivial,each 0 2⟩,?_,fun act => missing act.2⟩
  intro law
  obtain ⟨g,r,all,_⟩ := exerciseInHistories (foundation false) product law
  rw [only r.1.1.1] at all
  exact missing (all 2 ⟨trivial,each 0 2⟩ true).2

open HistoryTests LimitTests in
theorem necessaryWithoutUnique :
    ExerciseLaw both blind ∧ Available product blind 0 ∧
    (∀ x w, Acting both w x) ∧ ¬ Settled both 0 true 2 := by
  obtain ⟨governed,_,_,en,possible,here,_,_,fail⟩ := indistinct
  have law : ExerciseLaw both blind :=
    ⟨governed,fun w x _ _ => possible _ x (Readout both blind w),fun w x _ => here w x⟩
  have ready : Available product blind 0 := by
    intro x follows
    refine ⟨en _ _ follows,fun k u => ?_⟩
    obtain ⟨a,all⟩ := possible 0 x u
    exact ⟨a,all k⟩
  obtain ⟨g,r,_,actual⟩ := exerciseInHistories (foundation false) product law
  rw [only r.1.1.1] at actual
  exact ⟨law,ready,fun x => actual ready x (Or.inl rfl),fail⟩

/-- A fixed law for an actor is compatible with silence at other
actors. The dormant mode still belongs to the formal causal range. -/
def selective : Order frame Bool Nat := { order with
  enabled := fun _ x => x ≠ 1
  acts := fun _ x a => x ≠ 1 ∧ a = x+1
  rule := fun _ _ _ => Iff.rfl }

theorem dormant :
    Ground frame ∧ ExerciseLaw selective.history selective.mechanism ∧
    Power frame 0 1 ∧ Follows production 0 1 ∧
    (∀ w, Acting selective.history w 2) ∧
    ¬ Available production selective.mechanism 0 ∧
    ¬ ∃ w, selective.history.present w 1 := by
  have expr : Follows production 0 1 := ⟨0,Or.inl rfl,Or.inr rfl⟩
  obtain ⟨g,r,actual,_⟩ := exerciseInHistories ground production (Order.exerciseLaw selective)
  rw [only r.1.1.1] at actual
  exact ⟨ground,Order.exerciseLaw _,Or.inl rfl,expr,
    actual 2 ⟨by change 2 ≠ 1; decide,fun _ _ => ⟨3,rfl⟩⟩,
    fun all => (all _ expr).1 rfl,fun ⟨_,_,no,_⟩ => no rfl⟩

/-- Paired modes express the same attribute. The switch permits
each pair to affect another mode, or reserves all causation for 0. -/
def output (x : Nat) := 2*(x/2)+3

def arena (on : Bool) : Frame Nat Nat Bool := { constantFrame with
  cause := fun x y => x = 0 ∨ (on = true ∧ output x = y) }

theorem foundation (on : Bool) : Ground (arena on) where
  classification := constantGround.classification
  cognition := by
    intro x y edge
    rcases edge with zero | ⟨_,rfl⟩
    · exact Or.inl zero
    · exact Or.inr (by unfold output; omega)
  existing := constantGround.existing
  reasons := ⟨(sourceAccount _ 0 (fun _ _ => True) (fun _ => Or.inl rfl)
    (fun _ _ => ⟨fun _ => Or.inr trivial,fun _ => trivial⟩)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := constantGround.unity
  fixed := constantGround.fixed
  abundant := constantGround.abundant
  joint := constantGround.joint
  endowed := constantGround.endowed

def pairs (on : Bool) : Production (arena on) where
  express x a := x/2 = a
  articulate x _ _ _ := ⟨x/2,rfl⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

theorem exclusive (on : Bool) : Distinctive (pairs on).express :=
  fun a => ⟨2*a,by change 2*a/2 = a; omega,fun b eq => by change 2*a/2 = b at eq; omega⟩

def play (on : Bool) : Order (arena on) Bool Nat where
  initial := true
  source _ := 0
  divine _ := by
    obtain ⟨g,r⟩ := root (foundation on)
    exact only r.1.1.1 ▸ r.1.1
  enabled _ _ := True
  law _ x := x+1
  acts _ x a := a = x+1
  rule _ _ _ := ⟨fun yes => ⟨trivial,yes⟩,And.right⟩
  event _ a := a

theorem active (on : Bool) : Realizes (pairs on) (play on) := fun _ _ _ => trivial

/-- Full realization, determinacy and invariance, together with
exclusive effects per attribute, still allow an inert mode. -/
theorem inert :
    let f := arena false
    Ground f ∧ Distinctive (pairs false).express ∧
    Power f 0 = Follows (pairs false) 0 ∧
    PowersOf (pairs false) 0 = f.has 0 ∧
    Invariable (play false).history 0 ∧
    (∀ w x, f.holds w x ∧ Acting (play false).history w x) ∧
    ModeOf f 2 0 ∧ (¬ ∃ y, f.cause 2 y) ∧
    ¬ ObservedPower (pairs false) (fun _ => True) := by
  intro f
  have op := Order.operation (active false)
  obtain ⟨g,r,power,attrs,_⟩ := p34 (foundation false) (pairs false)
  rw [only r.1.1.1] at power attrs
  obtain ⟨s,rs,inv⟩ := globalOrder (foundation false) (pairs false) op
    (fun ⟨_,edges⟩ => edges 0) (fun _ => rfl)
  rw [only rs.1.1.1] at inv
  have idle : ¬ ∃ y, f.cause 2 y := by simp [f,arena]
  have live (w x) : Acting (play false).history w x :=
    ⟨⟨x+1,rfl⟩,x+1,rfl⟩
  exact ⟨foundation false,exclusive false,power,attrs,inv,fun w x => ⟨trivial,live w x⟩,
    ⟨sub,by decide,Or.inr rfl,Or.inl rfl⟩,idle,
    fun obs => idle ((probeCost (foundation false) _ _).mp obs 2 trivial)⟩

def grouped : Probe Nat Unit :=
  fun u y _ => ∃ x, u x ∧ output x = y

theorem localGroups : LocalProbe (arena true) grouped := by
  intro u v y agree _
  exact ⟨fun ⟨x,hit,eq⟩ => ⟨x,(agree x (Or.inr ⟨rfl,eq⟩)).mp hit,eq⟩,
    fun ⟨x,hit,eq⟩ => ⟨x,(agree x (Or.inr ⟨rfl,eq⟩)).mpr hit,eq⟩⟩

theorem readsGroups : ReadsPower (pairs true) (fun _ => True) grouped := by
  intro _ _ u v _ _ agree a _
  have iff (s : Nat → Prop) : Displays (pairs true) s a ↔ grouped s (2*a+3) () := by
    unfold Displays grouped
    constructor
    · rintro ⟨x,hit,eq⟩
      change x / 2 = a at eq
      exact ⟨x,hit,by unfold output; omega⟩
    · rintro ⟨x,hit,eq⟩
      unfold output at eq
      exact ⟨x,hit,by change x / 2 = a; omega⟩
  exact (iff u).trans ((agree _ ()).trans (iff v).symm)

/-- Distinct contributions need not be individually recoverable.
The legal event label of 2 is 3 but its detectable effect is 5. -/
theorem sharedOutput :
    Ground (arena true) ∧ LocalProbe (arena true) grouped ∧
    ReadsPower (pairs true) (fun _ => True) grouped ∧
    (∀ y k, grouped (· = 2) y k ↔ grouped (· = 3) y k) ∧
    (∀ x, ∃ y, (arena true).cause x y) ∧
    ¬ LocalProbe (arena true) (eventProbe (play true).history) := by
  refine ⟨foundation true,localGroups,readsGroups,?_,?_,?_⟩
  · intro y k
    simp [grouped,output]
  · intro x
    obtain ⟨y,_,cause,_⟩ := probeEffect (foundation true) (pairs true) localGroups readsGroups x trivial
    exact ⟨y,cause⟩
  · intro loc
    have wrong := (eventLocalIff _).mp loc true 2 3 rfl
    exact (by simp [arena,output] : ¬ (arena true).cause 2 3) wrong

/-- Actor 1 requires the affirmative answer from 2, which is
always available in the recorded histories. A hypothetical silent
input at 2 would request an answer no action can give. -/
def dependent : Mechanism frame Unit Unit Prop where
  test _ _ := True
  enabled _ _ := True
  uses i j := i.1 = 2 ∧ j.1 = 1
  causal := by
    rintro ⟨i,_⟩ ⟨j,_⟩ ⟨eq,one⟩
    change i = 2 at eq
    change j = 1 at one
    subst i j
    exact Or.inr ⟨by exact (by decide : (1 : Nat) ≠ 0),Or.inl rfl⟩
  answer _ x _ u := x = 1 → u 2 () True
  localAnswer := by
    intro _ x _ u v agree
    exact propext ⟨fun left one => (agree 2 () ⟨rfl,one⟩ True).mp (left one),
      fun right one => (agree 2 () ⟨rfl,one⟩ True).mpr (right one)⟩

def recorded : History frame Bool Unit where
  initial := false
  source _ := 0
  divine _ := divine
  present _ _ := True
  acts _ _ _ := True
  event x _ := x+1
  precedes _ := EventOrder frame (fun x (_ : Unit) => x+1) (fun _ _ => True)

theorem untested :
    ExerciseLaw recorded dependent ∧ Tested recorded dependent 0 1 ∧
    (∀ w, Acting recorded w 1) ∧ ¬ Conceivable dependent 0 1 := by
  have fits (w x) : Fits recorded dependent w x () :=
    fun _ => propext ⟨fun _ _ => ⟨(),trivial,rfl⟩,fun _ => trivial⟩
  have law : ExerciseLaw recorded dependent :=
    ⟨fun w x a => ⟨fun _ => ⟨trivial,fits w x⟩,fun _ => trivial⟩,
      fun w x _ _ => ⟨(),fits w x⟩,fun _ _ _ => trivial⟩
  obtain ⟨g,r⟩ := root ground
  rw [only r.1.1.1] at r
  have active (w) : Acting recorded w 1 := ⟨trivial,(),trivial⟩
  refine ⟨law,(testedIff law r 1).mpr active,active,?_⟩
  intro able
  obtain ⟨a,eq⟩ := able.2 () (fun _ _ _ => False)
  have impossible : (1 : Nat) = 1 → False := Eq.mp eq trivial
  exact impossible rfl

end Ethica.Proofs.I.PowerTests
