import Ethica.Proofs.PresentContributions
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.DurationKnowledgeTests

open I PartII Profiles DurationKnowledge

/-- Presence at birth and a last date. Use II.20's causal graph
and observer, varying only access to the second coordinate. -/
def frame : Frame Nat Nat (Bool × Nat) where
  inside := Witness.frame.inside
  needs := Witness.frame.needs
  cause := Witness.frame.cause
  common := Witness.frame.common
  holds v := Witness.frame.holds v.1
  has := Witness.frame.has
  limitedBy := Witness.frame.limitedBy

def ideas : Ideas frame where
  thought := SecondOrderTests.ideas.thought
  extension := SecondOrderTests.ideas.extension
  distinct := SecondOrderTests.ideas.distinct
  idea := SecondOrderTests.ideas.idea
  object := SecondOrderTests.ideas.object
  faithful := SecondOrderTests.ideas.faithful
  aspect := SecondOrderTests.ideas.aspect
  thinking := SecondOrderTests.ideas.thinking

def powers : Production frame where
  express := SecondOrderTests.products.express
  articulate := SecondOrderTests.products.articulate
  efficacy := SecondOrderTests.products.efficacy

def account : CausalAccount frame where
  rule := SecondOrderTests.account.rule
  exerts v := SecondOrderTests.account.exerts v.1
  produces := SecondOrderTests.account.produces
  external := SecondOrderTests.account.external
  present v := SecondOrderTests.account.present v.1
  covers v := SecondOrderTests.account.covers v.1
  sufficient x req rule v := SecondOrderTests.account.sufficient x req rule v.1

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨(true,0),4,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def clock : Scope frame Nat where
  present x w t := x = 0 ∨ w.1 = true ∧ t ≤ w.2
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = x+1

theorem laws : DatedLaws clock where
  absolute _ _ _ _ bad := bad.elim
  transmits := by
    rintro _ _ ⟨_,rfl⟩ _ _ present
    exact Or.inr (present.resolve_left (Nat.succ_ne_zero _))

theorem live (v : Bool × Nat) (t : Nat) : LiveAt clock v t := by
  intro x mode present
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  exact Or.inr ⟨x+1,⟨by omega,fun s => Nat.succ_ne_zero x (Witness.only s),
    ⟨ne,rfl⟩,Or.inr ⟨ne,Or.inl rfl⟩⟩,Or.inr (present.resolve_left ne)⟩

def dates : Dating ideas clock where
  dated z v := clock.present (ideas.object z) v
  sound _ _ _ := id
  complete x _ _ := by rw [ideas.faithful]; exact id
  realized := by
    intro x mode v t
    have ne : x ≠ 0 := fun eq => mode.1 (eq.symm ▸ Witness.sub)
    rw [ideas.faithful]
    change 3*x+3 = 0 ∨ _ ↔ x = 0 ∨ _
    simp [ne]

theorem aligned (x : Nat) (_ : x ≠ 0) (v : Bool × Nat) :
    clock.present x v 0 ↔ frame.holds v x := by
  simp [clock,frame,Witness.frame]

theorem renew (x n : Nat) (_ : x ≠ 0) : renewal clock x (true,n) 0 := by
  intro y _ _ u t _ _
  refine ⟨(true,t+1),?_,Or.inr ⟨rfl,Nat.le_refl _⟩⟩
  funext z
  simp [snapshot,clock]

theorem stop (x n : Nat) (_ : x ≠ 0) : exhaustion clock x (true,n) := by
  apply finiteEnds [x+1]
  · intro y link
    simp [link.2.2.1.2]
  · intro y link
    refine ⟨n+1,fun t le here => ?_⟩
    have eq : y = x+1 := link.2.2.1.2
    have upper : t ≤ n := (here.resolve_left (by omega)).2
    omega

def viewer (read : Nat → Nat) (n : Nat) : Observer ideas (Bool × Nat) where
  act y := y = ideas.idea 4
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := (true,n)
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨(false,n),fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 4)
  includes := rfl
  view _ v := (v.1,read v.2)

private theorem registered (read : Nat → Nat) (n : Nat) :
    Registration (viewer read n) account SecondOrderTests.event where
  dated x e mem hit v := SecondOrderTests.registered.dated x e mem hit v.1
  active := SecondOrderTests.registered.active
  stable _ _ _ _ _ _ _ same := (congrArg Prod.fst same).symm

def evidence (read : Nat → Nat) (n : Nat) :
    BodyEvidence (viewer read n) powers account 4 Unit where
  event := SecondOrderTests.event
  domain := (· = 4)
  q := SecondOrderTests.probe
  reg := registered read n
  locality := SecondOrderTests.evidence.locality
  readable := by
    intro g rooted
    have old : Root Witness.frame g := ⟨rooted.1, fun x =>
      ⟨(rooted.2 x).1,(rooted.2 x).2.1,fun w => (rooted.2 x).2.2 (w,0)⟩⟩
    exact SecondOrderTests.evidence.readable g old
  covered := SecondOrderTests.evidence.covered
  realized := SecondOrderTests.evidence.realized
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,p12 _ ground (registered read n) 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if e % 3 = 0 then 0 else 1) = 1 ∨ (if e % 3 = 0 then 0 else 1) = 0
    split <;> simp
  add := SecondOrderTests.evidence.add
  channels := SecondOrderTests.evidence.channels
  identify := SecondOrderTests.evidence.identify

theorem inventory (v : Bool × Nat) (x : Nat) : clock.present x v 0 ↔ frame.holds v x := by
  simp [clock,frame,Witness.frame]

theorem necessaryInputs (read : Nat → Nat) (n : Nat) :
    PresentContributions.required (viewer read n) account SecondOrderTests.event := by
  intro _ _ req law _ _ alt other z part
  have same : req = alt := law.trans other.symm
  exact same ▸ part

/-- The ordinary report reads exactly what is preserved by repeating
the exercises. This proof uses the event and its body input alone. -/
theorem fromExercises (n : Nat) (v : Bool × Nat)
    (again : PresentContributions.repeats (viewer (fun _ => 0) n)
      account SecondOrderTests.event v) :
    (viewer (fun _ => 0) n).view 15 (true,n) = (viewer (fun _ => 0) n).view 15 v := by
  obtain ⟨req,law,key,acts⟩ :=
    (registered (fun _ => 0) n).active 4 3 rfl ⟨rfl,rfl⟩
  have on : v.1 = true := again 3 ⟨rfl,rfl⟩ req law key acts 4 key
  exact Prod.ext on.symm rfl

theorem limited (n : Nat) (v : Bool × Nat) (same : snapshot clock 0 (true,n) = snapshot clock 0 v) :
    (viewer (fun _ => 0) n).view 15 (true,n) = (viewer (fun _ => 0) n).view 15 v :=
  PresentContributions.limited ground (registered _ n) inventory
    (necessaryInputs _ _) (fromExercises n) v same

/-- Even knowing that the body is alive, the observer cannot
settle any sufficiently late date. The prior ideas suffice, with
the idea of the body itself excluded. -/
theorem ordinary (n : Nat) :
    let o := viewer (fun _ => 0) n
    First o.toActivity 15 ∧
    Settled (o.view 15) (fun v => clock.present 4 v 0) o.now ∧
    KnowsDuration clock (prior dates 4) 4 o.now ∧
    ¬ KnowsDuration clock (o.view 15) 4 o.now ∧
    ∃ bound, ∀ t, bound ≤ t → ¬ Settled (o.view 15) (fun v => clock.present 4 v t) o.now := by
  intro o
  obtain ⟨_,first,all⟩ := durationOfBody o ground powers (evidence _ _) laws live dates 0
    (aligned _ (by decide)) (renew _ _ (by decide)) (stop _ _ (by decide)) (limited n)
  refine ⟨first,fun v same => propext ?_,all⟩
  exact ⟨fun _ => Or.inr ⟨(congrArg Prod.fst same).symm,Nat.zero_le _⟩,
    fun _ => Or.inr ⟨rfl,Nat.zero_le _⟩⟩

/-- Follow the difference between two lives at each step of I.28.
Here the names of successive suppliers really are distinct. -/
theorem upstream (n : Nat) :
    ∃ a, Upstream clock (true,n+1) (n+1) 4 a ∧ Function.Injective a ∧
    ∀ k, prior dates (a k) (true,n+1) (ideas.idea (a (k+1))) (n+1) ∧
      ¬ dates.dated (ideas.idea (a (k+1))) (true,n) (n+1) ∧
      IdeaOrder frame ideas (ideas.idea (a (k+1))) (ideas.idea (a k)) := by
  have mode : ModeWithGap clock 4 := ⟨fun s => (by decide : 4 ≠ 0) (Witness.only s),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
  have yes : clock.present 4 (true,n+1) (n+1) := Or.inr ⟨rfl,Nat.le_refl _⟩
  have no : ¬ clock.present 4 (true,n) (n+1) :=
    fun h => Nat.not_succ_le_self n (h.resolve_left (by decide)).2
  obtain ⟨a,chain,diff⟩ := DurationKnowledge.trace ground laws dates (live _ _) mode yes no
  have formula (k) : a k = 4 + k := by
    induction k with
    | zero => exact chain.1
    | succ k ih =>
      have step : a (k+1) = a k + 1 := (chain.2 k).2.2.2.1.2
      omega
  exact ⟨a,chain,fun {k l} eq => by rw [formula,formula] at eq; omega,
    fun k => ⟨(diff k).1,(diff k).2.1,(diff k).2.2.1⟩⟩

/-- The exact price of access to a forecast. Only isolation of the
actual cutoff is required, not an injective code for all lifetimes. -/
theorem forecastIff (read : Nat → Nat) (n : Nat) :
    KnowsDuration clock ((viewer read n).view 15) 4 (true,n) ↔
      ∀ k, read n = read k → n = k := by
  constructor
  · intro knows k same
    have datesAt := knows (true,k) (Prod.ext rfl same)
    have left : n ≤ k := ((datesAt n).mp
      (Or.inr ⟨rfl,Nat.le_refl n⟩)).resolve_left (by decide) |>.2
    have right : k ≤ n := ((datesAt k).mpr
      (Or.inr ⟨rfl,Nat.le_refl k⟩)).resolve_left (by decide) |>.2
    exact Nat.le_antisymm left right
  · intro isolate v eq
    have fst := congrArg Prod.fst eq
    have same : (true,n) = v :=
      Prod.ext fst (isolate _ (congrArg Prod.snd eq))
    rw [same]
    exact fun _ => Iff.rfl

def warning (n : Nat) := if n = 0 then 0 else 1

/-- A single warning of loss before the next tick suffices in
precisely one case. The body evidence, causal regress, renewal
and exhaustion continue to hold. -/
theorem informed :
    Nonempty (BodyEvidence (viewer warning 0) powers account 4 Unit) ∧
    renewal clock 4 (true,0) 0 ∧ exhaustion clock 4 (true,0) ∧
    (∀ n, KnowsDuration clock ((viewer warning n).view 15) 4 (true,n) ↔ n = 0) ∧
    ¬ (∀ v, snapshot clock 0 (true,0) = snapshot clock 0 v →
      (viewer warning 0).view 15 (true,0) = (viewer warning 0).view 15 v) := by
  refine ⟨⟨evidence _ _⟩,renew _ _ (by decide),stop _ _ (by decide),?_,?_⟩
  · intro n
    rw [forecastIff]
    cases n with
    | zero =>
      refine ⟨fun _ => rfl,fun _ k eq => ?_⟩
      cases k
      · rfl
      · exact (Nat.zero_ne_one eq).elim
    | succ k =>
      exact ⟨fun alone => (Nat.ne_of_lt (Nat.lt_succ_self _) (alone (k+2) rfl)).elim,
        fun bad => (Nat.succ_ne_zero _ bad).elim⟩
  · intro fixed
    have eq := fixed (true,1) (by funext z; simp [snapshot,clock])
    exact Nat.zero_ne_one (congrArg Prod.snd eq)

/-- The warning gives information beyond every exercised rule.
At each sufficiently late date the body is absent in the actual
history but could be present with every actual exercise repeated. -/
theorem warningBeyond :
    let o := viewer warning 0
    KnowsDuration clock (o.view 15) 4 o.now ∧
      ∃ b, 0 < b ∧ ∀ n, b ≤ n → ∃ v,
        snapshot clock 0 o.now = snapshot clock 0 v ∧
        PresentContributions.extra o account SecondOrderTests.event v ∧
        (∀ y, o.sees y → frame.holds v y) ∧ clock.present 4 v n := by
  intro o
  have knows := (informed.2.2.2.1 0).mpr rfl
  have mode : ModeWithGap clock 4 :=
    ⟨fun sub => (by decide : 4 ≠ 0) (Witness.only sub),
      fun all => by simpa [clock] using all (false,0) 0⟩
  obtain ⟨b,late,each⟩ := PresentContributions.unanswered ground (registered warning 0)
    laws live dates inventory mode (Or.inr ⟨rfl,Nat.le_refl _⟩)
    informed.2.1 ⟨_,rfl,informed.2.2.1⟩ (necessaryInputs _ _)
  refine ⟨knows,b,late,fun n le => ?_⟩
  obtain ⟨v,same,replay,see,diff⟩ := each n le
  have absent : ¬ clock.present 4 o.now n := by
    change ¬ (4 = 0 ∨ true = true ∧ n ≤ 0)
    omega
  exact ⟨v,same,⟨replay,fun eq => diff (propext (knows v eq n))⟩,see,
    Classical.byContradiction fun no => diff (propext (iff_of_false absent no))⟩

end Ethica.Proofs.II.DurationKnowledgeTests
