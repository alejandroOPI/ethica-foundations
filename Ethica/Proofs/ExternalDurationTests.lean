import Ethica.Proofs.ExternalDuration
import Ethica.Proofs.DurationKnowledgeTests

namespace Ethica.Proofs.II.ExternalDurationTests

open I DurationKnowledge DurationKnowledgeTests

abbrev W := Bool × Nat

theorem singular (x : Nat) (ne : x ≠ 0) : ModeWithGap clock x :=
  ⟨fun s => ne (Witness.only s),fun all =>
    Bool.false_ne_true (((all (false,0) 0).resolve_left ne).1)⟩

/-- At every actual lifespan the observer has a registered body 4.
The present inventory leaves the duration of external mode 5 open. -/
theorem other (n : Nat) :
    let o := viewer (fun _ => 0) n
    (∀ x, o.object x ↔ x = 4) ∧ First o.toActivity 15 ∧
    KnowsDuration clock (prior dates 5) 5 (true,n) ∧
    ¬ KnowsDuration clock (o.view 15) 5 (true,n) ∧
    ∃ b, 0 < b ∧ ∀ k, b ≤ k → diverge dates (o.view 15) 5 (true,n) 0 k := by
  intro o
  let ev := evidence (fun _ => 0) n
  obtain ⟨objects,_⟩ := byResponseProfiles o ground ev.reg powers ev.locality ev.readable ev.covered
    ev.realized 4 ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨_,first,rest⟩ := p31 o ground laws live dates
    (fun mem => (by decide : 5 ≠ 4) ((objects 5).mp mem)) (singular 5 (by decide))
    (Or.inr ⟨rfl,Nat.zero_le n⟩) (renew 5 n (by decide))
    ⟨(true,n),rfl,stop 5 n (by decide)⟩ (limited n)
  exact ⟨objects,first,rest⟩

/-- The calendar for a particular thing and the calendar for the
body coincide here. A report of the latter defeats the inference
to ignorance even though all the source hypotheses still hold. -/
theorem bodilyForecast (n : Nat) :
    renewal clock 5 (true,n) 0 ∧ exhaustion clock 5 (true,n) ∧
    KnowsDuration clock (clock.present 4) 5 (true,n) ∧
    ¬ ∀ v, snapshot clock 0 (true,n) = snapshot clock 0 v →
      clock.present 4 (true,n) = clock.present 4 v := by
  have knows : KnowsDuration clock (clock.present 4) 5 (true,n) := by
    intro v eq k
    simpa [clock] using (congrFun eq k).to_iff
  exact ⟨renew _ _ (by decide),stop _ _ (by decide),knows,fun reads =>
    (uncertain ground laws live dates (singular 5 (by decide)) (Or.inr ⟨rfl,Nat.zero_le n⟩)
      (renew 5 n (by decide)) (stop 5 n (by decide)) reads).2.1 knows⟩

/-- Test the schedule at every date. The local rule copies the
answer at that date from the next cause. At the root it says yes. -/
abbrev Schedule := Nat → Prop

def history : History frame W Schedule where
  initial := (true,0)
  source _ := 0
  divine _ := Witness.divine
  present _ _ := True
  acts v x a := ∀ k, a k ↔ x = 0 ∨ clock.present (x+1) v k
  event x _ := x
  precedes _ x y := frame.cause x y

def mechanism : Mechanism frame Schedule Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses u v := v.1 ≠ 0 ∧ u.1 = v.1+1 ∧ u.2 = v.2
  causal _ _ edge := Or.inr ⟨edge.1,Or.inl edge.2.1⟩
  answer _ x k u := x = 0 ∨ u (x+1) k True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases zero : x = 0
    · simp [zero]
    · exact or_congr Iff.rfl (agree _ _ ⟨zero,rfl,rfl⟩ True)

theorem actIff (v : W) (x : Nat) (a : Schedule) :
    history.acts v x a ↔ a = clock.present x v := by
  constructor
  · intro act
    exact funext fun k => propext (by simpa [clock] using act k)
  · rintro rfl k
    simp [clock]

theorem operation : Operation powers history mechanism where
  law := by
    intro v x a
    have read (k) : Readout history mechanism v (x+1) k True ↔ clock.present (x+1) v k := by
      unfold Readout
      simp [actIff,mechanism]
    constructor
    · intro act
      refine ⟨trivial,fun k => propext ?_⟩
      exact (act k).trans (or_congr Iff.rfl (read k).symm)
    · rintro ⟨_,fit⟩ k
      exact (fit k).to_iff.trans (or_congr Iff.rfl (read k))
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => mechanism.answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

theorem recorded (x : Nat) : reads history clock x :=
  ⟨id,fun v a act => ((actIff v x a).mp act).symm⟩

/-- All positive modes, including the observer's own body, witness
the corollary under one common operational law. -/
theorem everyMode (n : Nat) :
    let signal := (viewer (fun _ => 0) n).view 15
    (∀ v x, I.Settled history 0 v x) ∧
    ∀ x, x ≠ 0 → ¬ KnowsDuration clock signal x (true,n) ∧ ¬ GroundedAt mechanism x ∧
      ∃ b, 0 < b ∧ ∀ k, b ≤ k → openAt clock signal x (true,n) 0 k ∧
        ∃ u v, signal (true,n) = signal u ∧ signal (true,n) = signal v ∧
          Loss clock x u 0 k ∧ clock.present x v k ∧ ¬ SameInputs history mechanism u v x := by
  intro signal
  obtain ⟨g,rooted,all,unclear⟩ := DurationKnowledge.corollary ground laws live dates operation
    (w := (true,n)) (now := 0) (report := signal) (fun y finite _ => by
      have ne : y ≠ 0 := fun eq => finite.1 (eq.symm ▸ Witness.sub)
      exact ⟨renew y n ne,⟨_,rfl,stop y n ne⟩,recorded y⟩) (limited n)
  have zero := Witness.only rooted.1.1.1
  subst g
  exact ⟨all,fun x ne => unclear x (singular x ne) (Or.inr ⟨rfl,Nat.zero_le n⟩)⟩

/-- Zero in the second coordinate now selects a course with no
last date. The positive coordinates still give ordinary cutoffs. -/
def longClock : Scope frame Nat := { clock with
  present := fun x w k => x = 0 ∨ w.1 = true ∧ (w.2 = 0 ∨ k ≤ w.2) }

theorem longLaws : DatedLaws longClock where
  absolute _ _ _ _ bad := bad.elim
  transmits := by
    rintro _ _ ⟨_,rfl⟩ _ _ present
    exact Or.inr (present.resolve_left (Nat.succ_ne_zero _))

theorem longLive (v : W) (n : Nat) : LiveAt longClock v n := by
  intro x mode present
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  exact Or.inr ⟨x+1,⟨by omega,fun s => Nat.succ_ne_zero x (Witness.only s),
    ⟨ne,rfl⟩,Or.inr ⟨ne,Or.inl rfl⟩⟩,Or.inr (present.resolve_left ne)⟩

def longDates : Dating ideas longClock where
  dated z v := longClock.present (ideas.object z) v
  sound _ _ _ := id
  complete x _ _ := by rw [ideas.faithful]; exact id
  realized := by
    intro x mode v n
    have ne : x ≠ 0 := fun eq => mode.1 (eq.symm ▸ Witness.sub)
    rw [ideas.faithful]
    change 3*x+3 = 0 ∨ _ ↔ x = 0 ∨ _
    simp [ne]

/-- The corollary cannot imply actual destruction. Every date of
5 is present in the chosen course. The view admits an alternative
in which the contributing sources cease. -/
theorem survives :
    let o := viewer (fun _ => 0) 0
    (∀ n, longClock.present 5 o.now n) ∧ ¬ exhaustion longClock 5 o.now ∧
    ¬ KnowsDuration longClock (o.view 15) 5 o.now ∧
    ∃ b, 0 < b ∧ ∀ n, b ≤ n → diverge longDates (o.view 15) 5 o.now 0 n := by
  intro o
  have forever (x k) : longClock.present x o.now k := Or.inr ⟨rfl,Or.inl rfl⟩
  have mode : ModeWithGap longClock 5 :=
    ⟨(singular 5 (by decide)).1,fun all =>
      Bool.false_ne_true (((all (false,0) 0).resolve_left (by decide)).1)⟩
  have renewalHere : renewal longClock 5 o.now 0 :=
    fun y _ _ _ _ _ _ => ⟨o.now,rfl,forever y _⟩
  have alternative : canExpire longClock 5 o.now 0 := by
    refine ⟨(true,1),?_,2,?_⟩
    · funext x
      simp [snapshot,longClock,o,viewer]
    · intro n late y edge hit
      have eq : y = 6 := edge.2.2.1.2
      have ends : (1 : Nat) = 0 ∨ n ≤ 1 := (hit.resolve_left (by omega)).2
      omega
  have access (v) (eq : snapshot longClock 0 o.now = snapshot longClock 0 v) :
      o.view 15 o.now = o.view 15 v := by
    have there : longClock.present 5 v 0 := Eq.mp (congrFun eq 5) (forever 5 0)
    exact Prod.ext (there.resolve_left (by decide)).1.symm rfl
  obtain ⟨_,_,_,gap,choice⟩ := p31 o ground longLaws longLive longDates
    (by change ¬ (5 : Nat) = 4; decide) mode (forever 5 0) renewalHere alternative access
  refine ⟨forever 5,?_,gap,choice⟩
  rintro ⟨b,all⟩
  exact all b (Nat.le_refl _) 6 ⟨by decide,(singular 6 (by decide)).1,⟨by decide,rfl⟩,
    Or.inr ⟨by decide,Or.inl rfl⟩⟩ (forever 6 b)

end Ethica.Proofs.II.ExternalDurationTests
