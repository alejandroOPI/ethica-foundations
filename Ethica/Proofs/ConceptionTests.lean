import Ethica.Proofs.Conception
import Ethica.Proofs.JointAnswers

namespace Ethica.Proofs.I.ConceptionTests
open Witness PowerTests Conception

theorem power : CausalPower.Universal (profiles frame) ((profiles frame).essence 0) := by
  obtain ⟨g,r,_,_,yes⟩ := p34 ground production
  rw [only r.1.1.1] at yes
  exact (yes (profiles frame) (fun _ _ eq => eq) _).mpr rfl

theorem supplier (n) : Proof (profiles frame) dependent n 2 := by
  refine .byInputs (fun _ _ => trivial) (fun _ _ => False) (by simp) (by simp) ?_
  intro g name ks offers _
  exact ⟨(), fun k _ => by simp [dependent]⟩

theorem supplied (n) : Proof (profiles frame) dependent n 1 := by
  refine .byInputs (fun _ _ => trivial) (fun ks y => () ∈ ks ∧ y = 2) ?_ ?_ ?_
  · rintro ks _ ⟨k,rfl⟩
    exact ⟨(),k,(),rfl,rfl⟩
  · rintro ks _ ⟨k,rfl⟩
    exact supplier _
  · intro g name ks offers required
    refine ⟨(),?_⟩
    rintro ⟨⟩ mem
    obtain ⟨a,hit⟩ := required _ ⟨mem,rfl⟩
    exact propext ⟨fun _ _ => ⟨a,hit,rfl⟩,fun _ => trivial⟩

theorem absent : ¬ Necessary frame 1 :=
  fun all => (all false).elim (by decide : (1 : Nat) ≠ 0) Bool.false_ne_true

/-- The very same record becomes sound if both histories describe
the second world. This time the first world is never reached. -/
theorem beyondSeparate :
    Proof (profiles frame) dependent ((profiles frame).essence 0) 1 ∧
    ¬ Conceivable dependent 0 1 ∧
    Governed recorded dependent ∧ ClosedAnswers dependent.test ∧
    (∀ w, Acting recorded w 1) ∧ ¬ Necessary frame 1 ∧
    (¬ ∀ i y a, recorded.acts i y a → frame.holds i y) ∧
    (∀ i y a, recorded.acts i y a → frame.holds true y) ∧
    ¬ Function.Surjective (fun _ : Bool => true) := by
  obtain ⟨law,_,acts,no⟩ := untested
  exact ⟨supplied _,no,law.rule,closedFinite _ [()] (by simp),acts,absent,
    fun sound => absent fun w => sound w 1 () trivial,fun _ _ _ _ => .inr rfl,
    fun cover => (cover false).elim fun _ eq => Bool.false_ne_true eq.symm⟩

def restricted : Mechanism frame (List Nat) Nat Prop :=
  { allOn with enabled := fun _ x => x = 0 ∨ x = 1 }

def dark : History frame Bool (List Nat) := { noList with
  acts := fun _ x a => x = 0 ∧ ∀ k, ¬ lit a k
  present := fun _ x => x = 0 }

theorem noClosure :
    Proof (profiles frame) restricted ((profiles frame).essence 0) 1 ∧
    Governed dark restricted ∧ (∀ w x a, dark.acts w x a → frame.holds w x) ∧
    (∀ w, Acting dark w 0) ∧ ¬ ClosedAnswers restricted.test ∧ ¬ Necessary frame 1 := by
  obtain ⟨_,law,_,_,_,no,_⟩ := finiteSwitches
  refine ⟨?_,?_,fun _ _ _ h => .inl h.1,fun w => ⟨rfl,[],rfl,by simp [lit]⟩,no,absent⟩
  · refine .byInputs (fun _ _ => .inr rfl) (fun _ _ => False) (by simp) (by simp) ?_
    intro g name ks offers _
    exact ⟨ks,fun _ mem => propext ⟨fun _ => rfl,fun _ => mem⟩⟩
  · intro w x a
    constructor
    · rintro ⟨rfl,off⟩
      exact ⟨.inl rfl,((law w 0 a).mp ⟨by decide,off⟩).2⟩
    · rintro ⟨on,fit⟩
      obtain ⟨ne,off⟩ := (law w x a).mpr ⟨trivial,fit⟩
      exact ⟨on.resolve_right ne,off⟩

namespace Live
open LimitTests

/-- The source and actor 1 act in both worlds. Actor 1 needs
the source's affirmative answer. Actor 2 would be enabled under
another nature. It is present only in the second world. -/
def law : Mechanism (model false) Unit Unit Prop where
  test _ _ := True
  enabled g x := x = 0 ∨ (x = 1 ∧ g = 0) ∨ (x = 2 ∧ g = 2)
  uses i j := i.1 = 0 ∧ j.1 = 1
  causal _ _ edge := .inl edge.1
  answer _ x _ u := x = 1 → u 0 () True
  localAnswer _ _ _ _ _ agree := propext
    ⟨fun l one => (agree 0 () ⟨rfl,one⟩ True).mp (l one),
      fun r one => (agree 0 () ⟨rfl,one⟩ True).mpr (r one)⟩

def record : History (model false) Bool Unit where
  initial := false
  source _ := 0
  divine := actions.divine
  acts _ x _ := x ≤ 1
  present _ x := x ≤ 1
  event x _ := x
  precedes _ _ _ := False

theorem governed : Governed record law := by
  intro i x a
  have fit : Fits record law i x a :=
    fun _ => propext ⟨fun _ _ => ⟨(),Nat.zero_le _,rfl⟩,fun _ => trivial⟩
  have en : record.acts i x a ↔ law.enabled (record.source i) x := by
    simp [record,law]; omega
  exact ⟨fun h => ⟨en.mp h,fit⟩,fun h => en.mpr h.1⟩

theorem sound : ∀ i y a, record.acts i y a → (model false).holds i y :=
  fun _ _ _ h => .inl h

abbrev c := profiles (model false)

theorem name {g : Nat} (eq : c.essence g = c.essence 0) : g = 0 := by
  have yes : (model false).has g g := Eq.mpr (congrFun eq g) (.inl rfl)
  exact yes.resolve_right (Nat.ne_of_lt (Nat.lt_succ_self _))

theorem idea : Proof c law (c.essence 0) 1 := by
  refine .byInputs (fun _ eq => .inr (.inl ⟨rfl,name eq⟩))
    (fun ks y => () ∈ ks ∧ y = 0) ?_ ?_ ?_
  · rintro ks _ ⟨k,rfl⟩
    exact ⟨(),k,(),rfl,rfl⟩
  · rintro ks _ ⟨_,rfl⟩
    refine .byInputs (fun _ _ => .inl rfl) (fun _ _ => False) (by simp) (by simp) ?_
    exact fun _ _ _ _ _ => ⟨(),fun _ _ => by simp [law]⟩
  · intro g eq ks offers req
    refine ⟨(),?_⟩
    rintro ⟨⟩ mem
    obtain ⟨a,hit⟩ := req _ ⟨mem,rfl⟩
    exact propext ⟨fun _ _ => ⟨a,hit,rfl⟩,fun _ => trivial⟩

theorem realized :
    Necessary (model false) 1 ∧ (∀ w, ∃ a, record.acts w 1 a) ∧
    ¬ Conceivable law 0 1 ∧ ¬ Necessary (model false) 2 := by
  obtain ⟨g,r,_,_,idn⟩ := p34 (LimitTests.foundation false) product
  rw [only r.1.1.1] at idn
  have up := (idn c (fun _ _ h => h) _).mpr rfl
  obtain ⟨ex,acts⟩ := p35 (LimitTests.foundation false) product c (fun _ _ h => h)
    up idea (enacts governed) (closedFinite _ [()] (by simp)) id (fun w => ⟨w,rfl⟩) sound
  refine ⟨ex,acts,?_,fun all => (all false).elim (by decide : ¬ (2 : Nat) ≤ 1) Bool.false_ne_true⟩
  intro able
  obtain ⟨a,eq⟩ := able.2 () (fun _ _ _ => False)
  exact (show (1 : Nat) = 1 → False from Eq.mp eq trivial) rfl

/-- A genuine named nature supports the other conception, but it is
not the universal power. Its bearer exists in the second world. -/
theorem other :
    (model false).holds true 2 ∧ Proof c law (c.essence 2) 2 ∧
    ¬ CausalPower.Universal c (c.essence 2) ∧ ¬ Necessary (model false) 2 := by
  refine ⟨.inr rfl,?_,?_,fun all => (all false).elim (by decide : ¬ (2 : Nat) ≤ 1) Bool.false_ne_true⟩
  · refine .byInputs ?_ (fun _ _ => False) (by simp) (by simp)
      (fun _ _ _ _ _ => ⟨(),fun _ _ => by simp [law]⟩)
    intro g eq
    have yes : (model false).has g 1 := Eq.mpr (congrFun eq 1) (.inr rfl)
    refine .inr (.inr ⟨rfl,yes.resolve_left ?_⟩)
    rintro rfl
    exact (by decide : (2 : Nat) ≠ 0) (name eq.symm)
  · obtain ⟨g,r,_,_,idn⟩ := p34 (LimitTests.foundation false) product
    rw [only r.1.1.1] at idn
    exact fun up => (by decide : (2 : Nat) ≠ 0) (name ((idn c (fun _ _ h => h) _).mp up))

/-- The actual source reaches 2 in every I.34 solution. Neither
the proof of capacity under a different nature nor this causal
reach supplies a conception of 2 under the divine essence. -/
theorem reached :
    CausalPower.Universal c (c.essence 0) ∧ CausalPower.Trace c (c.essence 0) 2 ∧
    ¬ Proof c law (c.essence 0) 2 ∧ ¬ Necessary (model false) 2 := by
  obtain ⟨g,r,_,_,idn⟩ := p34 (LimitTests.foundation false) product
  rw [only r.1.1.1] at idn
  have up := (idn c (fun _ _ h => h) _).mpr rfl
  refine ⟨up,CausalPower.traceIff.mp up 2,?_,other.2.2.2⟩
  intro proof
  cases proof with
  | byInputs on _ _ _ _ => simpa [law] using on 0 rfl

end Live

namespace Circle

/-- 1 and 2 each require the other's response. Both may act together
and both may be silent. Only the root responds unconditionally. -/
def pair (x : Nat) := x = 1 ∨ x = 2

def ask : Mechanism frame Unit Unit Prop where
  test _ _ := True
  enabled _ x := x = 0 ∨ pair x
  uses i j := pair j.1 ∧ i.1 = 3 - j.1
  causal := by
    rintro ⟨y,_⟩ ⟨x,_⟩ ⟨inside,eq⟩
    change pair x at inside
    change y = 3 - x at eq
    unfold pair at inside
    refine .inr ⟨by omega,?_⟩
    rcases inside with rfl | rfl
    · exact .inl eq
    · exact .inr (.inl (by omega))
  answer _ x _ u := pair x → u (3-x) () True
  localAnswer _ x _ _ _ agree := propext
    ⟨fun l h => (agree _ () ⟨h,rfl⟩ True).mp (l h),
      fun r h => (agree _ () ⟨h,rfl⟩ True).mpr (r h)⟩

theorem partner {x} (h : pair x) : pair (3-x) := by
  unfold pair at *
  omega

def joint : History frame Bool Unit := { recorded with
  acts := fun w x _ => x = 0 ∨ (pair x ∧ w = true)
  present := fun w x => x = 0 ∨ (pair x ∧ w = true) }

theorem blocks :
    Obstruction (profiles frame) ask ((profiles frame).essence 0) pair := by
  intro x inside
  refine ⟨0,rfl,.inr ⟨[()],fun _ _ => False,?_,?_⟩⟩
  · rintro y ⟨_,_,_,_,eq⟩ outside
    change y = 3 - x at eq
    exact (outside (eq.symm ▸ partner inside)).elim
  · rintro ⟨a,fit⟩
    have test : pair x → ∃ _ : Unit, False ∧ True = True :=
      Eq.mp (fit () (by simp)) trivial
    obtain ⟨_,bad,_⟩ := test inside
    exact bad

theorem circular :
    Governed joint ask ∧ (∀ i x a, joint.acts i x a → frame.holds i x) ∧
    ClosedAnswers ask.test ∧ joint.acts true 1 () ∧ joint.acts true 2 () ∧
    ¬ joint.acts false 1 () ∧ ¬ joint.acts false 2 () ∧
    ¬ Proof (profiles frame) ask ((profiles frame).essence 0) 1 ∧ ¬ Necessary frame 1 := by
  refine ⟨?_,fun _ _ _ h => h.imp_right And.right,closedFinite _ [()] (by simp),
    .inr ⟨.inl rfl,rfl⟩,.inr ⟨.inr rfl,rfl⟩,
    by simp [joint],by simp [joint],(obstructionIff.mpr ⟨pair,blocks,.inl rfl⟩),absent⟩
  intro i x a
  constructor
  · rintro (zero | ⟨inside,yes⟩)
    · subst x
      exact ⟨.inl rfl,fun k => by simp [ask,pair]⟩
    · exact ⟨.inr inside,fun k => propext ⟨fun _ _ => ⟨(),.inr ⟨partner inside,yes⟩,rfl⟩,fun _ => trivial⟩⟩
  · rintro ⟨on,fit⟩
    by_cases inside : pair x
    · obtain ⟨_,h,_⟩ := (show pair x → Readout joint ask i (3-x) () True from
        Eq.mp (fit ()) trivial) inside
      have ne : 3-x ≠ 0 := by unfold pair at inside; omega
      exact .inr ⟨inside,(h.resolve_left ne).2⟩
    · exact .inl (on.resolve_right inside)

end Circle

/-- Even perfectly sound positive records can omit an enabled act.
Here only the implication from a fitting act to its occurrence fails. -/
def omitted : History frame Bool Unit := { recorded with
  acts := fun _ x _ => x = 0
  present := fun _ x => x = 0 }

theorem noEnactment :
    (∀ i x a, omitted.acts i x a →
      dependent.enabled (omitted.source i) x ∧ Fits omitted dependent i x a) ∧
    (∀ i y a, omitted.acts i y a → frame.holds i y) ∧
    (∀ i, Acting omitted i 0) ∧ ¬ Enacts omitted dependent ∧
    Proof (profiles frame) dependent ((profiles frame).essence 0) 1 ∧ ¬ Necessary frame 1 := by
  refine ⟨?_,fun _ _ _ eq => .inl eq,fun _ => ⟨rfl,(),rfl⟩,?_,supplied _,absent⟩
  · rintro i _ a rfl
    exact ⟨trivial,fun k => by simp [dependent]⟩
  · intro enactsAll
    have bad := enactsAll false 2 () trivial (fun _ => by simp [dependent])
    exact (by decide : (2 : Nat) ≠ 0) bad

end Ethica.Proofs.I.ConceptionTests
