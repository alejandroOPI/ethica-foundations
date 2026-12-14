import Ethica.Proofs.SecondOrder
import Ethica.Proofs.MindTests
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.II.SecondOrderTests

open I I.Witness PartII SecondOrder
open Tests (mentalScope mentalCalendar finiteAbove)

/-- Use the clock of II.9, with two aspects for the observer.
Positive multiples of three name thoughts. -/
def ideas : Ideas frame := { V.presentation with
  aspect := fun x => if x % 3 = 0 then 0 else 1
  thinking := by
    intro x
    change (if (3*x+3) % 3 = 0 then 0 else 1) = 0
    rw [ite_eq_left (by omega)] }

def products : Production frame where
  express x a := ideas.aspect x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

def basis : Concepts frame products.express Nat where
  name := id
  conceive a u := u (.inl a)
  form x u := u (.inl (ideas.aspect x))

theorem passage : Passage basis := by
  refine formerPassage basis ?_ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
  rintro x a _ (rfl : ideas.aspect x = a) _ formed
  exact formed

def explanation : ExplanationBy basis where
  via role x := role = .inl (ideas.aspect x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 := by rintro _ _ rfl _ formed; exact formed

def dates : Dating ideas mentalScope where
  dated := Tests.mentalDating.dated
  sound := Tests.mentalDating.sound
  complete := Tests.mentalDating.complete
  realized := Tests.mentalDating.realized

theorem closed : ThoughtSources ideas mentalScope := by
  rintro y x finite ⟨_,eq⟩
  have large : ¬ x ≤ 1 := fun small => finite.2 (fun _ _ => Or.inl small)
  change y = if (3*x+3) % 3 = 0 then 3*x+3+3 else 3*x+3+1 at eq
  have next : y = ideas.idea (x+1) := by
    change y = 3*(x+1)+3
    split at eq <;> omega
  rw [next,ideas.faithful]
  exact ⟨finiteAbove (by omega),rfl⟩

theorem live : LiveAt mentalScope true true := by
  intro x mode _
  by_cases one : x = 1
  · exact Or.inl ⟨0,one⟩
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  let y := if x % 3 = 0 then x+3 else x+1
  have gt : x < y := by unfold y; split <;> omega
  refine Or.inr ⟨y,⟨Nat.ne_of_gt gt,fun s => (by have := only s; omega),
    ⟨by omega,rfl⟩,Or.inr ⟨pos,?_⟩⟩,Or.inr rfl⟩
  unfold y
  split
  · exact Or.inr (Or.inr ⟨by assumption,rfl⟩)
  · exact Or.inl rfl

def observer : Observer ideas Bool where
  act y := y = ideas.idea 4
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨false,fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 4)
  includes := rfl
  view _ w := w

def inputs (x y : Nat) := x ≠ 0 ∧ (y = x+1 ∨ (x % 3 = 0 ∧ y = x+3))

def account : CausalAccount frame where
  rule x req := req = inputs x
  exerts w _ _ := w = true
  produces := by
    rintro _ _ rfl _ ⟨pos,h|h⟩
    · exact Or.inr ⟨pos,Or.inl h⟩
    · exact Or.inr ⟨pos,Or.inr (Or.inr h)⟩
  external := by rintro _ _ rfl _ h; unfold inputs at h; omega
  present _ _ _ yes := Or.inr yes
  covers _ _ here := ⟨_,rfl,fun _ req => here.resolve_left req.1⟩
  sufficient := by
    rintro x _ rfl _ acts
    by_cases zero : x = 0
    · exact Or.inl zero
    · exact Or.inr (acts (x+1) ⟨zero,Or.inl rfl⟩)

def event (x y : Nat) := x = 4 ∧ y = 3

theorem registered : Registration observer account event where
  dated := by
    rintro _ _ _ ⟨_,rfl⟩ w
    change 12 = 0 ∨ w = true ↔ 3 = 0 ∨ w = true
    simp
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨inputs 3,rfl,⟨by decide,Or.inl rfl⟩,fun _ _ => rfl⟩
  stable _ _ _ _ _ _ _ same := Eq.symm same

def probe : Probe Nat Unit := fun u e _ => u 4 ∧ e = 3

def evidence : BodyEvidence observer products account 4 Unit where
  event := event
  domain := (· = 4)
  q := probe
  reg := registered
  locality := by
    intro u v e agree k
    by_cases eq : e = 3
    · subst e
      exact and_congr (agree 4 (Or.inr ⟨by decide,Or.inl rfl⟩)) Iff.rfl
    · simp [probe,eq]
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 4 ↔ v 4 := by simpa [probe] using same 3 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨4,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨4,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := by
    rintro x e eq ⟨k,diff⟩
    have three : e = 3 := by
      apply Classical.byContradiction
      intro no
      exact diff (by simp [probe,no])
    exact ⟨⟨eq,three⟩,fun s => (by have := only s; omega)⟩
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,p12 observer ground registered 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if e % 3 = 0 then 0 else 1) = 1 ∨ (if e % 3 = 0 then 0 else 1) = 0
    split <;> simp
  add := by
    intro u e k
    constructor
    · exact fun hit => ⟨4,hit.1,rfl,hit.2⟩
    · rintro ⟨_,yes,rfl,eq⟩
      exact ⟨yes,eq⟩
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

theorem atWorld (x : Nat) (large : 2 ≤ x) (v : Bool) :
    mentalScope.present x v v ↔ frame.holds v x := by
  change x ≤ 1 ∨ v = true ↔ x = 0 ∨ v = true
  simp [show ¬ x ≤ 1 by omega,show x ≠ 0 by omega]

/-- The full II.20 application identifies a first thought and
exhibits both regresses in a single root. -/
theorem integrated :
    First observer.toActivity 15 ∧
    (∀ u, Actual order u 15 ∧ Actual order u 48) ∧
    Paired dates explanation 0 true true 4 := by
  have mental (x) (_ : ModeWithGap mentalScope x) :
      ¬ Substance frame (ideas.idea x) ∧ products.express (ideas.idea x) ideas.thought :=
    ⟨(Tests.ideaMode (.inl x)).1,ideas.thinking x⟩
  obtain ⟨_,first,g,rooted,_,_,_,all,pair⟩ := byTwoChoices observer ground products evidence order
    (fun _ _ _ => trivial) mentalCalendar dates explanation passage mental
    (III.EndeavourTests.back.onTargets _) id (atWorld 4 (by decide))
    (fun v _ => closed.choose _ _ _ _) live
  have zero := only rooted.1.1.1
  subst g
  exact ⟨first,all,pair⟩

theorem aligned :
    IdeaEvents.agrees ideas 4 ∧ IdeaEvents.agrees ideas 15 :=
  agreements integrated.2.2 id (atWorld 4 (by decide)) (atWorld 15 (by decide))
    (atWorld 48 (by decide))

/-- The obstruction concerns the first step of every possible
choice of the two chains. -/
theorem noLift (s u : Nat → Nat) (left : Chain dates explanation 0 true true 15 s)
    (right : Chain dates explanation 0 true true 48 u) :
    s 1 = 18 ∧ u 1 = 51 ∧ ideas.idea (s 1) ≠ u 1 := by
  have a := (left.2 0).2.2.1
  have b := (right.2 0).2.2.1
  rw [left.1] at a
  rw [right.1] at b
  have first : s 1 = 18 := a.2
  have second : u 1 = 51 := b.2
  exact ⟨first,second,by rw [first,second]; decide⟩

/-- The idea of 18 is 57. It occurs and is objectively required by
48 but is neither its immediate via source nor its direct cause. -/
theorem differentInputs :
    ∃ s u, Chain dates explanation 0 true true 15 s ∧ Chain dates explanation 0 true true 48 u ∧
      s 1 = 18 ∧ u 1 = 51 ∧ ideas.idea (s 1) = 57 ∧
      mentalScope.present 57 true true ∧ IdeaOrder frame ideas 57 48 ∧
      ¬ mentalScope.via 57 48 ∧ ¬ frame.cause 57 48 := by
  obtain ⟨s,⟨start,steps⟩,lifted⟩ := integrated.2.2.first
  obtain ⟨u,⟨next,more⟩⟩ := integrated.2.2.second
  obtain ⟨eighteen,fiftyOne,_⟩ := noLift s u ⟨start,steps⟩ ⟨next,more⟩
  have use := lifted 0
  rw [start,show s (0+1) = 18 from eighteen] at use
  have present := (lifted 1).1
  rw [eighteen] at present
  exact ⟨s,u,⟨start,steps⟩,⟨next,more⟩,eighteen,fiftyOne,by rw [eighteen]; rfl,
    present,use.2,by simp [mentalScope],by simp [frame]⟩

end Ethica.Proofs.II.SecondOrderTests
