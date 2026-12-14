import Ethica.Proofs.CalendarReflection
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.ConnectedMindTests

open I I.Witness PartII SecondOrder Form Regeneration BodilyKnowledge SelfAccess
open SecondOrderTests (event probe)

/-- Keep the previous series of ideas above 2. Give 0 the name 1,
leaving 3 available as an extended supply. Give 2 the unused name
11 so that the joint inputs 2 and 4 to 3 have the joint mental
counterparts 11 and 15 at 12. -/
def name (x : Nat) := if x = 0 then 1 else if x = 2 then 11 else 3*x+3

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := name
  object y := if y = 11 then 2 else y/3-1
  faithful := by intro x; unfold name; repeat' first | omega | split
  aspect x := if x = 1 ∨ x = 11 ∨ (6 ≤ x ∧ x % 3 = 0) then 0 else 1
  thinking := by intro x; unfold name; repeat' first | omega | split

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

/-- The change at 3 makes 4 its selected source. Elsewhere
the clock uses the same steps as the II.20 example. -/
def source (x : Nat) := if 6 ≤ x ∧ x % 3 = 0 then x+3 else x+1

def clock : Scope frame Bool := { scope with
  via := fun y x => 2 ≤ x ∧ y = source x }

theorem larger (x : Nat) : x < source x := by unfold source; split <;> omega

theorem calendar : DatedLaws clock where
  absolute := Witness.calendar.absolute
  transmits := by
    rintro _ x ⟨large,rfl⟩ _ _ (small | yes)
    · have := larger x
      omega
    · exact Or.inr yes

theorem live : LiveAt clock true true := by
  intro x mode _
  by_cases one : x = 1
  · exact Or.inl ⟨0,one⟩
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  have gt := larger x
  refine Or.inr ⟨source x,⟨Nat.ne_of_gt gt,fun s => (by have := only s; omega),
    ⟨by omega,rfl⟩,Or.inr ⟨pos,?_⟩⟩,Or.inr rfl⟩
  unfold source
  split
  · exact Or.inr (Or.inr ⟨by omega,rfl⟩)
  · exact Or.inl rfl

theorem high {x : Nat} (finite : ModeWithGap clock x) : 2 ≤ x :=
  Nat.lt_of_not_ge (fun small => finite.2 (fun _ _ => Or.inl small))

def dates : Dating ideas clock where
  dated y w t := clock.present (ideas.object y) w t
  sound _ _ _ := id
  complete x _ _ := by rw [ideas.faithful]; exact id
  realized := by
    intro x finite _ t
    rw [ideas.faithful]
    change name x ≤ 1 ∨ t = true ↔ x ≤ 1 ∨ t = true
    have := high finite
    have big : ¬ name x ≤ 1 := by unfold name; repeat' first | omega | split
    simp [big,show ¬ x ≤ 1 by omega]

theorem closed : ThoughtSources ideas clock := by
  rintro y x finite ⟨_,rfl⟩
  have := high finite
  have step : source (ideas.idea x) = ideas.idea (x+1) := by
    change source (name x) = name (x+1)
    unfold source name
    repeat' first | omega | split
  rw [step,ideas.faithful]
  exact ⟨Tests.finiteAbove (by omega),rfl⟩

theorem mental (x) (_ : ModeWithGap clock x) :
    ¬ Substance frame (ideas.idea x) ∧ products.express (ideas.idea x) ideas.thought := by
  refine ⟨fun s => ?_,ideas.thinking x⟩
  have zero : name x = 0 := only s
  unfold name at zero
  repeat' first | omega | split at zero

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

/-- Each positive mode requires its selected source. The body,
its affection and the idea of that affection also need their
lower neighbor. In particular 3 and 5 sustain 4 together. -/
def inputs (x y : Nat) :=
  x ≠ 0 ∧ (y = source x ∨ ((x = 3 ∨ x = 4 ∨ x = 12) ∧ x = y+1))

def account : CausalAccount frame where
  rule x req := req = inputs x
  exerts w _ _ := w = true
  produces := by
    rintro _ _ rfl _ ⟨pos,rfl|⟨_,edge⟩⟩
    · refine Or.inr ⟨pos,?_⟩
      unfold source
      split
      · exact Or.inr (Or.inr ⟨by omega,rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr ⟨pos,Or.inr (Or.inl edge)⟩
  external := by rintro _ _ rfl _ h; unfold inputs source at h; split at h <;> omega
  present _ _ _ yes := Or.inr yes
  covers _ _ here := ⟨_,rfl,fun _ req => here.resolve_left req.1⟩
  sufficient := by
    rintro x _ rfl _ acts
    by_cases zero : x = 0
    · exact Or.inl zero
    · exact Or.inr (acts (source x) ⟨zero,Or.inl rfl⟩)

theorem registered : Registration observer account event where
  dated := by
    rintro _ _ _ ⟨_,rfl⟩ w
    change 12 = 0 ∨ w = true ↔ 3 = 0 ∨ w = true
    simp
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨inputs 3,rfl,⟨by decide,Or.inl rfl⟩,fun _ _ => rfl⟩
  stable _ _ _ _ _ _ _ same := Eq.symm same

def evidence : BodyEvidence observer products account 4 Unit where
  event := event
  domain := (· = 4)
  q := probe
  reg := registered
  locality := SecondOrderTests.evidence.locality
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
  realized := SecondOrderTests.evidence.realized
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,p12 observer ground registered 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    simp only [OtherObjects.Allowed,ideas]
    split <;> simp
  add := SecondOrderTests.evidence.add
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

theorem atWorld (x : Nat) (large : 2 ≤ x) (v : Bool) :
    clock.present x v v ↔ frame.holds v x := SecondOrderTests.atWorld x large v

def d : Trials observer Nat where
  date _ := true
  actual _ _ _ := Or.inr rfl
  fidelity _ _ _ := Or.inr rfl
  event _ := event

theorem hit : d.event 0 4 3 := ⟨rfl,rfl⟩

theorem reg : d.Registered account 4 where
  laws _ := registered
  felt := ⟨0,3,hit,p12 observer ground registered 4 rfl 3 hit⟩
  vary no := (no rfl).elim

def outside (x : Nat) := x = 3 ∨ x = 5

theorem post : Postulate account ideas 4 outside := by
  rintro _ rfl
  refine ⟨3,5,by decide,⟨Or.inl rfl,rfl,fun s => (by have := only s; omega)⟩,
    ⟨Or.inr rfl,rfl,fun s => (by have := only s; omega)⟩,
    ⟨by decide,Or.inr ⟨Or.inr (Or.inl rfl),rfl⟩⟩,⟨by decide,Or.inl rfl⟩⟩

def base (_ : Bool) := ()

theorem loss : Interrupt account 4 outside base (d.date 0) :=
  ⟨false,rfl,fun _ _ _ _ active => (Bool.false_ne_true active).elim⟩

def access : Access d account 4 base 0 where
  signal w z := w = true ∧ z = 3
  physical := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inputs 3,rfl,⟨by decide,Or.inl rfl⟩,fun _ _ => rfl⟩
  joint := by
    rintro _ ⟨_,rfl⟩
    exact ⟨2,hit,by decide,inputs 3,rfl,⟨by decide,Or.inl rfl⟩,
      ⟨by decide,Or.inr ⟨Or.inl rfl,rfl⟩⟩,fun _ _ => rfl⟩
  localView _ _ same := ((same 3).mp ⟨rfl,rfl⟩).1.symm

/-- The only entry displayed in the active world is the idea of
the registered affection. -/
def display : Display observer where
  write v y := v = true ∧ y = ideas.idea 3
  read := by
    intro s t eq
    have same : (s = true ∧ (12 : Nat) = 12) = (t = true ∧ (12 : Nat) = 12) :=
      congrFun eq 12
    change s = t
    simpa using same

/-- All the participants in the exercised rule, not just the
distinguished body, contribute their ideas. -/
theorem follows (req : Nat → Prop) (law : account.rule 3 req) :
    ReflectiveOrder.FollowsRule account ideas 3 req := by
  change req = inputs 3 at law
  subst req
  refine ⟨inputs 12,rfl,?_⟩
  intro x need
  have two : x = 4 ∨ x = 2 := by
    change 3 ≠ 0 ∧ (x = 4 ∨ ((3 = 3 ∨ 3 = 4 ∨ 3 = 12) ∧ 3 = x+1)) at need
    omega
  rcases two with rfl|rfl
  · exact ⟨by decide,Or.inl rfl⟩
  · exact ⟨by decide,Or.inr ⟨Or.inr (Or.inr rfl),rfl⟩⟩

theorem bodyPair :
    First observer.toActivity 15 ∧
    (∀ u, Actual order u 15 ∧ Actual order u 48) ∧
    Paired dates explanation 0 true true 4 := by
  obtain ⟨_,first,g,rooted,_,_,_,all,pair⟩ := byTwoChoices observer ground products evidence order
    (fun _ _ _ => trivial) calendar dates explanation passage mental
    (III.EndeavourTests.back.onTargets _) id (atWorld 4 (by decide))
    (fun v _ => closed.choose _ _ _ _) live
  have zero := only rooted.1.1.1
  subst g
  exact ⟨first,all,pair⟩

theorem eventPair : Paired dates explanation 0 true true 3 := by
  obtain ⟨g,rooted,pair⟩ := paired (p := products) ground calendar dates explanation passage
    (fun z gap _ _ => mental z gap) (closed.choose true false true false)
    (III.EndeavourTests.back.onTargets _) live (Tests.finiteAbove (x := 3) (by decide)).1
    (by change ¬ (3 ≤ 1 ∨ false = true); decide) (Or.inr rfl)
  have zero := only rooted.1.1.1
  subst g
  exact pair

theorem reflected : (d.during 0).sees 12 ∧ aware display true 39 :=
  byFormation d display ground products evidence reg hit eventPair id
    (atWorld 12 (by decide)) (atWorld 39 (by decide)) (fun req law _ _ => follows req law)

/-- The same observer has knowledge through the reflected affection
and lacks that knowledge given only the unaided report. -/
theorem connected :
    Paired dates explanation 0 true true 4 ∧
    expression ideas 48 = expression ideas 15 ∧
    (d.during 0).sees 12 ∧ aware display true 39 ∧
    ¬ knowsSelf ideas 4 base true ∧ knowsSelf ideas 4 (display.atLevel 1) true ∧
    witness d display 4 0 := by
  have bodyTimes : Aligned ideas clock id 4 :=
    ⟨atWorld 4 (by decide),atWorld 15 (by decide),atWorld 48 (by decide)⟩
  have eventTimes (z) (occurs : d.event 0 4 z) : Aligned ideas clock id z := by
    have eq : z = 3 := occurs.2
    subst z
    exact ⟨atWorld 3 (by decide),atWorld 12 (by decide),atWorld 39 (by decide)⟩
  have necessary (z) (occurs : d.event 0 4 z) (req) (law : account.rule z req) : req 4 := by
    have eq : z = 3 := occurs.2
    subst z
    change req = inputs 3 at law
    subst req
    exact ⟨by decide,Or.inl rfl⟩
  have tests (z) (occurs : d.event 0 4 z) : links account ideas (d.date 0) 4 z := by
    have eq : z = 3 := occurs.2
    subst z
    exact Or.inr (fun req law _ _ => follows req law)
  obtain ⟨perceived,gap,iff⟩ := fromCalendar d display ground products evidence reg
    post base loss access order (fun _ _ _ => trivial) calendar dates explanation passage mental
    id (fun _ _ _ _ => closed.choose _ _ _ _) live live bodyTimes eventTimes (fun _ _ => III.EndeavourTests.back.onTargets _)
    necessary tests
  obtain ⟨_,_,_,_,_,same,_⟩ := p21 observer ground products evidence
  have known := (SelfAccess.transfer ideas 4 _ _ _ (agreements bodyPair.2.2 id
    bodyTimes.base bodyTimes.first bodyTimes.second).1 (display.same 1 (d.date 0))).mpr
      (byEvent d reg rfl hit)
  exact ⟨bodyPair.2.2,same,(perceived 3 hit).1,(perceived 3 hit).2,gap,known,iff.mp known⟩

end Ethica.Proofs.II.ConnectedMindTests
