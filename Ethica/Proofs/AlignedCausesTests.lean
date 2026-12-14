import Ethica.Proofs.AlignedCauses
import Ethica.Proofs.IdeaInputsTests
import Ethica.Proofs.SecondOrderTests

namespace Ethica.Proofs.II.AlignmentTests
open I EssenceProduction ProductiveNames Determination Acting AnswerOrder
open AnswerOrderTests (cause rootEdge idea object represents)
open PartII
open IdeaInputsTests (Pulse Waiting)

/-- Use the causal graph and exercise history of II.9. Interpret
presence throughout the frame by that history. Restrict what can
depend on body 3 or its event 1 so the observer has access to
these objects without seeing every mode. -/
def frame : Frame Nat Nat Bool := { Witness.frame with
  cause := cause
  holds w x := Waiting x → w = true
  needs := fun x y => y = 0 ∨ (x ≠ 0 ∧ (y = 1 ∨ y = 3 → x = 1)) }

theorem sub : Substance frame 0 :=
  ⟨.inl rfl,fun _ h => h.resolve_right (fun ne => ne.1 rfl)⟩

theorem only {x} (s : Substance frame x) : x = 0 :=
  (s.2 0 (.inl rfl)).symm

/-- The sufficient rules for bodily perception consult exactly
the contributors to the responses used in II.9. -/
def account : CausalAccount frame where
  rule x req := req = fun y => Pulse y x
  exerts w y x := w = true ∧ Pulse y x
  produces := by rintro _ _ rfl _ hit; exact IdeaInputsTests.causes hit
  external := by rintro _ _ rfl _ hit; exact Nat.ne_of_gt (IdeaInputsTests.later hit)
  present _ _ _ yes _ := yes.1
  covers _ _ here := ⟨_,rfl,fun y hit => ⟨here ⟨y,hit⟩,hit⟩⟩
  sufficient := by
    rintro x _ rfl w acts ⟨y,hit⟩
    exact (acts y hit).1

theorem ground : Ground frame where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact .inl (eq.symm ▸ sub)
    exact .inr ⟨0,sub,eq,.inr rfl,.inl rfl⟩
  cognition := by
    intro y x e
    have base := AnswerOrderTests.ground.cognition y x e
    rcases base with zero | pos
    · exact .inl zero
    refine .inr ⟨pos,fun small => ?_⟩
    change cause y x at e
    rw [cause] at e
    simp only [dite_eq_right pos,AnswerOrderTests.mental] at e
    split at e <;> omega
  existing := ⟨true,1,fun _ => rfl,fun _ _ _ => rfl⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by intro x y sx sy _; rw [only sx,only sy]; exact fun _ => Iff.rfl
  fixed := by intro x y sx sy _; rw [only sx,only sy]; exact fun _ => Iff.rfl
  abundant := ⟨id,fun _ _ same => same⟩
  joint := fun _ _ => ⟨0,sub,.inl rfl,.inl rfl⟩
  endowed := fun _ s => ⟨0,.inl (only s)⟩

theorem divine : Divine frame 0 := by
  obtain ⟨g,r⟩ := I.root ground
  exact only r.1.1.1 ▸ r.1.1

def channel (x : Nat) := if x % 2 = 0 then 0 else max 1 (x/2)
def system : Production frame where
  express x a := x = 0 ∨ channel x = a
  articulate _ _ _ _ := ⟨_,.inr rfl⟩
  efficacy _ _ _ s _ _ := by rw [only s]; exact rootEdge _

def rules : Rules Nat Nat := fun a x req => channel x = a ∧ req = (· = 0)

theorem direct (x : Nat) : Generated system rules x (channel x) := by
  by_cases eq : x = 0
  · subst x
    exact .source sub (.inl rfl)
  refine .apply (fun s => eq (only s)) (req := (· = 0)) ⟨rfl,rfl⟩ ?_
  rintro _ rfl
  exact .source sub (.inl rfl)

def book : Account system (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes y x := y = 0 ∨ x ≠ 0
  transfer y x _ edge := AnswerOrderTests.ground.cognition y x edge
  compose y z x left right := by
    rcases right with rfl|ne
    · exact .inl (left.resolve_right (fun no => no rfl))
    exact .inr ne
  rules := rules
  actual := by
    refine ⟨fun _ _ _ => Iff.rfl,?_⟩
    intro x mode a
    constructor
    · intro hit
      have eq : channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ sub))
      subst a
      refine ⟨_,⟨rfl,rfl⟩,?_⟩
      rintro _ rfl
      exact .inl rfl
    rintro ⟨_,⟨label,_⟩,_⟩
    exact .inr label
  productive := by
    rintro _ x _ mode ⟨_,rfl⟩ _
    exact ⟨0,rfl,.inl rfl⟩
  coverage := (EssenceProduction.coverageIff ground).mpr fun x => ⟨_,direct x⟩

def concepts : Concepts frame system.express Nat where
  name a := a
  conceive a u := u (.inl a)
  form x u := u (.inl (channel x))

theorem access : Passage concepts := by
  apply formerPassage
  · intro x a mode hit u yes
    have eq : channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ sub))
    subst a
    exact yes
  · exact fun _ _ _ _ _ => rfl
  exact fun _ _ h => h

theorem growth : FiniteGrowth (Generated system rules) := by
  apply growthOfDistinctive
  intro a
  obtain ⟨x,pos,eq⟩ : ∃ x : Nat, x ≠ 0 ∧ channel x = a := by
    cases a with
    | zero => exact ⟨2,by decide,rfl⟩
    | succ a => exact ⟨2*a+3,by omega,by unfold channel; split <;> omega⟩
  refine ⟨x,eq ▸ direct x,fun b hit => ?_⟩
  have yes : channel x = b := (contained book.actual hit).resolve_left pos
  exact eq.symm.trans yes

def ideas : Ideas frame :=
  ⟨0,1,by decide,idea,object,fun x => (represents x).2,channel,
    fun x => by unfold channel idea; split <;> omega⟩

def scope : Scope frame Unit :=
  ⟨IdeaInputsTests.q.present,IdeaInputsTests.q.direct,IdeaInputsTests.q.via⟩
def events : History frame (Bool × Unit) Prop where
  initial := (true,())
  source _ := 0
  divine _ := divine
  present := IdeaInputsTests.record.present
  acts := IdeaInputsTests.record.acts
  event := IdeaInputsTests.record.event
  precedes := IdeaInputsTests.record.precedes

def inputs : Mechanism frame Prop Bool Prop where
  test := IdeaInputsTests.rule.test
  enabled := IdeaInputsTests.rule.enabled
  uses := IdeaInputsTests.rule.uses
  causal := IdeaInputsTests.rule.causal
  answer := IdeaInputsTests.rule.answer
  localAnswer := IdeaInputsTests.rule.localAnswer

theorem exercise : IdeaInputs.Exercise scope events inputs true () :=
  ⟨IdeaInputsTests.governed,IdeaInputsTests.supplied,IdeaInputsTests.dates,
    ⟨fun _ _ _ _ bad => bad.elim,IdeaInputsTests.laws.transmits⟩,
    by
      rintro y x _ ⟨j,k,e⟩
      have lt : x < y := IdeaInputsTests.later e.1
      exact .inr ⟨fun s => by have : y = 0 := only s; omega,e.1⟩,
    IdeaInputsTests.ready⟩

def calendar : Dating ideas scope :=
  ⟨IdeaInputsTests.calendar.dated,IdeaInputsTests.calendar.sound,
    IdeaInputsTests.calendar.complete,fun x _ w u => by
      change (IdeaInputsTests.Waiting (idea x) → w = true) ↔ _
      rw [IdeaInputsTests.waiting]
      change _ ↔ (IdeaInputsTests.Waiting (object (idea x)) → w = true)
      rw [(represents x).2]⟩

theorem law : SameTests ideas.idea inputs := by
  intro g r
  obtain ⟨a,root⟩ := I.root AnswerOrderTests.ground
  rw [only r.1.1.1]
  have z : a = 0 := Witness.only root.1.1.1
  subst a
  exact IdeaInputsTests.revised 0 root

def observer : Observer ideas Bool where
  act y := y = ideas.idea 3
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := true
  actual _ _ := fun _ => rfl
  fidelity _ _ := fun _ => rfl
  subject := 3
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨false,fun h => Bool.false_ne_true (h ⟨5,.original 3 rfl⟩)⟩
  object := (· = 3)
  includes := rfl
  view _ w := w

def event (x y : Nat) := x = 3 ∧ y = 1

theorem registered : Registration observer account event where
  dated := by
    rintro _ _ _ ⟨_,rfl⟩ w
    change (Waiting 4 → w = true) ↔ (Waiting 1 → w = true)
    exact imp_congr (IdeaInputsTests.waiting 1) Iff.rfl
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨_,rfl,.original 1 rfl,fun _ hit => ⟨rfl,hit⟩⟩
  stable _ _ _ _ _ act _ same := ⟨Eq.symm same,act.2⟩

def probe : Probe Nat Unit := fun u e _ => u 3 ∧ e = 1

def evidence : BodyEvidence observer system account 3 Unit where
  event := event
  domain := (· = 3)
  q := probe
  reg := registered
  locality := by
    intro u v e agree k
    by_cases eq : e = 1
    · subst e
      exact and_congr (agree 3 (by change cause 3 1; rw [cause]; simp)) Iff.rfl
    · simp [probe,eq]
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 3 ↔ v 3 := by simpa [probe] using same 1 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨3,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨3,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := by
    rintro x e eq ⟨k,diff⟩
    have one : e = 1 := by
      apply Classical.byContradiction
      intro no
      exact diff (by simp [probe,no])
    exact ⟨⟨eq,one⟩,fun s => (by have := only s; omega)⟩
  extended := rfl
  felt := ⟨1,⟨rfl,rfl⟩,p12 observer ground registered 3 rfl 1 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    rintro e _ ⟨⟨x,eq,_,_,path⟩,_⟩
    have small (a b) (chain : Path (IdeaOrder frame ideas) a b)
        (start : ideas.object a = 1 ∨ ideas.object a = 3) : ideas.object b = 1 := by
      induction chain with
      | edge h => exact (h.resolve_left (by omega)).2 start
      | step h _ rest => exact rest (.inl ((h.resolve_left (by omega)).2 start))
    have first : x = 3 := eq
    have hit := small _ _ path (.inr (by rw [ideas.faithful]; exact first))
    rw [ideas.faithful,ideas.faithful] at hit
    subst e
    exact .inl rfl
  add := by
    intro u e k
    constructor
    · exact fun hit => ⟨3,hit.1,rfl,hit.2⟩
    · rintro ⟨_,yes,rfl,eq⟩
      exact ⟨yes,eq⟩
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

/-- The same assignment fixes every mode's attribute, occurrences
and consultations in the two readings. -/
theorem agreement (x) :
    system.express x (ideas.aspect x) ∧
    (∀ v, scope.present x v () ↔ frame.holds v x) ∧
    (∀ req, account.rule x req → ∀ y k, req y ↔ inputs.uses (y,false) (x,k)) := by
  refine ⟨.inr rfl,fun _ => Iff.rfl,?_⟩
  rintro _ rfl y k
  exact ⟨fun hit => ⟨hit,rfl⟩,And.left⟩

theorem integrated :
    First observer.toActivity 8 ∧
    inputs.uses (3,false) (1,false) ∧
    (∀ v, (∃ b, events.acts (v,()) 8 b) ↔ v = true) ∧
    (∀ v, (∃ b, events.acts (v,()) 18 b) ↔ v = true) ∧
    ∃ e : ExplanationBy concepts, ∃ s : Nat → Nat,
      SecondOrder.Chain calendar e 0 true () 8 s ∧
      SecondOrder.Chain calendar e 0 true () 18 (idea ∘ s) ∧
      ∀ n, s n < s (n+1) ∧ idea (s n) < idea (s (n+1)) := by
  have sub (v g) (substance : Substance frame g) : scope.present g v () := by
    rw [only substance]
    exact fun bad => (IdeaInputsTests.zero bad).elim
  have need : SourceRoles.NeedsSome concepts :=
    fun x _ => ⟨.inl (channel x),fun _ used => used⟩
  have agree (c) : Coherent concepts rules c := by
    intro a b ha hb
    have eq : a = b := ha.trans hb.symm
    subst b
    exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩
  obtain ⟨_,first,g,r,_,_,_,times,e,s,left,right,_,_⟩ :=
    II.p20 observer ground book evidence concepts access.presentations
      access.inherits need agree (separates growth)
      (fun _ => ()) (agreement 3).2.1 sub (fun x _ _ => by
        rw [← ideas.thinking x]; exact (agreement _).1)
      exercise (IdeaInputs.fromTests (i := ideas) law) calendar
  have eq : g = 0 := only r.1.1.1
  subst g
  have clock (v) : scope.present 3 v () ↔ v = true :=
    ⟨fun h => h ⟨5,.original 3 rfl⟩,fun yes _ => yes⟩
  exact ⟨first,⟨.original 1 rfl,rfl⟩,fun v => (times v ()).1.trans (clock v),
    fun v => (times v ()).2.trans (clock v),e,s,left,right,fun n => ⟨IdeaInputsTests.later (left.2 n).2.2.1,
    IdeaInputsTests.later (right.2 n).2.2.1⟩⟩

end Ethica.Proofs.II.AlignmentTests

namespace Ethica.Proofs.II.SecondOrderTests
open I I.Witness
open Tests (mentalScope)

/-- Neither a new history nor different answers can repair this
clock while preserving its dates, causes and interpretation of ideas.
The first cause of 15 would force a missing immediate edge. -/
theorem obstruction {Act K D : Type} (t : History frame (Bool × Bool) Act)
    (m : Mechanism frame Act K D) (ex : IdeaInputs.Exercise mentalScope t m true true) :
    ¬ IdeaInputs.Reflects ideas m := by
  intro test
  have gap : Apart mentalScope 15 :=
    ⟨false,false,fun h => h.elim (by decide) Bool.false_ne_true,
      fun g sub => .inl (by rw [only sub]; decide)⟩
  obtain ⟨_,_,s,start,_,each⟩ :=
    IdeaInputs.lift ground PositiveDeterminationTests.account ex (IdeaInputs.overlap test)
      dates gap (.inr rfl)
  obtain ⟨_,_,link,_,_,next,_⟩ := each 0
  rw [start] at link next
  have first : s 1 = 18 := link.2.2.1.2
  have edge := next.2.2.2
  rw [show s (0+1) = 18 from first] at edge
  exact (by simp [frame] : ¬ frame.cause 57 48) edge

end Ethica.Proofs.II.SecondOrderTests
