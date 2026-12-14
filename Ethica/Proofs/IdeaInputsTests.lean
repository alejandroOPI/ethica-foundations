import Ethica.Proofs.IdeaInputs
import Ethica.Proofs.FormalEssencesTests
import Ethica.Proofs.ActingPredecessorTests
import Ethica.Proofs.IdeaRegressTests
import Ethica.Proofs.SourceRolesTests

namespace Ethica.Proofs.II.IdeaInputsTests
open I Acting Determination Cancellation AnswerOrder III.EssentialInputs AnswerOrderTests

inductive Pulse : Nat → Nat → Prop
  | original (x : Nat) : x % 2 = 1 → Pulse (x+2) x
  | reflect {y x : Nat} : Pulse y x → Pulse (idea y) (idea x)

def Waiting (x) := ∃ y, Pulse y x

theorem next {y x} (p : Pulse y x) : Waiting y := by
  induction p with
  | original x odd => exact ⟨_,.original (x+2) (by omega)⟩
  | reflect _ ih =>
    obtain ⟨z,link⟩ := ih
    exact ⟨_,.reflect link⟩

theorem later {y x} (p : Pulse y x) : x < y := by
  induction p with
  | original => omega
  | reflect _ ih => unfold idea; omega

theorem causes {y x} (p : Pulse y x) : frame.cause y x := by
  induction p with
  | original x odd =>
    change cause (x+2) x
    rw [cause]
    split
    · omega
    right
    split
    · omega
    rfl
  | reflect _ ih => exact (copy _ _ (modal _)).mpr ⟨_,rfl,ih⟩

theorem back {y x} (p : Pulse y (idea x)) : ∃ z, y = idea z ∧ Pulse z x := by
  generalize eq : idea x = a at p
  cases p with
  | original n odd => unfold idea at eq; omega
  | @reflect v u e =>
    have same : x = u := by unfold idea at eq; omega
    exact ⟨v,rfl,same.symm ▸ e⟩

theorem waiting (x) : Waiting (idea x) ↔ Waiting x := by
  constructor
  · rintro ⟨y,edge⟩
    obtain ⟨z,_,hit⟩ := back edge
    exact ⟨_,hit⟩
  rintro ⟨y,edge⟩
  exact ⟨_,.reflect edge⟩

theorem zero : ¬ Waiting 0 := by
  rintro ⟨y,p⟩
  have hit : cause y 0 := causes p
  rw [cause] at hit
  have eq : y = 0 := by simpa using hit
  have := later p
  omega

def q : Scope frame Unit where
  present x w _ := Waiting x → w = true
  direct _ _ := False
  via := Pulse

def record : History frame (Bool × Unit) Prop where
  initial := (true,())
  source _ := 0
  divine _ := Witness.divine
  present w x := q.present x w.1 w.2
  acts w x b := q.present x w.1 w.2 ∧ b = True
  event x _ := x
  precedes _ _ _ := False

def rule : Mechanism frame Prop Bool Prop where
  test b _ := b
  enabled _ _ := True
  uses i j := Pulse i.1 j.1 ∧ i.2 = false
  causal _ _ e := causes e.1
  answer _ x k v := k = true ∨ ¬ Waiting x ∨ ∃ y, Pulse y x ∧ v y false True
  localAnswer := by
    intro g x k u v same
    apply propext
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    exact ⟨fun ⟨y,e,hit⟩ => ⟨y,e,(same y false ⟨e,rfl⟩ True).mp hit⟩,
      fun ⟨y,e,hit⟩ => ⟨y,e,(same y false ⟨e,rfl⟩ True).mpr hit⟩⟩

theorem governed : Governed record rule := by
  rintro ⟨w,u⟩ x b
  constructor
  · rintro ⟨here,rfl⟩
    refine ⟨trivial,fun k => propext ⟨fun _ => ?_,fun _ => trivial⟩⟩
    by_cases yes : Waiting x
    · have good := here yes
      obtain ⟨y,e⟩ := yes
      exact .inr (.inr ⟨y,e,True,⟨fun _ => good,rfl⟩,rfl⟩)
    exact .inr (.inl yes)
  rintro ⟨_,fits⟩
  have eq : b = True := (fits true).trans (propext ⟨fun _ => trivial,fun _ => .inl rfl⟩)
  refine ⟨fun yes => ?_,eq⟩
  have hit := (fits false).mp (eq.mpr trivial)
  rcases hit with bad|no|⟨y,e,_,act,_⟩
  · contradiction
  · exact (no yes).elim
  exact act.1 (next e)

theorem revised : SameTests idea rule := by
  intro g r x k v w
  have zeroG := Witness.only r.1.1.1
  subst g
  have eq (t : Table Nat Bool Prop) row :
      rule.answer 0 (idea x) k (setSource 0 row t) = rule.answer 0 x k (pull idea t) := by
    apply propext
    apply or_congr Iff.rfl
    apply or_congr (not_congr (waiting x))
    constructor
    · rintro ⟨y,p,hit⟩
      obtain ⟨z,rfl,edge⟩ := back p
      exact ⟨_,edge,by simpa [setSource,pull,(represents z).1.1] using hit⟩
    rintro ⟨z,e,hit⟩
    exact ⟨_,.reflect e,by simpa [setSource,pull,(represents z).1.1] using hit⟩
  simp only [eq,forall_const]
theorem dates : Dates q record :=
  fun _ _ _ => ⟨fun yes => ⟨_,yes,rfl⟩,fun ⟨_,yes,_⟩ => yes⟩

theorem supplied (v x b) (act : record.acts v x b) : Supplied record rule v x :=
  fun _ y _ e => ⟨_,fun _ => act.1 ⟨y,e.1⟩,rfl⟩

theorem laws : DatedLaws q :=
  ⟨fun _ _ _ _ bad => bad.elim,fun _ _ e _ _ yes _ => yes (next e)⟩

theorem classify : Classified q rule := by
  rintro y x _ ⟨j,k,e⟩
  have lt : x < y := later e.1
  exact .inr ⟨fun s => by have : y = 0 := Witness.only s; omega,e.1⟩

theorem ready (x b) (_act : record.acts (true,()) x b) : Ready record rule (true,()) x := by
  refine ⟨True,fun k => propext ⟨fun _ => ?_,fun _ => trivial⟩⟩
  by_cases hit : Waiting x
  · obtain ⟨y,e⟩ := hit
    exact .inr (.inr ⟨y,e,(Nat.ne_of_gt (later e)),True,⟨fun _ => rfl,rfl⟩,rfl⟩)
  exact .inr (.inl hit)

def calendar : Dating ideas q where
  dated z := q.present (ideas.object z)
  sound _ _ _ := id
  complete x w u := by rw [ideas.faithful];exact id
  realized x _ w u := by rw [ideas.faithful]; change (Waiting (idea x) → _) ↔ _; rw [waiting];rfl

theorem exercise : IdeaInputs.Exercise q record rule true () :=
  ⟨governed,supplied,dates,laws,classify,ready⟩

theorem gap : Apart q 1 :=
  ⟨false,(),fun no => Bool.false_ne_true (no ⟨3,.original 1 rfl⟩),
    fun g sub => by rw [Witness.only sub]; exact fun bad => (zero bad).elim⟩

theorem mentalEx (x) (_ : ModeWithGap q x) (_ : q.present x true ()) :
    system.express (ideas.idea x) ideas.thought := .inr (ideas.thinking x)

theorem pairs : ∃ g, Root frame g ∧ ∀ n : Nat,
    ActualIdea ideas q calendar g true () (4*n+4) ∧
    SourceRoles.Alone book concepts (4*n+4) ideas.thought ∧
    Link q (2*(n+1)+1) (2*n+1) ∧ Link q (4*(n+1)+4) (4*n+4) ∧
    ∃ j k z z', IdeaInputs.paired ideas rule (2*(n+1)+1,j) (2*n+1,k) ∧
      From record rule book.makes (true,()) g (2*(n+1)+1) j z ∧
      From record rule book.makes (true,()) g (4*(n+1)+4) j z' := by
  obtain ⟨g,rt,_,s,start,_,_,each⟩ := II.p9 ground book concepts access.presentations
    access.inherits FormalEssenceTests.need FormalEssenceTests.consistent
    (ProductiveNames.separates growth) mentalEx exercise
    (IdeaInputs.fromTests (i := ideas) revised) calendar gap (fun _ => rfl)
  have eq (n) : s n = 2*n+1 := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have step : Pulse (s (n+1)) (s n) := (each n).2.2.1.2.2.1
      generalize s (n+1) = y, s n = x at *
      cases step with
      | original => omega
      | reflect => unfold idea at ih; omega
  have mental (n) : ideas.idea (s n) = 4*n+4 := by
    change 2*s n+2 = _
    rw [eq]
    omega
  refine ⟨g,rt,fun n => ?_⟩
  obtain ⟨a,b,c,d,_,_,e⟩ := each n
  simp only [mental] at a b d e
  simp only [eq] at c e
  exact ⟨a,b,c,d,e⟩

/-- The two lists can suffice even when the response tests disagree.
At 4 an additional report of False makes the answer affirmative.
No act in the history ever supplies that report. -/
def altered : Mechanism frame Prop Bool Prop :=
  { rule with
    answer := fun g x k v => rule.answer g x k v ∨ (x = 4 ∧ v 8 false False)
    localAnswer := by
      intro g x k v z same
      apply propext
      refine or_congr (Iff.of_eq (rule.localAnswer g x k v z same)) ?_
      by_cases eq : x = 4
      · subst x
        exact and_congr Iff.rfl (same 8 false ⟨.reflect (.original 1 rfl),rfl⟩ False)
      simp [eq] }

theorem weaker : IdeaInputs.Exercise q record altered true () ∧
    supports altered (IdeaInputs.paired ideas altered) ∧ ¬ IdeaInputs.Reflects ideas altered := by
  have clear (v) : ¬ Readout record altered v 8 false False := by
    rintro ⟨b,⟨_,rfl⟩,bad⟩
    exact bad.mp trivial
  have fit : Governed record altered := by
    intro v x b
    rw [governed]
    unfold Fits
    apply and_congr Iff.rfl
    apply forall_congr'
    intro k
    have eq : altered.answer (record.source v) x k (Readout record altered v) =
        rule.answer (record.source v) x k (Readout record rule v) :=
      propext ⟨fun hit => hit.resolve_right (fun extra => clear v extra.2),Or.inl⟩
    rw [eq]
    rfl
  have available (x b) (act : record.acts (true,()) x b) :
      Ready record altered (true,()) x := by
    obtain ⟨a,ok⟩ := ready x b act
    refine ⟨a,fun k => propext ⟨fun yes => .inl ((ok k).mp yes),fun yes => (ok k).mpr ?_⟩⟩
    exact yes.resolve_right (fun extra => clear _ extra.2.2)
  refine ⟨⟨fit,supplied,dates,laws,classify,available⟩,IdeaInputs.overlapIff.mpr
    ⟨_,declared altered,fun _ _ _ _ used => ⟨.reflect used.1,used.2⟩⟩,?_⟩
  intro test
  obtain ⟨g,r⟩ := I.root ground
  have eg : g = 0 := Witness.only r.1.1.1
  subst g
  let v : Table Nat Bool Prop := fun y _ _ => y = 3
  let z : Table Nat Bool Prop := fun y _ d => y = 3 ∧ d = False
  have diff : altered.answer 0 1 false v ≠ altered.answer 0 1 false z := by
    intro eq
    have hit := eq.mp (.inl (.inr (.inr ⟨3,.original 1 rfl,rfl⟩)))
    rcases hit with (bad|no|⟨_,_,_,bad⟩)|bad
    · contradiction
    · exact no ⟨3,.original 1 rfl⟩
    · exact bad.mp trivial
    · exact (by decide : (1 : Nat) ≠ 4) bad.1
  obtain ⟨row,ne⟩ := test 0 r 1 false v z diff
  apply ne
  apply propext
  constructor
  · exact fun _ => .inr ⟨rfl,by simp [setSource,push,ideas,object,idea,z]⟩
  · exact fun _ => .inr ⟨rfl,by simp [setSource,push,ideas,object,idea,v]⟩

end Ethica.Proofs.II.IdeaInputsTests

namespace Ethica.Proofs.II.DisjointInputs
open I Acting Determination ActingTests FormationTests ProductiveNames III.EssentialInputs

/-- Reuse the actual I.28 record in the production used for II.6.
Spacing the ideas by six leaves every image outside the range of
possible immediate causes of another image. -/
def scope : Scope frame Bool :=
  ⟨(dates false).present,(dates false).direct,(dates false).via⟩

def events : History frame (Bool × Bool) Prop where
  initial := (true,true)
  source _ := 0
  divine _ := Witness.divine
  present := (history false).present
  acts := (history false).acts
  event := (history false).event
  precedes := (history false).precedes

def inputs : Mechanism frame Prop Bool Prop where
  test := rule.test
  enabled := rule.enabled
  uses := rule.uses
  causal := rule.causal
  answer := rule.answer
  localAnswer := rule.localAnswer

def far : Ideas frame :=
  ⟨0,1,by decide,RegressTests.spaced.idea,RegressTests.spaced.object,
    RegressTests.spaced.faithful,V.channel,RegressTests.spaced.thinking⟩

theorem exercise : IdeaInputs.Exercise scope events inputs true true :=
  ⟨law false,supplied false,aligned false,⟨fun _ _ _ _ bad => bad.elim,transmission.transmits⟩,
    classified false,ready false⟩

def calendar : Dating far scope where
  dated z := scope.present (far.object z)
  sound _ _ _ := id
  complete x w u := by rw [far.faithful]; exact id
  realized x finite w u := by
    have large : ¬ x ≤ 1 := fun low => finite.2 fun _ _ => .inl low
    rw [far.faithful]
    change (6*x+6 ≤ 1 ∨ _ ∨ _) ↔ _
    simp [scope,dates,large]

theorem away : Apart scope 2 :=
  ⟨false,false,by simp [scope,dates],fun g sub => .inl (by rw [Witness.only sub]; decide)⟩

theorem failure :
    IdeaInputs.Exercise scope events inputs true true ∧
    Nonempty (ExplanationBy concepts) ∧
    (∀ x, SourceRoles.Alone book concepts (far.idea x) far.thought) ∧
    Apart scope 2 ∧ scope.present 2 true true ∧
    (∀ x, ¬ frame.cause (far.idea x) (far.idea 2)) ∧
    ¬ supports inputs (IdeaInputs.paired far inputs) ∧
    ¬ IdeaInputs.Reflects far inputs := by
  obtain ⟨_,_,some,each⟩ := II.p6 ground system book concepts access.presentations
    access.inherits SourceRolesTests.contrast SourceRolesTests.copies (separates growth)
  have here : scope.present 2 true true := .inr (.inl rfl)
  have no : ¬ supports inputs (IdeaInputs.paired far inputs) := by
    intro ok
    obtain ⟨_,_,s,_,_,chain⟩ := IdeaInputs.lift ground book exercise ok calendar away here
    exact RegressTests.noEdge (s 1) (s 0) (chain 0).2.2.2.2.2.1.2.2.2
  refine ⟨exercise,some,fun x => ?_,away,here,fun x => RegressTests.noEdge x 2,
    no,fun yes => no (IdeaInputs.overlap yes)⟩
  have mode : ¬ Substance frame (far.idea x) := by
    intro sub
    have eq : 6*x+6 = 0 := Witness.only sub
    omega
  exact (each _ _ mode (.inr (far.thinking x))).2.2.2

end Ethica.Proofs.II.DisjointInputs
