import Ethica.Proofs.SourceRoles
import Ethica.Proofs.EndeavourTests
import Ethica.Proofs.AnswerOrder
import Ethica.Proofs.IdeaFormationTests

namespace Ethica.Proofs.II.AnswerOrderTests
open I EssenceProduction Conception Formation ProductiveNames AnswerOrder PartII

def mental (y : Nat) := y ≠ 0 ∧ y % 2 = 0
def object (y : Nat) := (y-2)/2
def idea (x : Nat) := 2*x+2

theorem represents (x : Nat) : mental (idea x) ∧ object (idea x) = x := by
  unfold mental object idea
  omega

theorem unique {y : Nat} (mem : mental y) : idea (object y) = y := by
  unfold mental at mem
  unfold idea object
  omega

/-- The first chain descends through the odd numbers. At a positive
even target, decode once and repeat. Zero causes everything. -/
def cause (z x : Nat) : Prop :=
  if _h : x = 0 then z = 0 else z = 0 ∨
    if x % 2 = 0 then mental z ∧ cause (object z) (object x) else z = x+2
termination_by x
decreasing_by unfold object; omega

theorem rootEdge (x) : cause 0 x := by
  rw [cause]
  split
  · rfl
  exact .inl rfl

def frame : Frame Nat Nat Bool := { Witness.frame with
  cause := cause
  holds := fun w x => x = 0 ∨ mental x ∨ w = true }

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition := by
    intro y x h
    by_cases eq : x = 0
    · subst x
      change cause y 0 at h
      rw [cause] at h
      exact .inl (by simpa using h)
    exact .inr eq
  existing := ⟨true,1,.inr (.inr rfl),fun _ _ => .inr (.inr rfl)⟩
  reasons := ⟨(sourceAccount frame 0 (fun w x => mental x ∨ w = true)
    (rootEdge) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

theorem copy : ClosedCopy frame idea := by
  intro u x mode
  have pos : u ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  change cause u (idea x) ↔ ∃ z, idea z = u ∧ cause z x
  rw [cause]
  simp only [(represents x).1.1, ↓reduceDIte, pos, false_or, (represents x).1.2,
    ↓reduceIte, (represents x).2]
  refine ⟨fun ⟨mem,edge⟩ => ⟨_,unique mem,edge⟩,?_⟩
  rintro ⟨z,rfl,edge⟩
  exact ⟨(represents z).1,by rw [(represents z).2]; exact edge⟩

def channel (x : Nat) := if x % 2 = 0 then 0 else x/2+1

def system : Production frame where
  express x a := x = 0 ∨ channel x = a
  articulate _ _ _ _ := ⟨_,.inr rfl⟩
  efficacy _ _ _ s _ _ := by rw [Witness.only s]; exact rootEdge _

def rules : Rules Nat Nat := fun a x req => channel x = a ∧ req = (· = 0)

theorem direct (x : Nat) : Generated system rules x (channel x) := by
  by_cases eq : x = 0
  · subst x
    exact .source Witness.sub (.inl rfl)
  refine .apply (fun s => eq (Witness.only s)) (req := (· = 0)) ⟨rfl,rfl⟩ ?_
  rintro _ rfl
  exact .source Witness.sub (.inl rfl)

def book : Account system (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes y x := y = 0 ∨ x ≠ 0
  transfer y x _ edge := ground.cognition _ _ edge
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
      have eq : channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ Witness.sub))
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
    have eq : channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ Witness.sub))
    subst a
    exact yes
  · exact fun _ _ _ _ _ => rfl
  exact fun _ _ h => h

theorem thoughts : Particulars concepts mental 0 := by
  refine ⟨⟨2,⟨by decide,rfl⟩⟩,?_⟩
  intro x member
  unfold mental at member
  have eq : channel x = 0 := by unfold channel; split <;> omega
  refine ⟨fun s => by have := Witness.only s; omega,?_⟩
  intro u h
  change u (.inl (channel x)) at h
  rw [eq] at h
  exact h

theorem growth : FiniteGrowth (Generated system rules) := by
  apply growthOfDistinctive
  intro a
  obtain ⟨x,pos,eq⟩ : ∃ x : Nat, x ≠ 0 ∧ channel x = a := by
    cases a with
    | zero => exact ⟨2,by decide,rfl⟩
    | succ a => exact ⟨2*a+1,by omega,by unfold channel; split <;> omega⟩
  refine ⟨x,eq ▸ direct x,fun b hit => ?_⟩
  have yes : channel x = b := (contained book.actual hit).resolve_left pos
  exact eq.symm.trans yes

def model := anyCause frame mental

def live : History frame Bool Prop where
  initial := true
  source _ := 0
  divine _ := Witness.divine
  present w y := frame.holds w y
  acts w y a := mental y ∧ a = (w = true)
  event y _ := y
  precedes _ _ _ := False

def calendar : Calendar live where
  world := id
  cover x := ⟨x,rfl⟩
  sound _ _ _ yes := .inr (.inl yes.1)
  registered _ _ _ yes := .inr (.inl yes.1)


theorem enacts : Enacts live model := by
  intro w y a on fits
  refine ⟨on,(fits ()).trans (propext ⟨?_,?_⟩)⟩
  · rintro ⟨z,_,b,⟨_,eq⟩,hit⟩
    exact eq.mp ((show b = True from hit).mpr trivial)
  intro yes
  have edge : frame.cause (idea 0) y := by
    rw [← unique on]
    exact (copy _ _ (thoughts.2 _ (represents 0).1).1).mpr ⟨0,rfl,rootEdge _⟩
  exact ⟨_,edge,True,⟨(represents 0).1,propext (iff_true_intro yes).symm⟩,rfl⟩

theorem closed : ClosedAnswers model.test := by
  intro answers fits
  obtain ⟨a,yes⟩ := fits [()]
  exact ⟨a,funext fun k => yes k (by cases k; simp)⟩

theorem simple (x : Nat) :
    Available book.constitution model (book.constitution.essence 0) mental object x := by
  obtain ⟨mem,rep⟩ := represents x
  refine ⟨idea x,mem,rep,.byInputs (fun _ _ => mem)
    (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_⟩
  intro g _ ks offers _
  exact ⟨model.answer g (idea x) () (table model offers),fun k _ => by cases k; rfl⟩

theorem canForm : FormationLaw book model mental object := by
  constructor
  · intro s sub
    rw [Witness.only sub]
    exact ⟨1,simple 1⟩
  · intro s sub
    rw [Witness.only sub]
    rintro a x req mode ⟨_,rfl⟩ _ _
    exact ⟨0,rfl,simple 0⟩
  rintro _ _ a x _ _ ⟨_,rfl⟩ _ _ _
  refine ⟨idea x,(represents x).1,(represents x).2,fun _ _ => (represents x).1,?_⟩
  intro g _ ks offers _
  exact ⟨model.answer g (idea x) () (table model offers),fun k _ => by cases k; rfl⟩

theorem coherent : Coherent concepts rules 0 := by
  intro a b ha hb
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩


def ideas : Ideas frame :=
  ⟨0,1,by decide,idea,object,fun x => (represents x).2,channel,
    fun x => by unfold channel idea; split <;> omega⟩

theorem modal (x : Nat) : ¬ Substance frame (idea x) :=
  (thoughts.2 _ (represents x).1).1

theorem law : SameTests idea model := probe modal mental copy

/-- II.5 selects exactly these ideas. The mechanism is shared, and
the actual answer changes between dates. The chain 5,3,1 has no
shortcut. Its lifted chain is 12,8,4. -/
theorem realized :
    (∀ x, Necessary frame (idea x) ∧ ∀ w, Acting live w (idea x)) ∧
    live.acts false 4 False ∧ ¬ live.acts true 4 False ∧
    Path frame.cause 12 4 ∧ ¬ frame.cause 12 4 := by
  obtain ⟨_,_,i,_,_,_,each⟩ := II.p5 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) object canForm calendar enacts closed
  have same : i = idea := by
    funext x
    exact (unique (each x).1).symm.trans (congrArg idea (each x).2.1)
  subst i
  obtain ⟨edges,paths,_⟩ := II.p7 ground ideas modal model (active ground mental) law
  refine ⟨fun x => ⟨(each x).2.2.1,(each x).2.2.2.1⟩,
    ⟨⟨by decide,rfl⟩,propext (by simp)⟩,fun h => h.2.mpr rfl,
    (paths 5 1).mp (.step (middle := 3) ?_ (.edge ?_)),fun h => ?_⟩
  · change cause 5 3
    rw [cause]; simp
  · change cause 3 1
    rw [cause]; simp
  have no : ¬ cause 5 1 := by rw [cause]; simp
  exact no ((edges 5 1).mpr h)

/-- Every positive target needs 1 but no causal path leaves 1. -/
theorem contentOnly :
    IdeaOrder frame ideas (idea 1) (idea 3) ∧
    ¬ Path frame.cause (idea 1) (idea 3) ∧ ¬ FiniteAnalysis frame (fun _ => True) := by
  have need : IdeaOrder frame ideas (idea 1) (idea 3) := .inr (by decide)
  have dead (x) : ¬ frame.cause 1 x := by
    change ¬ cause 1 x
    rw [cause]
    unfold mental
    split
    · omega
    split <;> omega
  have no : ¬ Path frame.cause (idea 1) (idea 3) := by
    intro p
    cases ((II.p7 ground ideas modal model (active ground mental) law).2.1 1 3).mpr p with
    | edge e => exact dead _ e
    | step e _ => exact dead _ e
  exact ⟨need,no,fun ok => no ((contentCost ground ideas modal model
    (active ground mental) law).mpr ok 1 3 (.edge need))⟩

end Ethica.Proofs.II.AnswerOrderTests

namespace Ethica.Proofs.II.OrderNeighbours
open I AnswerOrder FormationTests ProductiveNames PartII

/-- The II.5 test world has full finite analysis. The idea of 1
causes the idea of 0. A path from 1 to 0 is impossible by I.6. -/
theorem failure :
    (∀ x, mental (idea x) ∧ object (idea x) = x ∧
      Necessary frame (idea x) ∧ ∀ w, Acting live w (idea x)) ∧
    FiniteAnalysis frame (fun _ => True) ∧ frame.cause (idea 1) (idea 0) ∧
    ¬ Path frame.cause 1 0 := by
  obtain ⟨_,_,i,_,_,_,each⟩ := II.p5 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) object canForm calendar enacts closed
  have same : i = idea := by
    funext x
    have mem := (each x).1
    have rep := (each x).2.1
    unfold mental at mem
    unfold object at rep
    unfold idea
    split at rep <;> split <;> omega
  subst i
  exact ⟨fun x => ⟨(each x).1,(each x).2.1,(each x).2.2.1,(each x).2.2.2.1⟩,
    fullAnalysis.mpr III.EndeavourTests.back,.inr ⟨by decide,.inr (.inl rfl)⟩,
    fun p => stays ground.cognition p (fun s => (by decide : 1 ≠ 0) (Witness.only s)) Witness.sub⟩

def silent : Mechanism frame Prop Unit Prop := { anyCause frame mental with
  answer := fun _ _ _ _ => False
  localAnswer := fun _ _ _ _ _ _ => rfl }

theorem independent :
    (Effective (anyCause frame mental) ∧ ¬ SameTests idea (anyCause frame mental)) ∧
    (SameTests idea silent ∧ ¬ Effective silent) := by
  have no {m : Mechanism frame Prop Unit Prop} (eff : Effective m) (test : SameTests idea m) :
      False := by
    have modes (x) := (thoughts.2 _ (represents x).1).1
    have paths := (formal ground (fun x => (represents x).2) modes test eff).2
    exact failure.2.2.2 ((paths 1 0).mpr (.edge failure.2.2.1))
  have yes : SameTests idea silent := fun _ _ _ _ _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩
  exact ⟨⟨active ground mental,no (active ground mental)⟩,yes,fun eff => no eff yes⟩

end Ethica.Proofs.II.OrderNeighbours

namespace Ethica.Proofs.II.OrderOutsider
open I AnswerOrder PartII

def frame : Frame Nat Nat Bool := { Witness.frame with cause := (· ≤ ·) }

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition := by
    intro y x edge
    change y ≤ x at edge
    change y = 0 ∨ x ≠ 0
    omega
  existing := Witness.ground.existing
  reasons := ⟨(sourceAccount frame 0 (fun w _ => w = true)
    Nat.zero_le (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

theorem reach (x y) : Path frame.cause x y ↔ x ≤ y := by
  refine ⟨fun p => ?_,fun e => .edge e⟩
  induction p with
  | edge e => exact e
  | step e _ ih => exact Nat.le_trans e ih

/-- A faithful copy can have an extra input. Here 1 causes the
image of 0 but is outside the image of the shift. -/
theorem stronger :
    (∀ x y, frame.cause x y ↔ frame.cause (x+2) (y+2)) ∧
    (∀ x y, Path frame.cause x y ↔ Path frame.cause (x+2) (y+2)) ∧
    ¬ ∃ m : Mechanism frame Prop Unit Prop, Effective m ∧ SameTests (· + 2) m := by
  have mode (z : Nat) (pos : z ≠ 0) : ¬ Substance frame z := fun s => pos (Witness.only s)
  refine ⟨fun x y => Nat.add_le_add_iff_right.symm,
    fun x y => by rw [reach,reach]; omega,?_⟩
  rw [cost (o := fun x => x-2) ground (fun x => by omega) (fun x => mode _ (by omega))]
  intro copy
  obtain ⟨z,eq,_⟩ := (copy 1 0 (mode 1 (by decide))).mp (show 1 ≤ 2 by decide)
  change z + 2 = 1 at eq
  omega

end Ethica.Proofs.II.OrderOutsider
