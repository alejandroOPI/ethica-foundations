import Ethica.Proofs.Continuity
import Ethica.Proofs.IdentityTests
import Ethica.Proofs.IdeaFormation

namespace Ethica.Proofs.II.FormationTests
open I EssenceProduction Conception Formation ProductiveNames

def mental (y : Nat) := y = 3 ∨ y % 3 = 2
def object (y : Nat) := if y = 3 then 0 else (y+1)/3
def idea (x : Nat) := if x = 0 then 3 else 3*x-1

theorem represents (x : Nat) : mental (idea x) ∧ object (idea x) = x := by
  unfold mental object idea
  split <;> simp <;> first | omega | split <;> omega

def frame : Frame Nat Nat Bool := { Witness.frame with
  holds := fun w x => x = 0 ∨ mental x ∨ w = true }

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨true,1,.inr (.inr rfl),fun _ _ => .inr (.inr rfl)⟩
  reasons := ⟨(sourceAccount frame 0 (fun w x => mental x ∨ w = true)
    (fun _ => .inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def system : Production frame where
  express x a := x = 0 ∨ V.channel x = a
  articulate _ _ _ _ := ⟨_,.inr rfl⟩
  efficacy _ _ _ s _ _ := .inl (Witness.only s)

/-- The seed's production goes through object 2 before reaching the source. -/
def input (x : Nat) := if x = 3 then 2 else 0

def rules : Rules Nat Nat := fun a x req => V.channel x = a ∧ req = (· = input x)

theorem direct (x : Nat) : Generated system rules x (V.channel x) := by
  by_cases eq : x = 0
  · subst x
    exact .source Witness.sub (.inl rfl)
  refine .apply (fun s => eq (Witness.only s)) (req := (· = input x)) ⟨rfl,rfl⟩ ?_
  rintro _ rfl
  by_cases three : x = 3
  · subst x
    refine .apply (fun s => (by decide : (2 : Nat) ≠ 0) (Witness.only s))
      (req := (· = 0)) ⟨rfl,rfl⟩ ?_
    rintro _ rfl
    exact .source Witness.sub (.inl rfl)
  rw [show input x = 0 by simp [input,three]]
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
      have eq : V.channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ Witness.sub))
      subst a
      refine ⟨_,⟨rfl,rfl⟩,?_⟩
      rintro _ rfl
      by_cases three : x = 3
      · subst x
        exact .inr rfl
      exact .inl (by simp [input,three])
    rintro ⟨_,⟨label,_⟩,_⟩
    exact .inr label
  productive := by
    rintro _ x _ mode ⟨_,rfl⟩ _
    exact ⟨input x,rfl,.inr (fun eq => mode (eq.symm ▸ Witness.sub))⟩
  coverage := (coverageIff ground).mpr fun x => ⟨_,direct x⟩

def concepts : Concepts frame system.express Nat where
  name a := a
  conceive a u := u (.inl a)
  form x u := u (.inl (V.channel x))

theorem access : Passage concepts := by
  apply formerPassage
  · intro x a mode hit u yes
    have eq : V.channel x = a := hit.resolve_left (fun eq => mode (eq.symm ▸ Witness.sub))
    subst a
    exact yes
  · exact fun _ _ _ _ _ => rfl
  exact fun _ _ h => h

theorem thoughts : Particulars concepts mental 0 := by
  refine ⟨⟨3,.inl rfl⟩,?_⟩
  intro x member
  unfold mental at member
  have eq : V.channel x = 0 := by unfold V.channel; split <;> omega
  refine ⟨fun s => by have := Witness.only s; omega,?_⟩
  intro u h
  change u (.inl (V.channel x)) at h
  rw [eq] at h
  exact h

theorem growth : FiniteGrowth (Generated system rules) := by
  apply growthOfDistinctive
  intro a
  obtain ⟨x,pos,eq⟩ : ∃ x : Nat, x ≠ 0 ∧ V.channel x = a := by
    cases a with
    | zero => exact ⟨3,by decide,rfl⟩
    | succ a => exact ⟨3*a+1,by omega,by unfold V.channel; split <;> omega⟩
  refine ⟨x,eq ▸ direct x,fun b hit => ?_⟩
  have yes : V.channel x = b := (contained book.actual hit).resolve_left pos
  exact eq.symm.trans yes

def asks (on : Bool) : Mechanism frame Prop Bool Prop where
  test a _ := a
  enabled _ y := mental y ∧ (y = 3 → on = true)
  uses i j := i = (3,false) ∧ j.1 = 2
  causal := by
    rintro _ ⟨x,k⟩ ⟨rfl,eq⟩
    change x = 2 at eq
    subst x
    exact .inr ⟨show (2 : Nat) ≠ 0 by decide,.inl rfl⟩
  answer _ y k u := y = 2 ∧ k = true ∧ ¬ ∃ v, u 3 false v
  localAnswer := by
    intro g y k u v same
    by_cases eq : y = 2
    · simp only [same 3 false ⟨rfl,eq⟩]
    simp [eq]

def live : History frame Bool Prop where
  initial := true
  source _ := 0
  divine _ := Witness.divine
  present w y := frame.holds w y
  acts _ y a := mental y ∧ a = False
  event y _ := y
  precedes _ _ _ := False

def calendar : Calendar live where
  world := id
  cover x := ⟨x,rfl⟩
  sound _ _ _ yes := .inr (.inl yes.1)
  registered _ _ _ yes := .inr (.inl yes.1)

theorem enacts : Enacts live (asks true) := by
  intro w y a on fits
  refine ⟨on.1,?_⟩
  have answer := fits false
  simpa [asks] using answer

theorem closed : ClosedAnswers (asks true).test := by
  intro answers fits
  obtain ⟨a,yes⟩ := fits [false,true]
  exact ⟨a,funext fun k => yes k (by cases k <;> simp)⟩

abbrev Seen (on : Bool) :=
  Available book.constitution (asks on) (book.constitution.essence 0) mental object

theorem simple (on : Bool) {x : Nat} (ne : x ≠ 1) (yes : x = 0 → on = true) :
    Seen on x := by
  have rep := represents x
  have notTwo : idea x ≠ 2 := by unfold idea; split <;> omega
  refine ⟨idea x,rep.1,rep.2,.byInputs (fun _ _ =>
    ⟨rep.1,fun eq => yes (by unfold idea at eq; split at eq <;> omega)⟩)
    (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_⟩
  intro g name ks offers _
  exact ⟨False,fun k _ => by simp [asks,notTwo]⟩

theorem lift (on : Bool) :
    Lift book (asks on) (book.constitution.essence 0) mental object := by
  rintro a x _ mode ⟨_,rfl⟩ _ i represented
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  refine ⟨idea x,(represents x).1,(represents x).2,
    fun _ _ => ⟨(represents x).1,fun h => by unfold idea at h; split at h <;> omega⟩,?_⟩
  intro g name ks offers all
  refine ⟨False,fun k mem => propext ⟨False.elim,?_⟩⟩
  rintro ⟨two,_,none⟩
  have need : 0 = input x := by
    unfold idea at two
    unfold input
    split at two <;> split <;> omega
  obtain ⟨partner,zero⟩ := represented 0 need
  have eq : i 0 = 3 := by
    unfold mental at partner
    unfold object at zero
    split at zero <;> omega
  have ask : Asked (asks on) ks (idea x) (i 0) :=
    ⟨k,mem,false,by rw [eq]; exact ⟨rfl,two⟩⟩
  obtain ⟨a,given⟩ := all 0 need ask
  rw [eq] at given
  exact none ⟨a,a,given,rfl⟩

theorem canForm : FormationLaw book (asks true) mental object := by
  constructor
  · intro s sub
    rw [Witness.only sub]
    exact ⟨3,simple true (by decide) (fun _ => rfl)⟩
  · intro s sub
    rw [Witness.only sub]
    rintro a x req mode ⟨_,rfl⟩ _ _
    exact ⟨input x,rfl,simple true (by unfold input; split <;> decide) (fun _ => rfl)⟩
  intro s sub
  rw [Witness.only sub]
  exact lift true

theorem coherent : Coherent concepts rules 0 := by
  intro a b ha hb
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩

theorem actualGrowth : FiniteGrowth system.express := by
  apply growthOfDistinctive
  intro a
  obtain ⟨x,pos,eq⟩ : ∃ x : Nat, x ≠ 0 ∧ V.channel x = a := by
    cases a with
    | zero => exact ⟨3,by decide,rfl⟩
    | succ a => exact ⟨3*a+1,by omega,by unfold V.channel; split <;> omega⟩
  exact ⟨x,.inr eq,fun _ h => eq.symm.trans (h.resolve_left pos)⟩

theorem realized :
    ¬ frame.holds false 1 ∧
    ∃ i : Nat → Nat, (∀ x, object (i x) = x ∧ Necessary frame (i x) ∧
      ∀ w, Acting live w (i x)) ∧
      ManyWays (Content system mental object (i 0)) (frame.has 0) := by
  obtain ⟨g,a,i,r,_,_,each,many⟩ := II.p3 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) object canForm calendar enacts closed
  rw [Witness.only r.1.1.1] at many
  refine ⟨by simp [frame,mental],i,?_,many actualGrowth⟩
  intro x
  obtain ⟨_,eq,_,_,always,acts,_⟩ := each x
  exact ⟨eq,always,acts⟩

theorem blocked :
    ¬ Available book.constitution (asks false) (book.constitution.essence 0)
      mental object 1 := by
  apply failure.mpr
  refine ⟨fun y => y = 3 ∨ y = 2,?_,?_⟩
  · rintro y (rfl|rfl)
    · exact ⟨0,rfl,.inl (fun h => Bool.false_ne_true (h.2 rfl))⟩
    refine ⟨0,rfl,.inr ⟨[false,true],(fun _ _ => False),?_,?_⟩⟩
    · rintro y ⟨_,_,_,eq,_⟩ out
      exact (out (.inl (congrArg Prod.fst eq))).elim
    rintro ⟨a,h⟩
    have no : a = False := by simpa [asks] using h false (by simp)
    have yes : a = True := by simpa [asks,table] using h true (by simp)
    exact no.mp (yes.mpr trivial)
  intro y member eq
  unfold mental at member
  unfold object at eq
  split at eq <;> omega

theorem withoutAnalysis :
    Seen false 3 ∧ Lift book (asks false) (book.constitution.essence 0) mental object ∧
    ¬ Back system rules (Seen false) ∧ ¬ Seen false 0 := by
  have seed : Seen false 3 := simple false (by decide) (fun h => by contradiction)
  have no : ¬ Seen false 0 := by
    rintro ⟨y,member,zero,can⟩
    have eq : y = 3 := by
      unfold mental at member
      unfold object at zero
      split at zero <;> omega
    subst y
    cases can with
    | byInputs enabled => exact Bool.false_ne_true ((enabled 0 rfl).2 rfl)
  refine ⟨seed,lift false,?_,no⟩
  intro back
  obtain ⟨g,r⟩ := I.root ground
  rw [Witness.only r.1.1.1] at r
  exact no (analyze ground book r ⟨3,seed⟩ back)

/-- The seed can have content even when no idea represents the source.
In that case the product condition can hold vacuously. -/
theorem noSource :
    Available book.constitution (asks true) (book.constitution.essence 0) mental (fun _ => 1) 1 ∧
    Lift book (asks true) (book.constitution.essence 0) mental (fun _ => 1) ∧
    ¬ ∃ y, mental y ∧ (fun _ : Nat => 1) y = (0 : Nat) := by
  obtain ⟨y,mem,_,can⟩ := simple true (x := 3) (by decide) (fun _ => rfl)
  refine ⟨⟨y,mem,rfl,can⟩,?_,by simp⟩
  rintro a x _ _ ⟨_,rfl⟩ _ i represented
  have eq : 1 = input x := (represented (input x) rfl).2
  unfold input at eq
  split at eq <;> omega

theorem noProduct :
    Available book.constitution (asks true) (book.constitution.essence 0) mental (fun _ => 0) 0 ∧
    Back system rules
      (Available book.constitution (asks true) (book.constitution.essence 0) mental (fun _ => 0)) ∧
    ¬ Lift book (asks true) (book.constitution.essence 0) mental (fun _ => 0) ∧
    ¬ ∃ y, mental y ∧ (fun _ : Nat => 0) y = (1 : Nat) := by
  obtain ⟨y,mem,_,can⟩ := simple true (x := 3) (by decide) (fun _ => rfl)
  refine ⟨⟨y,mem,rfl,can⟩,?_,?_,by simp⟩
  · rintro a x req mode _ _ ⟨_,_,rfl,_⟩
    exact (mode Witness.sub).elim
  intro law
  obtain ⟨_,_,eq,_⟩ := law (V.channel 1) 1 (· = 0)
    (fun s => (by decide : (1 : Nat) ≠ 0) (Witness.only s)) ⟨rfl,rfl⟩
    (by rintro _ rfl; exact .inl rfl) (fun _ => 3) (by rintro _ rfl; exact ⟨.inl rfl,rfl⟩)
  contradiction

/-- Exchange the contents of two thoughts. Every object still has a
formable idea, but at object 1 the required answer consults the idea
of 2. The sole input to the production of 1 is the source. -/
def swapped (y : Nat) :=
  if object y = 0 then 2 else if object y = 2 then 0 else object y

theorem wrongInput :
    (∀ x, Available book.constitution (asks true) (book.constitution.essence 0)
      mental swapped x) ∧
    ¬ Lift book (asks true) (book.constitution.essence 0) mental swapped := by
  constructor
  · intro x
    obtain ⟨g,r⟩ := I.root ground
    rw [Witness.only r.1.1.1] at r
    obtain ⟨i,each⟩ := select ground canForm r
    let z := if x = 0 then 2 else if x = 2 then 0 else x
    obtain ⟨member,rep,can,_⟩ := each z
    refine ⟨i z,member,?_,can⟩
    unfold swapped
    rw [rep]
    unfold z
    repeat' split
    all_goals omega
  intro law
  obtain ⟨y,mem,eq,_,fit⟩ := law (V.channel 1) 1 (· = 0)
    (fun s => (by decide : (1 : Nat) ≠ 0) (Witness.only s)) ⟨rfl,rfl⟩
    (by rintro _ rfl; exact .inl rfl) (fun _ => 5) (by rintro _ rfl; exact ⟨.inr rfl,rfl⟩)
  have two : y = 2 := by
    unfold mental at mem
    unfold swapped object at eq
    repeat' split at eq
    all_goals omega
  subst y
  obtain ⟨a,h⟩ := fit 0 rfl [false,true] (fun _ _ => False)
    (by rintro _ _ ⟨_,_,_,impossible,_⟩; cases impossible)
  have no : a = False := by simpa [asks] using h false (by simp)
  have yes : a = True := by simpa [asks,table] using h true (by simp)
  exact no.mp (yes.mpr trivial)

end Ethica.Proofs.II.FormationTests
