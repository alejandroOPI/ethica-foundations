import Ethica.PartI.Substance

namespace Ethica.PartI

namespace Reality

def Enriches {Feature : Type} (less more : Feature → Prop) : Prop :=
  (∀ feature, less feature → more feature) ∧ ∃ feature, more feature ∧ ¬ less feature

theorem e1p9_finite {Feature : Type} (less more : Feature → Prop)
    (attributes : List Feature) (covers : ∀ feature, feature ∈ attributes)
    [DecidablePred less] [DecidablePred more] (richer : Enriches less more) :
    (attributes.filter less).length < (attributes.filter more).length := by
  have monotone (items : List Feature) :
      (items.filter less).length ≤ (items.filter more).length := by
    induction items with
    | nil => exact Nat.le_refl 0
    | cons head tail ih =>
      by_cases member : less head
      · simpa [List.filter, member, richer.1 head member] using ih
      · by_cases additional : more head
        · simpa [List.filter, member, additional] using Nat.le_succ_of_le ih
        · simpa [List.filter, member, additional] using ih
  obtain ⟨extra, added, missing⟩ := richer.2
  have present := covers extra
  clear covers
  induction attributes with
  | nil => cases present
  | cons head tail ih =>
    rcases List.mem_cons.mp present with equal | later
    · subst head
      simpa [List.filter, added, missing] using Nat.lt_succ_of_le (monotone tail)
    · have strict := ih later
      by_cases member : less head
      · simpa [List.filter, member, richer.1 head member] using strict
      · by_cases additional : more head
        · simpa [List.filter, member, additional] using Nat.lt_succ_of_lt strict
        · simpa [List.filter, member, additional] using strict

theorem infinite_example :
    Enriches (fun number : Nat => 0 < number) (fun _ => True) ∧
    (∀ first second : Nat, first.succ = second.succ → first = second) ∧
    (∀ number : Nat, 0 < number ↔ ∃ source : Nat, source.succ = number) := by
  refine ⟨⟨fun _ _ => trivial, 0, trivial, Nat.lt_irrefl 0⟩, fun _ _ => Nat.succ.inj, ?_⟩
  intro number
  cases number with
  | zero => simp
  | succ prior => exact ⟨fun _ => ⟨prior, rfl⟩, fun _ => Nat.succ_pos _⟩

end Reality

open Ethica.Pars1 EthicaWorld
variable {Thing : Type} [EthicaWorld Thing]

theorem e1p10 (inherits : ∀ subject feature : Thing, intellectPerceivesAsEssence subject feature →
    perSeConceived subject → perSeConceived feature)
    {subject feature : Thing} (belongs : Attribute feature subject) : perSeConceived feature :=
  inherits subject feature belongs.2 belongs.1.2

def NecessaryGod (Thing : Type) [EthicaWorld Thing] : Prop :=
  ∃ god : Thing, IsGod god ∧ natureRequiresExistence god

theorem e1p11 (candidate : ∃ god : Thing, IsGod god)
    (essential : E1P7 Thing) (agreement : ∀ subject : Thing, ClausesAgree subject) :
    NecessaryGod Thing := by
  obtain ⟨god, divine⟩ := candidate
  exact ⟨god, divine, (agreement god).mp (essential god divine.1)⟩

def DivisionDilemma (divides : Thing → Prop) : Prop :=
  ∀ whole, Substance whole → divides whole →
    (∃ part, part ≠ whole ∧ sameNature part whole) ∨ ¬ natureRequiresExistence whole

theorem e1p12 (divides : Thing → Prop) (dilemma : DivisionDilemma divides)
    (identity : AttributeIdentity Thing) {whole : Thing} (substance : Substance whole)
    (necessary : natureRequiresExistence whole) : ¬ divides whole := by
  intro division
  rcases dilemma whole substance division with ⟨part, proper, same⟩ | canCease
  · exact proper (identity part whole same)
  · exact canCease necessary

theorem e1p13 (divides : Thing → Prop) (dilemma : DivisionDilemma divides)
    (identity : AttributeIdentity Thing) (necessary : NecessaryGod Thing) :
    ∃ god, IsGod god ∧ ¬ divides god := by
  obtain ⟨god, divine, required⟩ := necessary
  exact ⟨god, divine, e1p12 divides dilemma identity divine.1 required⟩

def UniversalAttributes (god : Thing) : Prop :=
  ∀ subject feature, Attribute feature subject → Attribute feature god

def SoleSubstance (god : Thing) : Prop :=
  Substance god ∧ ∀ subject, Substance subject → subject = god

theorem e1p14 (identity : AttributeIdentity Thing)
    (endowed : ∀ subject : Thing, Substance subject → ∃ feature, Attribute feature subject)
    (universal : ∀ god : Thing, IsGod god → UniversalAttributes god)
    (necessary : NecessaryGod Thing) : ∃ god : Thing, IsGod god ∧ SoleSubstance god := by
  obtain ⟨god, divine, _⟩ := necessary
  refine ⟨god, divine, divine.1, ?_⟩
  intro subject substance
  obtain ⟨feature, belongs⟩ := endowed subject substance
  exact identity subject god ⟨feature, belongs, universal god divine subject feature belongs⟩

theorem e1p15 (inheres understoodThrough : Thing → Thing → Prop) {god : Thing}
    (sole : SoleSubstance god)
    (grounded : ∀ thing, ∃ base, Substance base ∧ inheres thing base ∧ understoodThrough thing base) :
    ∀ thing, inheres thing god ∧ understoodThrough thing god := by
  intro thing
  obtain ⟨base, substance, inside, conceived⟩ := grounded thing
  rw [sole.2 base substance] at inside conceived
  exact ⟨inside, conceived⟩

namespace Rival

abbrev world (infinite : Bool → Prop) : EthicaWorld Bool where
  inItself := fun _ => True
  perSeConceived := fun _ => True
  involvesExistence := fun _ => True
  natureRequiresExistence := fun _ => True
  inAnother := fun _ => False
  conceivedThroughAnother := fun _ => False
  limitedBy := fun _ _ => False
  intellectPerceivesAsEssence := Eq
  absolutelyInfinite := infinite
  expressesEternalEssence := fun _ => True
  freelyExistent := fun _ => False
  constrained := fun _ => False
  eternal := fun _ => True

theorem no_candidate :
    letI := world (fun _ => False)
    (∃ subject : Bool, Substance subject) ∧ E1P7 Bool ∧
      (∀ subject : Bool, ClausesAgree subject) ∧ ¬ NecessaryGod Bool := by
  refine ⟨⟨false, trivial, trivial⟩, fun _ _ => trivial, fun _ => Iff.rfl, ?_⟩
  rintro ⟨_, divine, _⟩
  exact divine.2.1

local instance : EthicaWorld Bool := world (fun subject => subject = true)

theorem missing_universality :
    NecessaryGod Bool ∧ AttributeIdentity Bool ∧
    (∀ subject : Bool, Substance subject → ∃ feature, Attribute feature subject) ∧
    ¬ (∃ god : Bool, IsGod god ∧ SoleSubstance god) := by
  have substance (subject : Bool) : Substance subject := ⟨trivial, trivial⟩
  have endowed (subject : Bool) : Attribute subject subject := ⟨substance _, rfl⟩
  have divine : IsGod true := ⟨substance _, rfl, ⟨true, endowed true⟩, fun _ _ => trivial⟩
  refine ⟨⟨true, divine, trivial⟩, ?_, fun subject _ => ⟨subject, endowed subject⟩, ?_⟩
  · rintro left right ⟨feature, first, second⟩
    exact Eq.trans first.2 (Eq.symm second.2)
  · rintro ⟨god, _, _, sole⟩
    have impossible := (sole false (substance false)).trans (sole true (substance true)).symm
    cases impossible

end Rival
end Ethica.PartI
