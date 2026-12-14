import Ethica.PartI.Nakamura.Definitions

namespace Ethica.PartI

open Ethica.Pars1 EthicaWorld

variable {Thing : Type}
variable (causes : Thing → Thing → Prop) (thing : Thing)

def E1P6Cor : Prop :=
  ∀ source, causes source thing → source = thing

def HasCause : Prop :=
  ∃ source, causes source thing

def SelfCaused : Prop :=
  causes thing thing

theorem cause_iff_self_cause (noOther : E1P6Cor causes thing) :
    HasCause causes thing ↔ SelfCaused causes thing := by
  constructor
  · rintro ⟨source, produces⟩
    have same := noOther source produces
    subst source
    exact produces
  · exact fun self => ⟨thing, self⟩

variable [EthicaWorld Thing]

def ClausesAgree (thing : Thing) : Prop :=
  causaSui thing ↔ natureRequiresExistence thing

def CausalBridge : Prop :=
  SelfCaused causes thing → causaSui thing

def E1P7 (Thing : Type) [EthicaWorld Thing] : Prop :=
  ∀ substance : Thing, Substance substance → causaSui substance

theorem e1p7_of_causes
    (noOther : ∀ substance, Substance substance → E1P6Cor causes substance)
    (coverage : ∀ substance, Substance substance → HasCause causes substance)
    (bridge : ∀ substance, Substance substance → CausalBridge causes substance) :
    E1P7 Thing := by
  intro substance isSubstance
  apply bridge substance isSubstance
  exact (cause_iff_self_cause causes substance (noOther substance isSubstance)).mp
    (coverage substance isSubstance)

namespace Countermodels

inductive Entity where
  | substance

open Entity

local instance : EthicaWorld Entity where
  inItself := fun _ => True
  perSeConceived := fun _ => True
  involvesExistence := fun _ => False
  natureRequiresExistence := fun _ => False
  inAnother := fun _ => False
  conceivedThroughAnother := fun _ => False
  limitedBy := fun _ _ => False
  intellectPerceivesAsEssence := fun _ _ => False
  absolutelyInfinite := fun _ => False
  expressesEternalEssence := fun _ => False
  freelyExistent := fun _ => False
  constrained := fun _ => False
  eternal := fun _ => False

theorem uncaused :
    let causes : Entity → Entity → Prop := fun _ _ => False
    Substance substance ∧ ClausesAgree substance ∧ E1P6Cor causes substance ∧
    CausalBridge causes substance ∧ ¬ HasCause causes substance ∧ ¬ E1P7 Entity := by
  have witness : Substance substance := ⟨trivial, trivial⟩
  exact ⟨witness, Iff.rfl, fun _ impossible => impossible.elim, fun self => self,
    fun ⟨_, impossible⟩ => impossible, fun claim => claim substance witness⟩

theorem self_caused_without_essential_existence :
    let causes : Entity → Entity → Prop := Eq
    Substance substance ∧ ClausesAgree substance ∧ E1P6Cor causes substance ∧
    HasCause causes substance ∧ SelfCaused causes substance ∧
    ¬ CausalBridge causes substance ∧ ¬ E1P7 Entity := by
  have witness : Substance substance := ⟨trivial, trivial⟩
  exact ⟨witness, Iff.rfl, fun _ same => same, ⟨substance, rfl⟩, rfl,
    fun bridge => bridge rfl, fun claim => claim substance witness⟩

end Countermodels
end Ethica.PartI
