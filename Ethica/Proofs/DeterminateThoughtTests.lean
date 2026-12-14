import Ethica.Proofs.DeterminateThought
import Ethica.Proofs.IdentityTests

namespace Ethica.Proofs.I.DeterminateThoughtTests

open Witness DeterminateThought

/-- Give a determinate understanding the whole range of real
objects. A second act involves desire. The unrestricted presentation
of thought allows both operations. -/
def role : Nat ⊕ Nat → Bool → Prop
  | .inl n, k => (n = 1 ↔ k = true)
  | .inr _, _ => True

def objects (c : Nat ⊕ Nat) (y : Nat ⊕ Nat) :=
  role c true ∧ InNature frame restricted y

theorem fullRange :
    (∀ y, objects (restricted.thing 1) y ↔ InNature frame restricted y) ∧
    (∀ n : Nat, objects (restricted.thing 1) (.inr n)) ∧
    ∃ g, Root frame g ∧ identifiesMode frame restricted g role (restricted.thing 1) ∧
      ModeOf frame 1 g ∧ ∀ a, UnderAttribute frame 1 a := by
  have yes : role (restricted.thing 1) true := ⟨fun _ => rfl, fun _ => rfl⟩
  have no : ¬ role (restricted.thing 1) false := fun h => Bool.false_ne_true (h.mp rfl)
  have real : InNature frame restricted (restricted.thing 1) := limitedIntellect.2.2.1 _ rfl
  obtain ⟨g,r,test,_⟩ := locate ground role real yes no
    (by
      intro s hs _
      rw [only hs]
      exact ⟨0,trivial,fun _ => trivial⟩)
    (fun _ _ _ _ _ => trivial)
  have mode := test 1 true (.inr rfl) (fun _ => Iff.rfl)
  exact ⟨fun _ => ⟨And.right,fun h => ⟨yes,h⟩⟩,
    fun n => ⟨yes,0,true,.inl rfl,.inr ⟨sub,n,.inl rfl,rfl⟩⟩,g,r,test,mode,
    fun a => ⟨g,.via mode.2.2.2 (.self _),mode.1,r.1.1.2.1 a⟩⟩

/-- However many objects are examined, a test that records only
the range leaves the presentation of the substance possible. -/
theorem blind :
    (∀ y, objects (restricted.thing 1) y ↔ objects (restricted.thing 0) y) ∧
    ∀ g, Root frame g → ¬ identifiesMode frame restricted g objects (restricted.thing 1) := by
  have same : agreesOn objects (restricted.thing 1) (restricted.thing 0) :=
    fun y => (fullRange.1 y).trans ⟨fun h => ⟨trivial,h⟩,And.right⟩
  refine ⟨same,fun g r test => (criterion ground r objects _).mp test ?_⟩
  rw [only r.1.1.1]
  exact same

/-- Merely differing from another way of thinking leaves open
identity with the substance. Attribute 0 has been given just the
first operation and a different thing just the second. -/
def split : Nat ⊕ Nat → Bool → Prop
  | .inl _, k => k = false
  | .inr _, k => k = true

theorem confused :
    ThroughAttribute frame restricted ∧
    split (restricted.thing 0) true ∧ ¬ split (restricted.thing 0) false ∧
    split (restricted.thing 1) false ∧ ¬ split (restricted.thing 1) true ∧
    Substance frame 0 ∧ ¬ ∃ g, ModeOf frame 0 g :=
  ⟨limitedIntellect.2.1,rfl,Bool.false_ne_true,rfl,Ne.symm Bool.false_ne_true,sub,
    fun ⟨_,m⟩ => m.2.1 (only m.1).symm⟩

/-- Reuse the bare-reference model with disjoint names. The substance
admits both roles, despite not being presented as any single aspect. -/
def operations : Nat ⊕ Nat → Bool → Prop
  | .inl 0, _ => True
  | y, k => role y k

theorem separateNames :
    ¬ ThroughAttribute frame literal ∧ Transfer frame literal operations true false ∧
    ∃ g, Root frame g ∧ identifiesMode frame literal g operations (literal.thing 1) ∧
      ModeOf frame 1 g := by
  have via : Transfer frame literal operations true false := by
    intro s hs _
    rw [only hs]
    exact ⟨0,trivial,fun _ => trivial⟩
  have here : InNature frame literal (literal.thing 1) :=
    ⟨1,true,Or.inr rfl,Or.inl rfl⟩
  have yes : operations (literal.thing 1) true := ⟨fun _ => rfl,fun _ => rfl⟩
  have no : ¬ operations (literal.thing 1) false := fun h => Bool.false_ne_true (h.mp rfl)
  obtain ⟨g,r,test,_⟩ := locate ground operations here yes no via (fun _ _ _ _ _ => trivial)
  refine ⟨?_,via,g,r,test,test 1 true (Or.inr rfl) (fun _ => Iff.rfl)⟩
  intro identical
  obtain ⟨_,_,same⟩ := identical 0 sub
  cases same

/-- Replacing the operations at the bearer alone leaves the attribute
test intact but lets the bearer itself pass for the determinate act. -/
def detached : Nat ⊕ Nat → Bool → Prop
  | .inl _, k => k = true
  | .inr _, _ => True

theorem missingTransfer :
    (∀ s, Substance frame s → ∀ a, frame.has s a →
      detached (literal.aspect s a) true → detached (literal.aspect s a) false) ∧
    ¬ Transfer frame literal detached true false ∧
    detached (literal.thing 0) true ∧ ¬ detached (literal.thing 0) false ∧
    ¬ ∃ g, ModeOf frame 0 g := by
  refine ⟨fun _ _ _ _ _ => trivial,?_,rfl,Bool.false_ne_true,
    fun ⟨_,m⟩ => m.2.1 (only m.1).symm⟩
  intro via
  obtain ⟨_,_,back⟩ := via 0 sub rfl
  exact Bool.false_ne_true (back trivial)

end Ethica.Proofs.I.DeterminateThoughtTests
