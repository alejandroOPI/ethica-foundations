import Ethica.Proofs.SourceClosure
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.II.SourceClosure
open I
variable {X L A W : Type} {inputs : X × L → X × L → Prop}
  {seen : X × L → Prop} {x : X}

/-- Start at each test of x. Up to the first observation, each
question must have a supplier and all its suppliers must remain
in the region. No condition beyond an observed node is needed. -/
def SuppliedUntil (inputs : X × L → X × L → Prop) (seen : X × L → Prop) (x : X) :=
  ∃ region : X × L → Prop, (∀ k, region (x,k)) ∧
    ∀ i, region i → ¬ seen i → (∃ j, inputs j i) ∧ ∀ j, inputs j i → region j

/-- I.29–33 track infinite regresses. II.40 also tests unexplained
terminal values. The finite obstruction is exactly local supply. -/
theorem observationIff :
    (∀ k, determined inputs seen (x,k)) ↔
      Covers inputs seen x ∧ SuppliedUntil inputs seen x := by
  constructor
  · intro all
    refine ⟨?_,Derivation inputs seen,fun k => branches.mp (exactTest.mp (all k)),?_⟩
    · intro c start edges
      apply exactTest.mp (all (c 0).2) c
      · exact Prod.ext start rfl
      exact fun n => Or.inl (edges n)
    · intro i tree miss
      cases tree with
      | given hit => exact (miss hit).elim
      | infer live next => exact ⟨live,next⟩
  rintro ⟨cover,region,first,supply⟩ k
  apply exactTest.mpr
  intro c start steps
  apply Classical.byContradiction
  intro none
  have advance (n) (here : region (c n)) : inputs (c (n+1)) (c n) ∧ region (c (n+1)) := by
    obtain ⟨live,closed⟩ := supply _ here (fun hit => none ⟨n,hit⟩)
    have edge := (steps n).resolve_right (fun endCase => endCase.2 live)
    exact ⟨edge,closed _ edge⟩
  have inside (n) : region (c n) := by
    induction n with
    | zero => rw [start]; exact first _
    | succ n ih => exact (advance n ih).2
  exact none (cover c (congrArg Prod.fst start) (fun n => (advance n (inside n)).1))

/-- Specialize the observation theorem to the constitutive tests
of a mind. Operation is quantified over every compatible history
and rule. No reading of A4 beyond Ground enters. -/
theorem operationalIff {f : Frame X A W} (h : Ground f) (p : Production f)
    (causal : ∀ i j, inputs i j → f.cause i.1 j.1)
    (mind : X) (visible : L → Prop) (x : X) :
    let read := fun i : X × L => i.1 = mind ∧ visible i.2
    adequate inputs mind visible x ↔ SuppliedUntil inputs read x ∧
      ∀ {S B D : Type} (u : History f S B) (l : Mechanism f B L D),
        l.uses = inputs → Operation p u l → ∀ w v, record u l read w = record u l read v →
        ∀ a b, u.acts w x a → u.acts v x b → a = b := by
  intro read
  unfold adequate
  rw [observationIff,and_comm,I.coverageIff h p inputs causal read x]

end Ethica.Proofs.II.SourceClosure
