import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.III

variable {X A W : Type} {f : I.Frame X A W} {i : II.Ideas f}

/-- The finite tests of II.14, also meaningful for unbounded repertoires. -/
def Fits (items : X → Prop) (k : Nat) :=
  ∃ family : Fin k → X, (∀ j, items (family j)) ∧ Function.Injective family

def Capacity (items : X → Prop) (n : Nat) :=
  Fits items n ∧ ∀ k, Fits items k → k ≤ n

def ReportsOnly (m : II.Mind i) :=
  ∀ y, m.sees y → m.event m.body (i.object y) ∧ i.idea (i.object y) = y

theorem forwardCapacity (h : I.Ground f) (m : II.Mind i) (k : Nat) :
    Fits (m.event m.body) k → Fits m.sees k := by
  rintro ⟨family, events, distinct⟩
  obtain ⟨ideas, seen, _, unique⟩ := II.capacityReport m h family (fun _ _ eq => distinct eq) events
  exact ⟨ideas, seen, fun ⦃u v⦄ => unique u v⟩

theorem reflectedCapacity (h : I.Ground f) (m : II.Mind i) (reports : ReportsOnly m)
    (k : Nat) : Fits (m.event m.body) k ↔ Fits m.sees k := by
  refine ⟨forwardCapacity h m k, ?_⟩
  rintro ⟨family, seen, distinct⟩
  refine ⟨fun j => i.object (family j), fun j => (reports _ (seen j)).1, ?_⟩
  intro u v same
  exact distinct (((reports _ (seen u)).2.symm.trans (congrArg i.idea same)).trans
    (reports _ (seen v)).2)

theorem equalCapacity (h : I.Ground f) (m : II.Mind i) (reports : ReportsOnly m)
    {b t : Nat} (body : Capacity (m.event m.body) b) (mind : Capacity m.sees t) :
    b = t :=
  Nat.le_antisymm (mind.2 b ((reflectedCapacity h m reports b).mp body.1))
    (body.2 t ((reflectedCapacity h m reports t).mpr mind.1))

/-- Each stimulus selects a condition of the observer. The units on
the two scales may differ. Each scale is calibrated independently. -/
structure Measures (Stimulus : Type) where
  Entity : Type
  Attribute : Type
  State : Type
  frame : I.Frame Entity Attribute State
  ground : I.Ground frame
  ideas : II.Ideas frame
  observer : Stimulus → II.Mind ideas
  reports : ∀ x, ReportsOnly (observer x)
  events : Stimulus → Nat
  thoughts : Stimulus → Nat
  countBody : ∀ x, Capacity ((observer x).event (observer x).body) (events x)
  countMind : ∀ x, Capacity (observer x).sees (thoughts x)
  physical : Nat → Nat
  mental : Nat → Nat
  bodyScale : ∀ n m, n < m → physical n < physical m
  mindScale : ∀ n m, n < m → mental n < mental m

structure Appraisal (Stimulus : Type) extends Measures Stimulus where
  neutral : Stimulus
  effort : Stimulus → Prop
  prefers : ∀ x y, effort x → mental (thoughts x) < mental (thoughts y) → effort y
  baseline : effort neutral

def Measures.body (a : Measures X) (x : X) := a.physical (a.events x)
def Measures.mind (a : Measures X) (x : X) := a.mental (a.thoughts x)

theorem scaleComparison {score : Nat → Nat} (rising : ∀ n m, n < m → score n < score m)
    (n m : Nat) : score n < score m ↔ n < m := by
  refine ⟨fun better => ?_, rising _ _⟩
  rcases Nat.lt_trichotomy n m with less | same | more
  · exact less
  · subst m; exact (Nat.lt_irrefl _ better).elim
  · exact (Nat.lt_asymm better (rising _ _ more)).elim

theorem parallelScales (a : Measures X) (x y : X) :
    (a.body x < a.body y ↔ a.mind x < a.mind y) ∧
    (a.body y < a.body x ↔ a.mind y < a.mind x) ∧
    (a.body x = a.body y ↔ a.mind x = a.mind y) := by
  have count (z) := equalCapacity a.ground (a.observer z) (a.reports z)
    (a.countBody z) (a.countMind z)
  have compare (u v) : a.body u < a.body v ↔ a.mind u < a.mind v := by
    unfold Measures.body Measures.mind
    rw [scaleComparison a.bodyScale, scaleComparison a.mindScale, count u, count v]
  have first := compare x y
  have last := compare y x
  exact ⟨first, last, by omega⟩

end Ethica.Proofs.III
