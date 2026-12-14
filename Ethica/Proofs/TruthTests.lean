import Ethica.Proofs.MindTests

namespace Ethica.Proofs.II.Tests

open I I.Witness PartII V

/- Keep classification, attributes and states fixed. Vary the dependence
of one mode on another, keeping cognition and causation aligned. -/
def world (r : Nat → Nat → Prop) : Frame Nat Nat Bool := { frame with
  cause := fun y x => y = 0 ∨ (x ≠ 0 ∧ r y x)
  needs := fun x y => y = 0 ∨ (x ≠ 0 ∧ r y x) }

variable (r : Nat → Nat → Prop)

theorem sole {x} (s : Substance (world r) x) : x = 0 := (s.2 0 (Or.inl rfl)).symm

theorem base : Substance (world r) 0 :=
  ⟨Or.inl rfl, fun _ h => h.resolve_right (fun h => h.1 rfl)⟩

theorem soundWorld : Ground (world r) where
  classification := by
    intro x
    by_cases eq : x = 0
    · subst x; exact Or.inl (base r)
    · exact Or.inr ⟨0, base r, eq, Or.inr rfl, Or.inl rfl⟩
  cognition _ _ := id
  existing := ⟨true,1,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨(sourceAccount (world r) 0 (fun w _ => w = true)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [sole r sx, sole r sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [sole r sx, sole r sy]
    exact fun _ => Iff.rfl
  abundant := ground.abundant
  joint _ _ := ⟨0, base r, Or.inl rfl, Or.inl rfl⟩
  endowed _ s := ⟨0, Or.inl (sole r s)⟩

def coding : Ideas (world r) where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := presentation.idea
  object := presentation.object
  faithful := presentation.faithful
  aspect := presentation.aspect
  thinking := presentation.thinking

theorem explains : CausalReading (world r) := fun _ _ cause => .edge cause

def higher (y x : Nat) := x < y

theorem past {z x : Nat} :
    Path (world higher).cause z x ↔ z = 0 ∨ (x ≠ 0 ∧ x < z) := by
  constructor
  · intro path
    induction path with
    | edge e => exact e
    | step e _ ih =>
      rcases e with eq | ⟨ne, gt⟩
      · exact Or.inl eq
      obtain ⟨nz, large⟩ := ih.resolve_left ne
      exact Or.inr ⟨nz, Nat.lt_trans large gt⟩
  · exact fun h => .edge h

theorem noTwins : DistinctPasts (world higher) := by
  have witness (x y : Nat) (less : x < y)
      (same : ∀ z, Path (world higher).cause z x ↔ Path (world higher).cause z y) : False := by
    by_cases zero : x = 0
    · have path := (same (y+1)).mpr (past.mpr (Or.inr ⟨by omega, by omega⟩))
      have := past.mp path
      omega
    · have path := (same y).mp (past.mpr (Or.inr ⟨zero, less⟩))
      have := past.mp path
      omega
  intro x y same
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · exact (witness x y lt same).elim
  · exact eq
  · exact (witness y x gt (fun z => (same z).symm)).elim

theorem noncanonical :
    Ground (world higher) ∧ CausalReading (world higher) ∧ DistinctPasts (world higher) ∧
      (¬ ∃ x, (coding higher).idea x = 8) ∧ ParallelContent (coding higher) 8 1 ∧
      (∀ y x, ParallelContent (coding higher) y x → (coding higher).object y = x) := by
  refine ⟨soundWorld _, explains _, noTwins, ?_, decodedPast _ (soundWorld _) (fullAnalysis.mpr (explains _)) 8 trivial,
    (correspondenceIff _ (soundWorld _) (fullAnalysis.mpr (explains _))).mpr noTwins⟩
  rintro ⟨x, eq⟩
  change 3*x+3 = 8 at eq
  omega

def allModes (_ _ : Nat) := True

theorem twins :
    Ground (world allModes) ∧ CausalReading (world allModes) ∧
    ParallelContent (coding allModes) 8 2 ∧ (coding allModes).object 8 ≠ 2 ∧
    ¬ DistinctPasts (world allModes) := by
  have same (z) : Path (world allModes).cause z 1 ↔ Path (world allModes).cause z 2 :=
    ⟨fun _ => .edge (Or.inr ⟨by decide, trivial⟩), fun _ => .edge (Or.inr ⟨by decide, trivial⟩)⟩
  exact ⟨soundWorld _, explains _, fun z =>
    (decodedPast (coding allModes) (soundWorld _) (fullAnalysis.mpr (explains _)) 8 trivial z).trans (same z),
    (by decide : 1 ≠ 2), fun unique => (by decide : 1 ≠ 2) (unique _ _ same)⟩

/-- False singles out one situation. True merges two situations with
different answers. -/
def uneven : Judgment (Option Bool) Bool Bool where
  signal s := s.isSome
  reality s := s.getD false
  interpret _ := false
  supported s := by
    cases s with
    | none => exact ⟨none, rfl, rfl⟩
    | some _ => exact ⟨some false, rfl, rfl⟩

theorem lucky :
    Accurate uneven (some false) ∧ CanDoubt uneven (some false) ∧
    ¬ Reflects uneven 1 (some false) ∧ ¬ Adequate uneven ∧
    (∀ n, Reflects uneven n none) ∧ ¬ CanDoubt uneven none := by
  have clear : ClearAt uneven none := by
    intro t same
    cases t with
    | none => rfl
    | some _ => cases same
  have sure := (II.certaintyReport uneven none).mp clear
  have error : ¬ Accurate uneven (some true) := Bool.false_ne_true
  exact ⟨rfl, ⟨true, ⟨some true, rfl, rfl⟩, Ne.symm Bool.false_ne_true⟩,
    fun knew => error (knew (some true) rfl),
    (II.reportError uneven).mp ⟨some true, error⟩, sure.1, sure.2.1⟩

def prediction : Judgment Bool Unit Nat :=
  ⟨fun _ => (), fun _ => 2, fun _ => 2, fun w => ⟨w, rfl, rfl⟩⟩

theorem spuriousAlternatives :
    Ground frame ∧ Realizes production order ∧
    (∀ w, order.acts w 1 (prediction.reality w)) ∧ Adequate prediction ∧
    ∃ options : Unit → Nat → Prop,
      (∀ w, options (prediction.signal w) (prediction.interpret (prediction.signal w))) ∧
      options () 3 ∧ (∀ w, ¬ order.acts w 1 3) ∧ ¬ Warrant prediction options := by
  refine ⟨ground, consistent.2.1, fun _ => rfl, fun _ _ _ => rfl,
    fun _ n => n = 2 ∨ n = 3, fun _ => Or.inl rfl, Or.inr rfl,
    fun _ => (by decide : 3 ≠ 2), ?_⟩
  intro warranted
  obtain ⟨_, _, eq⟩ := warranted true 3 (Or.inr rfl)
  exact (by decide : 2 ≠ 3) eq

end Ethica.Proofs.II.Tests
