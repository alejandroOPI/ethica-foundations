import Ethica.Proofs.Referral

namespace Ethica.Proofs.II.Referral
open I PartII

variable {X A W : Type} {f : Frame X A W} {i : Ideas f}
  {truth : X → X → Prop} {x y z : X}

/-- Changing the final name preserves the whole conceptual past.
This uses only the definition of the order on represented objects. -/
theorem sameContent (eq : i.object y = i.object z) : objective i y = objective i z := by
  have swap {a b u} (same : i.object a = i.object b) (path : Path (IdeaOrder f i) u a) :
      Path (IdeaOrder f i) u b := by
    induction path with
    | edge e => exact .edge (by unfold IdeaOrder at *; rwa [← same])
    | step e _ ih => exact .step e (ih same)
  exact funext fun _ => propext ⟨swap eq,swap eq.symm⟩

/-- II.33's retention step uses only the forward direction of I.A4.
The proposed feature need not be the canonical idea of anything. -/
theorem retainedAt (a4 : A4 f) (pos : Positive i z x) : Exhibits i (i.idea x) z := by
  rcases pos.2.2 with same|before
  · exact .inl (sameContent ((i.faithful x).trans same.symm))
  right
  cases p7Forward a4 i before with
  | edge e => exact .edge (by simpa only [IdeaOrder,i.faithful] using e)
  | step e later => exact .step (by simpa only [IdeaOrder,i.faithful] using e) later

/-- For one specified account, the force test says exactly that this
account fails the independent truth test. It adds no error mechanism. -/
theorem forceIff (h : Ground f) (pos : Positive i z x) :
    ForcesError i (fun a b => a = i.idea b) truth z x ↔ ¬ truth (i.idea x) x := by
  obtain ⟨g,r⟩ := root h
  obtain ⟨inside,eq|need,_⟩ := r.2 z
  · exact (pos.2.1 (eq.symm ▸ r.1.1.1)).elim
  exact ⟨fun force => force g r inside need _ rfl (r.2 _).1 (retainedAt h.cognition pos),
    by rintro no _ _ _ _ _ rfl _ _; exact no⟩

/-- Even if the true representative can be chosen freely, one for each
decoded object already costs reverse causal paths, by I.A6 alone. -/
theorem fromTrue (a6 : A6 i truth) (all : ∀ x, ∃ y, i.object y = x ∧ truth y x) :
    CausalReading f := by
  intro u v need
  obtain ⟨y,eq,yes⟩ := all v
  exact (agreementIff.mp (a6 y v yes) u).mp (.edge (by
    simpa only [IdeaOrder,i.faithful,eq] using need))

theorem someAccountIff (a4 : A4 f) (i : Ideas f) :
    (∀ x, ∃ y, i.aspect y = i.thought ∧ i.object y = x ∧ Agreement i y x) ↔
      CausalReading f := by
  constructor
  · intro all
    apply fromTrue (i := i) (truth := Agreement i) (fun _ _ => id)
    intro x
    obtain ⟨y,_,hit⟩ := all x
    exact ⟨y,hit⟩
  intro paths x
  exact ⟨_,i.thinking x,i.faithful x,agreementIff.mpr fun z =>
    ((parallelCost a4 i).mpr (fullAnalysis.mpr paths) z x).symm⟩

/-- Restricting falsity to an account of a specific object gives a
converse to the step from II.32 to II.33. To recover the universal
statement each target must have a positive feature to test. -/
theorem noForceIff (h : Ground f) (i : Ideas f) (truth : X → X → Prop)
    (covered : ∀ x, ∃ z, Positive i z x) :
    (¬ ∃ z x, Positive i z x ∧ ForcesError i (fun a b => a = i.idea b) truth z x) ↔
      ∀ x, truth (i.idea x) x := by
  constructor
  · intro none x
    obtain ⟨z,pos⟩ := covered x
    exact Classical.byContradiction fun no => none ⟨z,x,pos,(forceIff h pos).mpr no⟩
  rintro all ⟨z,x,pos,bad⟩
  exact (forceIff h pos).mp bad (all x)

theorem costOfExclusion (h : Ground f) (i : Ideas f) (covered : ∀ x, ∃ z, Positive i z x) :
    (¬ ∃ z x, Positive i z x ∧
      ForcesError i (fun a b => a = i.idea b) (Agreement i) z x) ↔ CausalReading f := by
  rw [noForceIff h i _ covered]
  exact ⟨fun all => fromTrue (i := i) (truth := Agreement i) (fun _ _ => id)
      (fun x => ⟨_,i.faithful x,all x⟩),
    fun paths x => agreementIff.mpr fun z => ((parallelCost h.cognition i).mpr (fullAnalysis.mpr paths) z x).symm⟩

end Ethica.Proofs.II.Referral
