import Ethica.Proofs.Foundations

namespace Ethica.Proofs.I.PartialNegation

variable {K X A W : Type}

/-- I.8 scholium 1. The respects in which one nature can be
affirmed. Realizing a more demanding respect includes every
weaker one. Equality alone gives the unordered case. -/
structure Respects (K : Type) where
  le : K → K → Prop
  refl : ∀ k, le k k
  trans : ∀ {i j k}, le i j → le j k → le i k

variable (r : Respects K) (view : W → K → Prop)

def closed (present : K → Prop) :=
  ∀ j k, r.le j k → present k → present j

/-- A state tests for a manifestation somewhere in its range. -/
def meets (present : K → Prop) (w : W) := ∃ k, view w k ∧ present k

/-- For each respect there is a test demanding at least that much.
This condition is on the states, independently of any bearer. -/
def testsAll := ∀ j, ∃ w, ∀ k, view w k → r.le j k

/-- Sharp for the inference on all downward closed extents. If no
state tests a given respect, the extent omitting that respect and
everything above it still passes every test. -/
theorem testIff :
    testsAll r view ↔
      ∀ present, closed r present → (∀ w, meets view present w) → ∀ j, present j := by
  constructor
  · intro tests present down yes j
    obtain ⟨w,demands⟩ := tests j
    obtain ⟨k,visible,there⟩ := yes w
    exact down _ _ (demands k visible) there
  · intro forces j
    apply Classical.byContradiction
    intro none
    let rest := fun k => ¬ r.le j k
    have down : closed r rest := fun _ _ le no h => no (r.trans h le)
    have pass (w) : meets view rest w := by
      apply Classical.byContradiction
      intro miss
      exact none ⟨w,fun k inView => Classical.byContradiction fun no => miss ⟨k,inView,no⟩⟩
    exact forces rest down pass j (r.refl j)

def unordered (K : Type) : Respects K := ⟨Eq,fun _ => rfl,Eq.trans⟩

/-- When no respect implies any other, each must be testable alone.
Nonempty views exclude vacuous tests that nothing could pass. -/
theorem singletonIff (live : ∀ w, ∃ k, view w k) :
    (∀ present, (∀ w, meets view present w) → ∀ j, present j) ↔
      ∀ j, ∃ w, ∀ k, view w k ↔ k = j := by
  constructor
  · intro forces j
    obtain ⟨w,test⟩ := (testIff (unordered K) view).mpr (fun _ _ => forces _) j
    obtain ⟨a,yes⟩ := live w
    have eq : j = a := test a yes
    exact ⟨w,fun k => ⟨fun seen => (test k seen).symm,fun same => (same.trans eq).symm ▸ yes⟩⟩
  · intro singles present pass j
    obtain ⟨w,only⟩ := singles j
    obtain ⟨k,seen,yes⟩ := pass w
    exact (only k).mp seen ▸ yes

variable {f : Frame X A W} {s : X} (present : K → Prop)

/-- A possible substantial boundary entails some partial negation.
The reverse implication would require a further account of how a
missing respect supplies another thing. -/
def deniesPart (f : Frame X A W) (s : X) (extent : K → Prop) :=
  ∀ y, Substance f y → y ≠ s → PartI.Shares f.has y s → f.limitedBy s y →
    ∃ k, ¬ extent k

/-- The argument of the first scholium, with its semantic premises
exposed. It uses I.7 and does not rely on uniqueness from I.5. -/
theorem viaSeven (a4 : A4 f) (rationale : Reasons f) (sub : Substance f s)
    (actual : ∃ w, f.holds w s)
    (interpret : ∀ w, f.holds w s ↔ meets view present w)
    (down : closed r present) (tests : testsAll r view) (part : deniesPart f s present) :
    (∀ k, present k) ∧ InfiniteInKind f s := by
  have necessary := (p7 f a4 rationale.substances sub actual).2
  have full := (testIff r view).mp tests present down fun w => (interpret w).mp (necessary w)
  refine ⟨full,?_⟩
  rintro ⟨y,sy,ne,same,limit⟩
  obtain ⟨k,missing⟩ := part y sy ne same limit
  exact missing (full k)

/-- Distinguish constitutive absence from a rival displaying
something missing. For the latter reading, D2 requires no
additional source of bearers. -/
theorem coverageIff (extent : X → K → Prop)
    (records : ∀ y, Substance f y → y ≠ s → PartI.Shares f.has y s →
      (f.limitedBy s y ↔ ∃ k, extent y k ∧ ¬ extent s k)) :
    InfiniteInKind f s ↔
      ∀ y, Substance f y → PartI.Shares f.has y s → ∀ k, extent y k → extent s k := by
  constructor
  · intro inf y sy shared k yes
    by_cases same : y = s
    · exact same ▸ yes
    exact Classical.byContradiction fun no =>
      inf ⟨y,sy,same,shared,(records y sy same shared).mpr ⟨k,yes,no⟩⟩
  · rintro all ⟨y,sy,ne,shared,limit⟩
    obtain ⟨k,yes,no⟩ := (records y sy ne shared).mp limit
    exact no (all y sy shared k yes)

end Ethica.Proofs.I.PartialNegation
