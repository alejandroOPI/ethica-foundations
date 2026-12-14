import Ethica.Proofs.SharedEssence
import Ethica.Proofs.ConstitutiveActs

namespace Ethica.Proofs.II
open I HumanEssence SharedEssence ConstitutiveActs

variable {X A W T : Type} {f : Frame X A W} {q : Scope f T} {p : Production f}
  {b a x : X} {attr : A} {family : X → Prop} {piece : X → X → Prop}

namespace CommonBearers

/-- What is needed for a uniform inference about presence alone?
Test all predicates on states. The predicate that some bearer is
present witnesses necessity, even if no individual represents it. -/
theorem coverageIff :
    (∀ property : W → Prop, (∀ w y, family y → f.holds w y → property w) →
      ∀ w, property w) ↔ ∀ w, ∃ y, family y ∧ f.holds w y := by
  constructor
  · exact fun all => all _ (fun _ y mem live => ⟨y,mem,live⟩)
  intro all property common w
  obtain ⟨y,mem,live⟩ := all w
  exact common w y mem live

/-- A manifestation of an extended mode has a bodily bearer.
It may be the mode itself or a constituent, varying with the date.
An infinite mode need not count as a finite body. -/
def Manifest (q : Scope f T) (p : Production f) (attr : A)
    (piece : X → X → Prop) (family : X → Prop) :=
  ∀ y, Kind p y attr → ∀ w u, q.present y w u →
    ∃ z, (z = y ∨ piece y z) ∧ family z ∧ f.holds w z

theorem occupied (h : Ground f) (laws : DatedLaws q) (seeds : Seeds p q)
    (own : Kind p x attr) (showing : Manifest q p attr piece family) (time : T) :
    ∀ w, ∃ y, family y ∧ f.holds w y := by
  obtain ⟨y,kind,path⟩ := seeds x attr own
  have always := (deriveConsequence h ((traceAttribute _ _ _).mp path)).2.2 laws
  intro w
  obtain ⟨z,_,mem,live⟩ := showing y kind w time (always w time)
  exact ⟨z,mem,live⟩

/-- In the family of II.11 a gap in the person's life suffices
also for the object of the constitutive idea. -/
theorem objectGap {i : Ideas f} {part : X → Prop} (clock : Clock i q part)
    {person : X} (away : ∃ w, ¬ f.holds w person)
    (base : Essential f clock.occurs person part (i.idea b)) :
    ¬ Necessary f b := by
  have eq := (clock.presence away base).2
  obtain ⟨w,no⟩ := away
  exact fun all => no ((eq w).mp (all w))

end CommonBearers
open CommonBearers

/-- II.37 on the existence clause of II.D2. The physical premises
are independent of the individual and of the proposed common feature. -/
theorem p37 (h : Ground f) (laws : DatedLaws q) (seeds : Seeds p q)
    (own : Kind p x attr) (showing : Manifest q p attr piece family) (time : T)
    (common : ∀ y, family y → ∀ w, f.holds w y → f.holds w a) :
    Necessary f a ∧ ∀ b, ¬ Necessary f b →
      separates f family b ∧ ¬ Constitutes f a b ∧ ¬ Reciprocal f a b := by
  have cover := occupied h laws seeds own showing time
  have always : Necessary f a := coverageIff.mpr cover _ (fun w y mem => common y mem w)
  refine ⟨always,fun b gap => ?_⟩
  have no : ¬ Constitutes f a b := fun eq => gap (fun w => (eq w).mp (always w))
  refine ⟨?_,no,fun form => no form.1⟩
  apply Classical.byContradiction
  intro none
  apply gap
  intro w
  obtain ⟨y,mem,live⟩ := cover w
  exact Classical.byContradiction fun missing => none ⟨y,mem,.inr ⟨w,live,missing⟩⟩

end Ethica.Proofs.II
