import Ethica.Proofs.CommonFeatures

namespace Ethica.Proofs.II.SharedEssence

open I PartII HumanEssence CommonFeatures

variable {X A W : Type} {f : Frame X A W} {b a : X} {family : X → Prop}

/-- The exact condition on a family for excluding every common
concept, including the alleged individual's own concept. -/
theorem conceptualIff :
    (∀ z, (∀ x, family x → Involves f x z) → ¬ Reciprocal f z b) ↔
      ∃ x, family x ∧ ¬ Involves f x b := by
  constructor
  · intro exclude
    apply Classical.byContradiction
    intro none
    exact exclude b (fun x member => Classical.byContradiction fun no =>
      none ⟨x,member,no⟩) ⟨fun _ => Iff.rfl,.self _,.self _⟩
  · rintro ⟨x,member,apart⟩ z shared
    exact independent (shared x member) apart

/-- In the stronger reading a feature must also be present whenever
any bearer is present. -/
def shared (f : Frame X A W) (family : X → Prop) (z : X) :=
  ∀ x, family x → Involves f x z ∧ ∀ w, f.holds w x → f.holds w z

def separates (f : Frame X A W) (family : X → Prop) (b : X) :=
  ∃ x, family x ∧ (¬ Involves f x b ∨ ∃ w, f.holds w x ∧ ¬ f.holds w b)

/-- Either half of the reciprocal definition can fail. The witness
may be conceivable without b or present when b is absent. -/
theorem familyIff :
    (∀ z, shared f family z → ¬ Reciprocal f z b) ↔ separates f family b := by
  constructor
  · intro exclude
    apply Classical.byContradiction
    intro no
    apply exclude b _ ⟨fun _ => Iff.rfl,.self _,.self _⟩
    intro x member
    exact ⟨Classical.byContradiction fun miss => no ⟨x,member,Or.inl miss⟩,
      fun w live => Classical.byContradiction fun absent =>
        no ⟨x,member,Or.inr ⟨w,live,absent⟩⟩⟩
  · rintro ⟨x,member,apart|⟨w,live,absent⟩⟩ z all form
    · exact independent (all x member).1 apart form
    · exact absent ((form.1 w).mp ((all x member).2 w live))

/-- Restricting attention to *distinct* candidates adds an exception:
the individual may have no distinct reciprocal at all. -/
theorem distinctIff :
    (∀ z, z ≠ b → shared f family z → ¬ Reciprocal f z b) ↔
      separates f family b ∨ ¬ ∃ z, z ≠ b ∧ Reciprocal f z b := by
  constructor
  · intro exclude
    apply Classical.or_iff_not_imp_left.mpr
    rintro no ⟨z,ne,form⟩
    apply exclude z ne _ form
    intro x member
    have needs : Involves f x b := Classical.byContradiction fun apart =>
      no ⟨x,member,Or.inl apart⟩
    have uses {u v} (p : Involves f u v) : Involves f v z → Involves f u z := by
      induction p with
      | self => exact id
      | via edge _ ih => exact fun tail => .via edge (ih tail)
    exact ⟨uses needs form.2.1,fun w live => (form.1 w).mpr
      (Classical.byContradiction fun absent => no ⟨x,member,Or.inr ⟨w,live,absent⟩⟩)⟩
  · rintro (apart|none) z ne all form
    · exact familyIff.mpr apart z all form
    · exact none ⟨z,ne,form⟩

/-- If 'all' ranges over everything, the substance itself provides
a witness for each mode. This does not settle the bodily reading. -/
theorem allThings (h : Ground f) (mode : ¬ Substance f b)
    (every : ∀ x, Involves f x a) : ¬ Reciprocal f a b := by
  obtain ⟨g,r⟩ := root h
  have sub : Substance f g := r.1.1.1
  apply independent (every g)
  intro back
  exact mode ((involvesSelf f sub back).symm ▸ sub)

end Ethica.Proofs.II.SharedEssence

namespace Ethica.Proofs.II

open I CommonFeatures SharedEssence HumanEssence IdeaParts

/-- II.37. Test each individual against the family of bearers.
It suffices that some bearer can be or be conceived without the
individual. In an assembly a single proper member does the work. -/
theorem bySeparation {X A W : Type} {f : Frame X A W} {family : X → Prop}
    {a : X} (common : shared f family a) (b : X)
    (apart : separates f family b ∨
      ∃ (J : Type) (r : CausalAccount f) (pieces : J → X),
        Nonempty (Assembly r b pieces) ∧ ∃ j, family (pieces j)) :
    ¬ Reciprocal f a b := by
  rcases apart with witness|⟨J,r,pieces,⟨build⟩,j,member⟩
  · exact familyIff.mpr witness a common
  · exact notEssence build j (common _ member).1

end Ethica.Proofs.II
