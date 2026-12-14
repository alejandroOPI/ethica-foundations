import Ethica.Proofs.Conatus

namespace Ethica.Proofs.III

open PartIII

variable {B P O V Person Time : Type}

/-- The disposition of the person can change while the object is held
fixed. These are possibilities of co-occurrence and succession, not
a requirement that every individual exhibit every disposition. -/
structure Repertoire (B Person Time : Type) where
  state : Person → Time → B
  together : ∀ b d, ∃ p q t, state p t = b ∧ state q t = d
  successive : ∀ b d, ∃ p t u, state p t = b ∧ state p u = d

/-- The availability argument of III.51 works for any irreflexive
contrast, including one that requires two genuine passions. -/
theorem Repertoire.realizes {B P U : Type} (r : Repertoire B P U) (different : B → B → Prop)
    (apart : ∀ b, ¬ different b b) :
    ((∃ p q t, p ≠ q ∧ different (r.state p t) (r.state q t)) ∧
     (∃ a u v, u ≠ v ∧ different (r.state a u) (r.state a v))) ↔
    ∃ b c, different b c := by
  constructor
  · rintro ⟨⟨p,q,t,_,diff⟩,_⟩
    exact ⟨_,_,diff⟩
  · rintro ⟨b,c,diff⟩
    have ne : b ≠ c := fun eq => apart b (eq.symm ▸ diff)
    obtain ⟨p,q,t,left,right⟩ := r.together b c
    obtain ⟨a,u,v,before,after⟩ := r.successive b c
    refine ⟨⟨p,q,t,?_,by rwa [left,right]⟩,a,u,v,?_,by rwa [before,after]⟩
    · rintro rfl
      exact ne (left.symm.trans right)
    · rintro rfl
      exact ne (before.symm.trans after)

variable (c : II.Channel B P O) (feel : O → V)

def contrast := ∃ b x d y, feel (c.mix b x) ≠ feel (c.mix d y)

theorem fixedObjectIff :
    (∃ x b d, feel (c.mix b x) ≠ feel (c.mix d x)) ↔ contrast c feel := by
  constructor
  · rintro ⟨x, b, d, ne⟩
    exact ⟨b,x,d,x,ne⟩
  · rintro ⟨b,x,d,y,ne⟩
    by_cases same : feel (c.mix b x) = feel (c.mix d x)
    · refine ⟨d,x,y,?_⟩
      rw [c.symmetric x d, c.symmetric y d]
      exact fun eq => ne (same.trans eq)
    · exact ⟨x,b,d,same⟩

variable (r : Repertoire B Person Time)

def reaction (x : B) (p : Person) (t : Time) :=
  feel (c.mix (r.state p t) x)

def variation (x : B) :=
  (∃ p q t, p ≠ q ∧ reaction c feel r x p t ≠ reaction c feel r x q t) ∧
  ∃ p t u, t ≠ u ∧ reaction c feel r x p t ≠ reaction c feel r x p u

theorem variationIff (x : B) :
    variation c feel r x ↔ ∃ b d, feel (c.mix b x) ≠ feel (c.mix d x) := by
  exact r.realizes (fun b d => feel (c.mix b x) ≠ feel (c.mix d x))
    (fun _ ne => ne rfl)

/-- Across joint encounters it suffices to have any affective contrast.
Symmetry moves one difference to the side of the affected body.
Part II still rules out recovering the object from a lone response. -/
theorem variedDispositions (distinct : contrast c feel) :
    (∃ x, variation c feel r x) ∧
    ¬ PartII.Determines (fun e => feel (II.observe c e)) II.Encounter.other := by
  obtain ⟨x, witness⟩ := (fixedObjectIff c feel).mpr distinct
  exact ⟨⟨x, (variationIff c feel r x).mpr witness⟩,
    fun read => II.otherReport c (fun _ _ eq => read _ _ (congrArg feel eq))⟩

end Ethica.Proofs.III
