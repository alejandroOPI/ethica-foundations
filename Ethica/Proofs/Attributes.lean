import Ethica.Proofs.Order
import Ethica.Proofs.Principles

namespace Ethica.Proofs.I
open PartI.Reality

variable {X A W K R : Type} {f : Frame X A W}

/-- Requiring strict growth for *all* descriptions is equivalent to
giving each constituent an attribute through which it alone is seen. -/
theorem perceptionCost (see : A → K → Prop) :
    (∀ u v, Enriches u v → Enriches (Appears see u) (Appears see v)) ↔
    Distinctive see := by
  constructor
  · intro grows k
    obtain ⟨_,a,⟨j,_,seen⟩,lost⟩ := grows (fun j => k ≠ j) (fun _ => True)
      ⟨fun _ _ => trivial,k,trivial,fun h => h rfl⟩
    have only (i) (hi : see a i) : k = i :=
      Classical.byContradiction fun ne => lost ⟨i,ne,hi⟩
    exact ⟨a,(only _ seen).symm ▸ seen,only⟩
  · intro privateView u v gain
    let frame : Frame (K → Prop) A Unit :=
      ⟨Eq,Eq,Eq,Eq,fun _ _ => True,Appears see,fun _ _ => False⟩
    exact p9 frame id see (fun _ _ => Iff.rfl) privateView (x := u) (y := v) gain

theorem recoverContent (see : A → K → Prop) :
    Function.Injective (Appears see) ↔ Distinctive see :=
  recoverProfile see

theorem perceivedOrder (content : X → K → Prop) (see : A → K → Prop)
    (d4 : Perceives f content see) (specific : Distinctive see) (x y : X) :
    Enriches (content x) (content y) ↔ Enriches (f.has x) (f.has y) := by
  refine ⟨p9 f content see d4 specific,?_⟩
  rintro ⟨keep,a,now,before⟩
  obtain ⟨k,new,seen⟩ := (d4 y a).mp now
  refine ⟨?_,k,new,fun old => before ((d4 x a).mpr ⟨k,old,seen⟩)⟩
  intro j old
  obtain ⟨b,visible,only⟩ := specific j
  obtain ⟨i,present,via⟩ := (d4 y b).mp (keep b ((d4 x b).mpr ⟨j,old,visible⟩))
  exact (only i via).symm ▸ present

theorem directPerception (content : X → A → Prop) (d4 : Expresses f content) :
    Perceives f content Eq := by
  intro z a
  exact ⟨fun h => ⟨a,(d4 z a).mpr h,rfl⟩,fun ⟨_,h,eq⟩ => (d4 z a).mp (eq.symm ▸ h)⟩

theorem eqDistinguishes : Distinctive (Eq : A → A → Prop) :=
  fun a => ⟨a,rfl,fun _ h => h⟩

/-- A fixed profile with room for one more attribute has strictly
smaller cardinality than every richer profile exactly when it is
Dedekind finite. A missing value of a proper self-embedding can be
used to accommodate the extra attribute. -/
theorem cardinalCost (small : A → Prop) {extra : A} (room : ¬ small extra) :
    DedekindFinite (Subtype small) ↔ ∀ large, Enriches small large → Fewer small large := by
  constructor
  · exact fun finite _ gain => strictCount gain finite
  · classical
    intro grows embed inj missing
    apply Classical.byContradiction
    intro hole
    let larger (a : A) := small a ∨ a = extra
    let back (a : Subtype larger) := if h : small a.val then embed ⟨a.val,h⟩ else missing
    apply (grows larger ⟨fun _ h => Or.inl h,extra,Or.inr rfl,room⟩).2
    refine ⟨back,?_⟩
    intro x y same
    unfold back at same
    split at same <;> split at same
    · exact Subtype.ext (congrArg (fun t : Subtype small => t.val) (inj same))
    · exact (hole ⟨_,same⟩).elim
    · exact (hole ⟨_,same.symm⟩).elim
    · rename_i hx hy
      exact Subtype.ext ((x.property.resolve_left hx).trans (y.property.resolve_left hy).symm)

/-- Two distinct constituents may always appear together. Even if
each has visible attributes, an increase can disappear completely. -/
theorem merged :
    ∃ see : Nat → Bool → Prop, (∀ i, ∃ a, see a i) ∧
      ∃ u v, Enriches u v ∧ Appears see u = Appears see v := by
  refine ⟨fun _ _ => True,fun _ => ⟨0,trivial⟩,(fun i => i = true),(fun _ => True),
    ⟨fun _ _ => trivial,false,trivial,Bool.false_ne_true⟩,?_⟩
  exact funext fun _ => propext ⟨fun _ => ⟨true,trivial,trivial⟩,fun _ => ⟨true,rfl,trivial⟩⟩

end Ethica.Proofs.I
