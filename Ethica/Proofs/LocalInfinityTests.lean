import Ethica.Proofs.LocalInfinity

namespace Ethica.Proofs.I.LocalInfinityTests

open LocalInfinity PartI.Reality

variable {X A W : Type}

private def enduring (f : Frame X A W) (all : ∀ w x, f.holds w x) : Reasons f where
  inner _ := True
  explain _ _ _ := Or.inl trivial
  absence x h _ := h.elim fun w no => no (all w x)

/-- Every profile misses its own index. The profiles cannot be
nested despite discernibility, fixed modes and finite coverage.
Strict extension as a law of limitation permits all these rivals. -/
theorem overlapping :
    let f := Models.overlapping
    Discernible f ∧ FixedModes f ∧ FiniteCoverage f ∧
    (∀ x y, f.limitedBy x y ↔ Enriches (f.has x) (f.has y)) ∧
    unlimited f ∧ ¬ NoSharing f ∧ ¬ comparable f := by
  intro f
  obtain ⟨_,disc,fixed,_,_,_,_,⟨x,y,sx,sy,ne,share⟩,_⟩ := Models.withoutUnity
  have no : ¬ NoSharing f := fun unique => ne (unique _ _ sx sy share)
  have law (s t) : f.limitedBy s t ↔ Enriches (f.has s) (f.has t) := by
    refine ⟨False.elim,fun gain => ?_⟩
    have eq : s = t := Classical.byContradiction fun diff => gain.1 t diff rfl
    obtain ⟨a,extra,missing⟩ := gain.2
    exact missing (eq.symm ▸ extra)
  have free : unlimited f := by
    intro s _
    apply (maximalIff f f.has s (fun t _ => law s t)).mpr
    exact fun t _ => (law s t).mpr
  exact ⟨disc,fixed,Models.finiteInsufficient.1,law,free,no,
    fun order => no ((noSharingIff _).mpr ⟨free,order⟩)⟩

/-- The two bearers have identical profiles but different modes.
Proper inclusion really does limit a mode in this frame. -/
def twins := { Twins.frame with limitedBy := fun x y => Enriches (Twins.frame.has x) (Twins.frame.has y) }

theorem equalExtents :
    AttributeUnity twins ∧ ¬ FixedModes twins ∧ ¬ NoSharing twins ∧
    twins.limitedBy (false,false) (false,true) ∧
    PartI.Shares twins.has (false,false) (false,true) ∧
    ∀ x, Substance twins x →
      Necessary twins x ∧ InfiniteInKind twins x ∧ NoIndependentLimit twins x := by
  have unity : AttributeUnity twins := Twins.duplicate.2.2.1
  have separate : (false,true) ≠ (true,true) := by decide
  have share : PartI.Shares twins.has (false,true) (true,true) := ⟨0,Or.inl rfl,Or.inl rfl⟩
  have no : ¬ NoSharing twins :=
    fun unique => separate (unique _ _ (Twins.sub _) (Twins.sub _) share)
  have a4 : A4 twins := fun _ _ h => h
  let why := enduring twins (fun _ _ => trivial)
  refine ⟨unity,Twins.duplicate.2.2.2.2.2.2.2.1,no,?_,
    ⟨1,Or.inr rfl,Or.inl rfl⟩,?_⟩
  · exact ⟨fun _ _ => Or.inl rfl,0,Or.inl rfl,
      fun h => h.elim Bool.false_ne_true (Ne.symm Bool.false_ne_true)⟩
  · intro x sx
    have top : maximal twins twins.has x :=
      fun y h gain => gain.2.elim fun a tests => tests.2 ((unity y x h.1 sx h.2.2 a).mp tests.1)
    have keep : ∀ y z, twins.needs y z → included (twins.has y) (twins.has z) := by
      intro y z h
      change Twins.bearer y = z at h
      subst z
      exact fun _ _ => Or.inl rfl
    have direct := fromPerception twins a4 why unity twins.has Eq
      (fun _ a => ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩)
      (fun a => ⟨a,rfl,fun _ eq => eq⟩) sx ⟨(),trivial⟩ (fun _ _ => id)
    exact ⟨direct.1,direct.2,(throughBearer twins a4 why twins.has keep sx
      ⟨(),trivial⟩ (fun _ _ _ _ => id) top).2.2⟩

/-- Add one previously absent attribute to an infinite profile.
This suffices for limitation on the inclusion reading even though
the two profiles have the same cardinality. -/
def nested := { Models.richer with limitedBy := fun x y => Enriches (Models.richer.has x) (Models.richer.has y) }

theorem properExtension :
    comparable nested ∧ ¬ Fewer (nested.has false) (nested.has true) ∧
    ¬ InfiniteInKind nested false ∧ InfiniteInKind nested true ∧ ¬ NoSharing nested := by
  obtain ⟨_,gain,card⟩ := Models.noCardinalIncrease
  have share : PartI.Shares nested.has true false := ⟨1,Or.inl rfl,Or.inr Nat.zero_lt_one⟩
  have no : ¬ InfiniteInKind nested false :=
    fun free => free ⟨true,⟨rfl,fun _ eq => Eq.symm eq⟩,(Ne.symm Bool.false_ne_true),share,gain⟩
  have disc : Discernible nested := by
    intro x y ne
    have lacks : ¬ nested.has false 0 := fun h => h.elim Bool.false_ne_true (Nat.lt_irrefl _)
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact ⟨.negate (.feature 0),lacks,fun h => h (Or.inl rfl)⟩
    · exact ⟨.feature 0,Or.inl rfl,lacks⟩
    · exact (ne rfl).elim
  have compare := fromNested nested disc (Models.fixed nested.has nested.holds) (by
    intro x y _ _
    cases x <;> cases y
    · exact Or.inl (fun _ => id)
    · exact Or.inl gain.1
    · exact Or.inr gain.1
    · exact Or.inl (fun _ => id)) (fun _ _ _ _ => id)
  exact ⟨compare,card,no,fromMaximal nested nested.has (fun _ _ => id)
    (fun _ _ h => h.2.elim fun _ extra => extra.2 (Or.inl rfl)),
    fun unique => no (((noSharingIff _).mp unique).1 false (⟨rfl,fun _ eq => Eq.symm eq⟩))⟩

/-- A magnitude of zero for both copies fails to distinguish
them. With unequal measurements under the very same attribute
the smaller copy acquires a limiter. -/
def sized (split : Bool) := { Models.indiscernibles with
  limitedBy := greater Models.indiscernibles (fun b _ => (split && b).toNat) }

theorem magnitudes :
    unlimited (sized false) ∧ ¬ comparable (sized false) ∧
    comparable (sized true) ∧ ¬ InfiniteInKind (sized true) false ∧
    Necessary (sized true) false := by
  have laws (split) := sizeIff (sized split) (fun b _ => (split && b).toNat)
    (fun _ _ _ _ => Iff.rfl)
  have candidates (split) : rival (sized split) false true :=
    ⟨⟨rfl,fun _ eq => Eq.symm eq⟩,(Ne.symm Bool.false_ne_true),0,trivial,trivial⟩
  refine ⟨(laws false).2.mpr (by simp),fun cmp => ?_,
    (laws true).1.mpr ?_,fun free => ?_,?_⟩
  · obtain ⟨_,_,_,diff⟩ :=
      (laws false).1.mp cmp false true (⟨rfl,fun _ eq => Eq.symm eq⟩) (candidates false)
    exact diff rfl
  · intro x y _ h
    refine ⟨0,trivial,trivial,?_⟩
    have ne := h.2.1
    cases x <;> cases y <;> simp_all
  · exact (localIff _ _).mp free _ (candidates true) ⟨0,trivial,trivial,Nat.zero_lt_one⟩
  · exact (p7 _ (fun _ _ h => Eq.symm h) (enduring (sized true) (fun _ _ => trivial)).substances
      (⟨rfl,fun _ eq => Eq.symm eq⟩) ⟨true,trivial⟩).2

end Ethica.Proofs.I.LocalInfinityTests
