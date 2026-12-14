import Ethica.Proofs.Counting

namespace Ethica.Proofs.I

namespace ContentTests

theorem disjoint :
    ¬ Overlap Models.noGround 0 1 ∧ Models.noGround.common 0 1 := by
  refine ⟨p2 _ ⟨rfl,fun _ h => Eq.symm h⟩ ⟨rfl,fun _ h => Eq.symm h⟩ Nat.zero_ne_one ?_,
    trivial⟩
  rintro ⟨a,h,k⟩
  exact Nat.zero_ne_one (Eq.trans h (Eq.symm k))

theorem unequal :
    ¬ PartI.SameProfile Models.overlapping.has 0 1 ∧ Overlap Models.overlapping 0 1 := by
  refine ⟨fun eq => ((eq 0).mpr (by exact Nat.zero_ne_one.symm)) rfl,
    .inr 2,⟨0,.self _,?_⟩,⟨1,.self _,?_⟩⟩
  · exact (by decide : (0 : Nat) ≠ 2)
  · exact (by decide : (1 : Nat) ≠ 2)

def chain : Frame Nat Nat Bool :=
  { Models.islands with needs := fun x y => x = y+1 }

theorem indirect :
    ¬ chain.needs 2 0 ∧ ¬ PartI.Shares chain.has 2 0 ∧ Overlap chain 2 0 := by
  refine ⟨by change (2 : Nat) ≠ 0+1; decide,?_,.inl 0,Involves.via (y := 1) rfl (.via rfl (.self 0)),Involves.self 0⟩
  rintro ⟨a,h,k⟩
  exact (by decide : (2 : Nat) ≠ 0) (Eq.trans h (Eq.symm k))

end ContentTests

namespace CountingTests
open Counting

/-- The same visible attribute profile does not require the same causal status.
The first member supplies a contribution to each of the other nineteen. -/
def mixed : Frame Nat Nat Unit where
  inside _ y := y = 0
  needs _ y := y = 0
  cause y _ := y = 0
  common _ _ := True
  holds _ x := x < 20
  has _ _ := True
  limitedBy _ _ := False

def account := sourceAccount mixed 0 (fun _ x => x < 20) (fun _ => rfl)
  (fun _ _ => ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ (by decide : 0 < 20)) id⟩)

abbrev group (x : Nat) := x < 20

theorem census : Exactly 20 group := by
  refine ⟨⟨List.range 20,List.nodup_range,List.length_range,
    fun _ h => List.mem_range.mp h⟩,?_⟩
  rintro ⟨xs,nd,len,all⟩
  have le := nd.length_le_of_subset (l₂ := List.range 20)
    (fun x h => List.mem_range.mpr (all x h))
  rw [List.length_range,len] at le
  exact (by decide : ¬ 20 + 1 ≤ 20) le

theorem mixedTwenty :
    (A1 mixed ∧ A4 mixed ∧ A5 mixed) ∧
    (∀ x y, PartI.SameProfile mixed.has x y) ∧
    (∀ x, group x ↔ mixed.holds () x) ∧ Exactly 20 group ∧ NoExactPlural account group ∧
    (∃ x, group x ∧ Outside mixed account () x) ∧
    ¬ (∀ x, group x → Outside mixed account () x) ∧ ¬ Uniform account group := by
  have own : SelfGrounded mixed account 0 := by
    intro y
    simp
  have other : ¬ SelfGrounded mixed account 1 :=
    fun h => (h 0).mpr ⟨rfl,by decide⟩
  have neutral : NoExactPlural account group := fun n _ h =>
    other (((forcedExact account group n).mp h).2 1 (by decide))
  refine ⟨⟨?_,fun _ _ h => h,fun _ _ no => (no trivial).elim⟩,
    fun _ _ _ => Iff.rfl,fun _ => Iff.rfl,census,neutral,
    twenty account group () (fun _ h => h) census neutral,?_,
    fun un => other (un 0 1 (by decide) (by decide) own)⟩
  · intro x
    have s : Substance mixed 0 := ⟨rfl,fun _ h => h⟩
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ s)
    · exact Or.inr ⟨0,s,eq,rfl,rfl⟩
  · intro all
    obtain ⟨_,ne,cause,_⟩ := all 0 (by decide)
    exact ne cause

/-- All twenty actual individuals have input-free reasons. The remaining
candidate has no rule at all. Varying rosters can include that candidate. -/
def vacant := Models.bare (fun (_ : Nat) _ => True) (fun _ x => x < 20)

def vacantReasons : CausalAccount vacant where
  rule x req := x < 20 ∧ ∀ y, ¬ req y
  exerts _ _ _ := False
  produces _ _ rule y hy := (rule.2 y hy).elim
  external _ _ rule y hy := (rule.2 y hy).elim
  present _ _ _ h := h.elim
  covers _ _ h := ⟨fun _ => False,⟨h,fun _ => id⟩,fun _ => id⟩
  sufficient _ _ rule _ _ := rule.1

theorem absentCandidate :
    A1 vacant ∧ A4 vacant ∧ A5 vacant ∧
    Exactly 20 (Present vacant (fun _ => True) false) ∧
    NoExactPlural vacantReasons (fun _ => True) ∧
    (∀ x, vacant.holds false x → Substance vacant x ∧ SelfGrounded vacant vacantReasons x) ∧
    ¬ (∃ x, Outside vacant vacantReasons false x) := by
  have eq : Present vacant (fun _ => True) false = group :=
    funext fun _ => propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
  refine ⟨fun x => Or.inl (Models.sub _ _ x),fun _ _ h => Eq.symm h,
    fun _ _ no h => no (Eq.symm h),eq.symm ▸ census,?_,
    fun x h => ⟨Models.sub _ _ x,h,fun _ => id⟩,?_⟩
  · intro n _ h
    exact Nat.lt_irrefl 20 (((forcedExact vacantReasons _ n).mp h).2 20 trivial).1
  · rintro ⟨_,_,_,_,h⟩
    exact h

namespace Copies

abbrev Object := Nat × Bool

def bearer (x : Object) : Object := (x.1,true)

def frame : Frame Object Nat Unit where
  inside x s := bearer x = s
  needs x s := bearer x = s
  cause s x := bearer x = s
  common _ _ := True
  holds _ _ := True
  has x a := x.2 = true ∨ x.1 = a
  limitedBy _ _ := False

def reasons : CausalAccount frame where
  rule x req := ∀ y, req y ↔ bearer x = y ∧ y ≠ x
  exerts _ y x := bearer x = y ∧ y ≠ x
  produces _ _ rule y h := ((rule y).mp h).1
  external _ _ rule y h := ((rule y).mp h).2
  present _ _ _ _ := trivial
  covers _ x _ := ⟨fun y => bearer x = y ∧ y ≠ x,fun _ => Iff.rfl,fun _ h => h⟩
  sufficient _ _ _ _ _ := trivial

theorem sub (n) : Substance frame (n,true) := ⟨rfl,fun _ h => Eq.symm h⟩

theorem full {x} (sx : Substance frame x) (a) : frame.has x a :=
  Or.inl (congrArg Prod.snd sx.1).symm

theorem distinguish : Discernible frame := by
  rintro ⟨n,b⟩ ⟨m,c⟩ ne
  cases b <;> cases c
  · exact ⟨.feature n,Or.inr rfl,fun h => h.elim Bool.false_ne_true
      (fun eq => ne (by change m = n at eq; rw [eq]))⟩
  · exact ⟨.negate (.affection (m,false)),fun h => Bool.noConfusion (congrArg Prod.snd h.1),
      fun h => h ⟨rfl,by simp⟩⟩
  · exact ⟨.affection (n,false),⟨rfl,by simp⟩,fun h => Bool.noConfusion (congrArg Prod.snd h.1)⟩
  · exact ⟨.affection (n,false),⟨rfl,by simp⟩,fun h => ne h.1⟩

theorem arbitrarilyMany {s} (ss : Substance frame s) (n : Nat) :
    AtLeast n (ClassOf frame s) := by
  refine ⟨(List.range n).map (fun i => (i,true)),?_,by simp,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    simpa [List.Nodup] using (List.nodup_range (n := n))
  · intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨sub i,⟨(),trivial⟩,fun a => ⟨fun _ => full ss a,fun _ => full (sub i) a⟩⟩

theorem unlimited :
    Models.Laws frame ∧ Discernible frame ∧ AttributeUnity frame ∧ Pairwise frame ∧
    Abundant Nat ∧ (∀ s, Substance frame s → NoExactPlural reasons (ClassOf frame s)) ∧
    (∀ s, Substance frame s → ¬ NoForcedPlural reasons (ClassOf frame s)) ∧
    ¬ NoSharing frame ∧ ¬ ∃ g, Sole frame g := by
  have a4 : A4 frame := fun _ _ h => h
  have distinct : ((0,true) : Object) ≠ (1,true) := by decide
  refine ⟨⟨?_,a4,fun _ _ no => (no trivial).elim,fun _ => ⟨(),trivial⟩,
    fun _ sx => ⟨0,full sx 0⟩,fun _ _ sx sy _ => ⟨0,full sx 0,full sy 0⟩⟩,
    distinguish,fun _ _ sx sy _ a => ⟨fun _ => full sy a,fun _ => full sx a⟩,
    fun a b => ⟨_,sub 0,full (sub 0) a,full (sub 0) b⟩,Models.many,?_,?_,
    fun no => distinct (no _ _ (sub 0) (sub 1) ⟨0,Or.inl rfl,Or.inl rfl⟩),?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact Or.inr ⟨_,sub i,by simp,rfl,rfl⟩
    · exact Or.inl (sub i)
  · intro s ss n _ h
    exact ((classFixed reasons a4 s _).mp h).2 (arbitrarilyMany ss (n+1))
  · exact fun s ss no => no ((classFixed reasons a4 s _).mpr (arbitrarilyMany ss 2))
  · rintro ⟨_,_,only⟩
    exact distinct ((only _ (sub 0)).trans (only _ (sub 1)).symm)

end Copies
end CountingTests
end Ethica.Proofs.I
