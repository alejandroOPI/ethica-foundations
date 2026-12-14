import Ethica.Proofs.Principles

namespace Ethica.Proofs.I.LocalInfinity

open PartI.Reality

variable {X A W K : Type} (f : Frame X A W)

/-- I.D2 in the domain used by I.8. The second argument is a
candidate to limit the first. Sharing one attribute suffices here. -/
def rival (x y : X) :=
  Substance f y ∧ y ≠ x ∧ PartI.Shares f.has y x

def unlimited := ∀ x, Substance f x → InfiniteInKind f x

def comparable :=
  ∀ x y, Substance f x → rival f x y → f.limitedBy x y ∨ f.limitedBy y x

theorem reverse {x y : X} (sx : Substance f x) (h : rival f x y) : rival f y x := by
  obtain ⟨_,ne,a,hy,hx⟩ := h
  exact ⟨sx,Ne.symm ne,a,hx,hy⟩

theorem localIff (x : X) :
    InfiniteInKind f x ↔ ∀ y, rival f x y → ¬ f.limitedBy x y :=
  ⟨fun free y h limit => free ⟨y,h.1,h.2.1,h.2.2,limit⟩,
    fun none ⟨y,sy,ne,same,limit⟩ => none y ⟨sy,ne,same⟩ limit⟩

/-- I.5 splits into I.8's absence of limits and the availability
of a comparison. The latter does not follow from D2's restriction
on the kind of a limiter. -/
theorem noSharingIff : NoSharing f ↔ unlimited f ∧ comparable f := by
  constructor
  · intro unique
    have none (x y) (sx : Substance f x) (r : rival f x y) : False :=
      r.2.1 (unique _ _ r.1 sx r.2.2)
    exact ⟨fun x sx => (localIff f x).mpr fun y h => (none x y sx h).elim,
      fun x y sx h => (none x y sx h).elim⟩
  · rintro ⟨free,compare⟩ x y sx sy same
    apply Classical.byContradiction
    intro ne
    have h : rival f y x := ⟨sx,ne,same⟩
    exact (compare y x sy h).elim ((localIff f y).mp (free _ sy) x h)
      ((localIff f x).mp (free _ sx) y (reverse f sy h))

/-- Test the inference on a selection of substances, allowing
only members of that selection to act as limiters. -/
def within (p : X → Prop) :=
  ∀ x y, p x → p y → Substance f x → rival f x y → ¬ f.limitedBy x y

def uniqueWithin (p : X → Prop) :=
  ∀ x y, p x → p y → Substance f x → Substance f y → PartI.Shares f.has x y → x = y

/-- A single limited substance can make the global implication
vacuous. Requiring it to survive restriction to any family gives
an exact necessity result. A two-member family already tests it. -/
theorem recoveryIff :
    (∀ p, within f p → uniqueWithin f p) ↔ comparable f := by
  constructor
  · intro recover x y sx h
    apply Classical.byContradiction
    intro neither
    have pair : within f (fun z => z = x ∨ z = y) := by
      rintro u v (rfl|rfl) (rfl|rfl) _ r edge
      · exact r.2.1 rfl
      · exact neither (Or.inl edge)
      · exact neither (Or.inr edge)
      · exact r.2.1 rfl
    exact h.2.1 (recover _ pair y x (Or.inr rfl) (Or.inl rfl) h.1 sx h.2.2)
  · intro compare p none x y px py sx sy same
    apply Classical.byContradiction
    intro ne
    have h : rival f y x := ⟨sx,ne,same⟩
    exact (compare y x sy h).elim (none y x py px sy h)
      (none x y px py sx (reverse f sy h))

/-- D2's larger body suggests strict extension. The extent may
record spatial regions, conceptual features or a different family
of tests. Only the direction from limitation to enlargement is
needed for a maximal substance. Incomparable rivals are allowed. -/
def maximal (extent : X → K → Prop) (x : X) :=
  ∀ y, rival f x y → ¬ Enriches (extent x) (extent y)

theorem fromMaximal (extent : X → K → Prop) {x : X}
    (larger : ∀ y, rival f x y → f.limitedBy x y → Enriches (extent x) (extent y))
    (top : maximal f extent x) : InfiniteInKind f x :=
  (localIff f x).mpr fun y h edge => top y h (larger y h edge)

theorem maximalIff (extent : X → K → Prop) (x : X)
    (law : ∀ y, rival f x y → (f.limitedBy x y ↔ Enriches (extent x) (extent y))) :
    InfiniteInKind f x ↔ maximal f extent x :=
  ⟨fun inf y h gain => (localIff f x).mp inf y h ((law y h).mpr gain),
    fromMaximal f extent (fun y h => (law y h).mp)⟩

/-- If a larger extent would disclose a new attribute, agreement
on attributes excludes a limit even when modifications distinguish
two bearers. I.7 supplies the separate necessity clause of I.8. -/
theorem fromPerception (a4 : A4 f) (r : Reasons f) (unity : AttributeUnity f)
    (extent : X → K → Prop) (see : A → K → Prop)
    (perceive : Perceives f extent see) (distinct : Distinctive see)
    {x : X} (sx : Substance f x) (actual : ∃ w, f.holds w x)
    (larger : ∀ y, rival f x y → f.limitedBy x y → Enriches (extent x) (extent y)) :
    Necessary f x ∧ InfiniteInKind f x := by
  refine ⟨(p7 f a4 r.substances sx actual).2,fromMaximal f extent larger ?_⟩
  intro y h gain
  obtain ⟨_,a,extra,absent⟩ := p9 f extent see perceive distinct gain
  exact absent ((unity y x h.1 sx h.2.2 a).mp extra)

def included (u v : K → Prop) := ∀ k, u k → v k

/-- Even a mode may be proposed as a limiter. If the extent of a
dependent thing lies within that of its conceptual requirements,
a strict extension by a mode would extend to its bearer. -/
theorem throughBearer (a4 : A4 f) (r : Reasons f) (extent : X → K → Prop)
    (contained : ∀ y z, f.needs y z → included (extent y) (extent z))
    {x : X} (sx : Substance f x) (actual : ∃ w, f.holds w x)
    (larger : ∀ y a, f.has x a → UnderAttribute f y a →
      f.limitedBy x y → Enriches (extent x) (extent y))
    (top : maximal f extent x) :
    Necessary f x ∧ InfiniteInKind f x ∧ NoIndependentLimit f x := by
  have subset (y z) (path : Involves f y z) : included (extent y) (extent z) := by
    induction path with
    | self => exact fun _ => id
    | via step _ ih => exact fun k h => ih k (contained _ _ step k h)
  have free : NoIndependentLimit f x := by
    rintro ⟨y,a,_,hx,under,edge,apart⟩
    obtain ⟨inc,k,extra,missing⟩ := larger _ _ hx under edge
    obtain ⟨z,path,sz,hz⟩ := under
    exact top z ⟨sz,fun eq => apart (eq ▸ path),a,hz,hx⟩
      ⟨fun i h => subset _ _ path i (inc i h),k,subset _ _ path k extra,missing⟩
  exact ⟨(p7 f a4 r.substances sx actual).2,independentSuffices f free,free⟩

private theorem proper {u v : K → Prop} (all : included u v)
    (different : ¬ ∀ k, u k ↔ v k) : Enriches u v := by
  refine ⟨all,Classical.byContradiction fun no => different ?_⟩
  exact fun k => ⟨all k,fun h => Classical.byContradiction fun missing => no ⟨k,h,missing⟩⟩

/-- Attribute profiles can be used as extents under a separate
reading of "larger". I.4 and fixed modes remove ties. Inclusion
need only be total among substances sharing an attribute. -/
theorem fromNested (disc : Discernible f) (fixed : FixedModes f)
    (nested : ∀ x y, Substance f x → rival f x y →
      included (f.has x) (f.has y) ∨ included (f.has y) (f.has x))
    (bounds : ∀ x y, Substance f x → rival f x y →
      Enriches (f.has x) (f.has y) → f.limitedBy x y) : comparable f := by
  have apart (x y) (sx : Substance f x) (h : rival f x y) :
      ¬ PartI.SameProfile f.has x y :=
    fun same => p4 f disc.substances x y sx h.1 (Ne.symm h.2.1) ⟨same,fixed _ _ sx h.1 same⟩
  intro x y sx h
  have rev := reverse f sx h
  rcases nested x y sx h with xy|yx
  · exact Or.inl (bounds x y sx h (proper xy (apart x y sx h)))
  · exact Or.inr (bounds y x h.1 rev (proper yx (apart y x h.1 rev)))

/-- Alternatively compare magnitude under just one shared
attribute. Neither equal magnitudes nor measurements under
different attributes suffice to limit a thing on this reading. -/
def greater (size : X → A → Nat) (x y : X) :=
  ∃ a, f.has x a ∧ f.has y a ∧ size x a < size y a

def separates (size : X → A → Nat) :=
  ∀ x y, Substance f x → rival f x y → ∃ a, f.has x a ∧ f.has y a ∧ size x a ≠ size y a

theorem sizeComparison (size : X → A → Nat)
    (bounds : ∀ x y, Substance f x → rival f x y → greater f size x y → f.limitedBy x y)
    (different : separates f size) : comparable f := by
  intro x y sx h
  obtain ⟨a,hx,hy,ne⟩ := different x y sx h
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact Or.inl (bounds x y sx h ⟨a,hx,hy,lt⟩)
  · exact Or.inr (bounds y x h.1 (reverse f sx h) ⟨a,hy,hx,gt⟩)

theorem sizeIff (size : X → A → Nat)
    (law : ∀ x y, Substance f x → rival f x y → (f.limitedBy x y ↔ greater f size x y)) :
    (comparable f ↔ separates f size) ∧
    (unlimited f ↔ ∀ x y, Substance f x → rival f x y →
      ∀ a, f.has x a → f.has y a → size x a = size y a) := by
  refine ⟨⟨?_,sizeComparison f size (fun x y sx h => (law x y sx h).mpr)⟩,?_⟩
  · intro cmp x y sx h
    rcases cmp x y sx h with xy|yx
    · obtain ⟨a,hx,hy,lt⟩ := (law x y sx h).mp xy
      exact ⟨a,hx,hy,Nat.ne_of_lt lt⟩
    · obtain ⟨a,hy,hx,lt⟩ := (law y x h.1 (reverse f sx h)).mp yx
      exact ⟨a,hx,hy,Ne.symm (Nat.ne_of_lt lt)⟩
  · constructor
    · intro free x y sx h a hx hy
      have rev := reverse f sx h
      exact Nat.le_antisymm
        (Nat.le_of_not_gt fun gt => (localIff f y).mp (free y h.1) x rev
          ((law y x h.1 rev).mpr ⟨a,hy,hx,gt⟩))
        (Nat.le_of_not_gt fun lt => (localIff f x).mp (free x sx) y h
          ((law x y sx h).mpr ⟨a,hx,hy,lt⟩))
    · intro same x sx
      apply (localIff f x).mpr
      intro y h edge
      obtain ⟨a,hx,hy,lt⟩ := (law x y sx h).mp edge
      exact (Nat.ne_of_lt lt) (same _ _ sx h _ hx hy)

end Ethica.Proofs.I.LocalInfinity
