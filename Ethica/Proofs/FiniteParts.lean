import Ethica.Proofs.Foundations

namespace Ethica.Proofs.I.FiniteParts

open PartI.Reality

variable {X A W K : Type} {f : Frame X A W}

/-- Describe a thing under each attribute by the regions it occupies
there. A point in one aspect need not correspond to a point in another.
An absent attribute is represented by the empty region. -/
structure Regions (f : Frame X A W) (K : Type) where
  atPoint : X → A → K → Prop
  expresses : ∀ x a, f.has x a ↔ ∃ k, atPoint x a k

variable (r : Regions f K)

/-- Strict loss somewhere, including the possible loss of a whole
attribute. This is ordinary proper inclusion of the aggregate extent. -/
def proper (x s : X) :=
  Enriches (fun u : A × K => r.atPoint x u.1 u.2)
    (fun u : A × K => r.atPoint s u.1 u.2)

/-- A strictly larger extent *within* a retained aspect. -/
def smaller (x s : X) :=
  ∃ a, f.has x a ∧ Enriches (r.atPoint x a) (r.atPoint s a)

/-- A reading of D2's example of a larger body. It is an extra
principle to take strict inclusion under even one shared aspect
as sufficient for possible limitation. -/
def largerLimits :=
  ∀ x y, Substance f x → Substance f y → smaller r x y → f.limitedBy x y

theorem finite {x s : X} (bounds : largerLimits r) (sx : Substance f x)
    (whole : Substance f s) (less : smaller r x s) : ¬ InfiniteInKind f x := by
  have edge := bounds x s sx whole less
  obtain ⟨a,hx,_,k,more,absent⟩ := less
  exact fun free => free ⟨s,whole,fun eq => absent (eq ▸ more),
    ⟨a,(r.expresses _ _).mpr ⟨k,more⟩,hx⟩,edge⟩

/-- Retention of every attribute suffices. It is stronger than
retaining one aspect in which something has been lost. -/
theorem retains {x s : X} (part : proper r x s)
    (kept : ∀ a, f.has s a → f.has x a) : smaller r x s := by
  obtain ⟨inside,⟨a,k⟩,point,gap⟩ := part
  exact ⟨a,kept a ((r.expresses s a).mpr ⟨k,point⟩),fun i => inside (a,i),k,point,gap⟩

/-- No equality of sizes or prior difference from the whole is
postulated. The parts cover it exactly without sharing points. -/
structure Partition (r : Regions f K) (s : X) (p : X → Prop) : Prop where
  many : ∃ x y, p x ∧ p y ∧ x ≠ y
  occupied : ∀ x, p x → ∃ a, f.has x a
  cover : ∀ a k, r.atPoint s a k ↔ ∃ x, p x ∧ r.atPoint x a k
  disjoint : ∀ x y, p x → p y → ∀ a k, r.atPoint x a k → r.atPoint y a k → x = y

namespace Partition

variable {r} {s x : X} {p : X → Prop} (d : Partition r s p)
include d

theorem inside (hx : p x) (a : A) (k : K) :
    r.atPoint x a k → r.atPoint s a k :=
  fun h => (d.cover a k).mpr ⟨x,hx,h⟩

theorem inherited (hx : p x) (a : A) (has : f.has x a) : f.has s a := by
  obtain ⟨k,point⟩ := (r.expresses _ _).mp has
  exact (r.expresses _ _).mpr ⟨k,d.inside hx a k point⟩

theorem other (x : X) : ∃ y, p y ∧ y ≠ x := by
  obtain ⟨y,z,hy,hz,ne⟩ := d.many
  by_cases eq : y = x
  · exact ⟨z,hz,fun equal => ne (eq.trans equal.symm)⟩
  · exact ⟨y,hy,eq⟩

theorem properPart (hx : p x) : proper r x s := by
  obtain ⟨y,hy,ne⟩ := d.other x
  obtain ⟨a,has⟩ := d.occupied y hy
  obtain ⟨k,point⟩ := (r.expresses _ _).mp has
  exact ⟨fun u => d.inside hx u.1 u.2,(a,k),d.inside hy a k point,
    fun h => ne (d.disjoint _ _ hy hx a k point h)⟩

/-- The gap in the scholium. The whole extends this part in a
retained aspect exactly when another piece occupies that aspect.
Loss of a complete attribute need not provide any such witness. -/
theorem smallerIff (hx : p x) :
    smaller r x s ↔ ∃ y, p y ∧ y ≠ x ∧ PartI.Shares f.has x y := by
  constructor
  · rintro ⟨a,has,_,k,there,absent⟩
    obtain ⟨y,hy,point⟩ := (d.cover a k).mp there
    exact ⟨y,hy,fun eq => absent (eq ▸ point),a,has,(r.expresses _ _).mpr ⟨k,point⟩⟩
  · rintro ⟨y,hy,ne,a,has,other⟩
    obtain ⟨k,point⟩ := (r.expresses _ _).mp other
    exact ⟨a,has,d.inside hx a,k,d.inside hy a k point,
      fun h => ne (d.disjoint _ _ hy hx a k point h)⟩

/-- Without I.5 or attribute unity, I.8 for the parts already
forces each attribute to go in its entirety to one part. -/
theorem entire (whole : Substance f s) (bounds : largerLimits r)
    (sub : ∀ x, p x → Substance f x) (free : ∀ x, p x → InfiniteInKind f x)
    (hx : p x) (a : A) (has : f.has x a) :
    ∀ k, r.atPoint x a k ↔ r.atPoint s a k := by
  intro k
  refine ⟨d.inside hx a k,fun point => Classical.byContradiction fun gap => ?_⟩
  exact finite r bounds (sub x hx) whole ⟨a,has,d.inside hx a,k,point,gap⟩ (free x hx)

/-- It suffices that a single pair shares a single aspect. -/
theorem impossible (whole : Substance f s) (bounds : largerLimits r)
    (sub : ∀ x, p x → Substance f x) (free : ∀ x, p x → InfiniteInKind f x)
    (split : ∃ x y, p x ∧ p y ∧ y ≠ x ∧ PartI.Shares f.has x y) : False := by
  obtain ⟨x,y,hx,hy,ne,share⟩ := split
  exact finite r bounds (sub x hx) whole ((d.smallerIff hx).mpr ⟨y,hy,ne,share⟩)
    (free x hx)

/-- Attribute unity suffices to put the omitted point in an
aspect of the part. No identity inference from I.5 is used here. -/
theorem eachFinite (whole : Substance f s) (bounds : largerLimits r)
    (unity : AttributeUnity f) (hx : p x) (sx : Substance f x) : ¬ InfiniteInKind f x := by
  obtain ⟨a,has⟩ := d.occupied x hx
  have same := unity s x whole sx ⟨a,d.inherited hx a has,has⟩
  exact finite r bounds sx whole (retains r (d.properPart hx) (fun b => (same b).mp))

end Partition

/-- I.13 scholium, hence also the absolutely infinite case. This
reading of division requires possible substantial pieces. I.8 must
apply to a piece, not merely to the alleged whole. -/
theorem scholium (a4 : A4 f) (reason : Reasons f)
    (disc : Discernible f) (unity : AttributeUnity f) (fixed : FixedModes f)
    (bounds : largerLimits r) {s : X} (whole : Substance f s) :
    ¬ ∃ p, Partition r s p ∧ ∀ x, p x → Substance f x ∧ ∃ w, f.holds w x := by
  rintro ⟨p,d,parts⟩
  obtain ⟨x,_,hx,_⟩ := d.many
  obtain ⟨sx,here⟩ := parts x hx
  exact d.eachFinite whole bounds unity hx sx (p8 f a4 reason.substances disc.substances unity fixed sx here).2.1

end Ethica.Proofs.I.FiniteParts
