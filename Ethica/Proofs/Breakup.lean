import Ethica.Proofs.Nature
import Ethica.Proofs.FiniteParts

namespace Ethica.Proofs.I.Breakup

open FiniteParts

variable {X A W K : Type} {f : Frame X A W} {s : X} {parts : X → Prop}
  {r : Regions f K}

/-- Checking immediate dependencies for some piece has the same
force as finding a piece whose entire conceptual ancestry stays in
the family. A1 lets us change witnesses to its substantial bearer. -/
theorem pathsIff (a1 : A1 f) :
    FromPieces f parts ↔ ∃ x, parts x ∧ ∀ y, Involves f x y → parts y := by
  constructor
  · intro enough
    obtain ⟨x,member,sub⟩ := (fromPiecesIff f a1 parts).mp enough
    exact ⟨x,member,fun y path => (involvesSelf f sub path).symm ▸ member⟩
  · rintro ⟨x,member,all⟩
    exact ⟨x,member,fun y edge => all y (.via edge (.self _))⟩

/-- In an exact partition there is no need to stipulate how the
pieces and whole are connected. A point occupied by a piece
exhibits an attribute common to their conceptual contents. -/
theorem connected (d : Partition r s parts) (x : X) (member : parts x) :
    x ≠ s ∧ Overlap f x s := by
  obtain ⟨a,has⟩ := d.occupied x member
  have ne : x ≠ s := by
    obtain ⟨_,⟨b,k⟩,here,no⟩ := d.properPart member
    exact fun eq => no (eq.symm ▸ here)
  exact ⟨ne,.inr a,⟨x,.self _,has⟩,⟨s,.self _,d.inherited member a has⟩⟩

/-- A partition of the regions of an existing substance can
account for every point, yet each piece must still refer outside
the partition. This route needs no size comparison from D2. -/
theorem outside (a1 : A1 f) (a4 : A4 f) (reason : SubstanceReasons f)
    (disc : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fixed : FixedModes f)
    (whole : Substance f s) (actual : ∃ w, f.holds w s)
    (d : Partition r s parts) {w : W} (here : ∀ x, parts x → f.holds w x) :
    f.holds w s ∧ ¬ FromPieces f parts ∧
    ∀ x, parts x → ∃ t, ¬ parts t ∧ ModeOf f x t := by
  obtain ⟨x,_,member,_⟩ := d.many
  obtain ⟨a,has⟩ := d.occupied x member
  have cut : Pieces f s parts w :=
    ⟨d.many,fun y hy => ⟨(connected d y hy).1,here y hy⟩⟩
  have link (y) (hy : parts y) : LinkedPart f s a y :=
    Or.inr (Or.inr (connected d y hy).2)
  have live := (p7 f a4 reason whole actual).2 w
  have no : ¬ FromPieces f parts := fun inside =>
    p12 f a1 a4 reason disc unity fixed whole actual a (d.inherited member a has)
      ⟨parts,w,cut,link,fun _ => inside⟩
  have away (t) (st : Substance f t) : ¬ parts t :=
    fun ht => no ((fromPiecesIff f a1 parts).mpr ⟨t,ht,st⟩)
  refine ⟨live,no,?_⟩
  intro y hy
  obtain ⟨t,mode⟩ := (a1 y).resolve_left fun sy => away y sy hy
  exact ⟨t,away _ mode.1,mode⟩

/-- If a proper piece is known under the very attribute at
issue, I.5 already forces a conceptual path back to the whole.
No judgment about the finitude of the piece is required. -/
theorem returns (disc : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fixed : FixedModes f)
    (whole : Substance f s) {a : A} (attr : f.has s a)
    (through : ∀ x, parts x → UnderAttribute f x a) :
    ∀ x, parts x → Involves f x s :=
  fun x member => (underIff f disc unity fixed whole attr x).mp (through x member)

/-- I.13 rules out an exhaustive division without selecting
an attribute or requiring any link from piece to whole. -/
theorem divineCut (h : Ground f) :
    (∃ g, Divine f g) ∧ ∀ g, Divine f g →
      ¬ ∃ p w, Pieces f g p w ∧ Exhausts f g p w := by
  obtain ⟨r⟩ := h.reasons
  obtain ⟨existsGod,all⟩ := p13 f h.classification h.cognition h.existing r
    h.distinction h.unity h.fixed h.abundant h.joint h.endowed
  exact ⟨existsGod,fun g god ⟨_,_,cut,loss⟩ => ((all g god).2 _ _ cut).2.2 loss⟩

/-- I.13 corollary, including substance considered under
extension. Identify the subject directly by I.5, before I.14. -/
theorem corollary (h : Ground f) (sub : Substance f s) :
    ¬ ∃ p w, Pieces f s p w ∧ Exhausts f s p w := by
  obtain ⟨⟨g,god⟩,no⟩ := divineCut h
  obtain ⟨a,has⟩ := h.endowed s sub
  have eq := p5 f h.distinction h.unity h.fixed sub god.1 ⟨a,has,god.2.1 a⟩
  exact eq.symm ▸ no g god

end Ethica.Proofs.I.Breakup
