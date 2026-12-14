import Ethica.Proofs.Foundations

namespace Ethica.Proofs.I.PossibleLimits

variable {X A W : Type} (f : Frame X A W)

/-- A world specifies a boundary condition. For an actual limit the
two bearers must also be present there. Vary only the interpretation
of limitedBy, leaving the substances and their attributes unchanged. -/
def now (edge : W → X → X → Prop) (w : W) : Frame X A W :=
  { f with limitedBy x y := f.holds w x ∧ f.holds w y ∧ edge w x y }

/-- The modal reading of D2: there is a joint witness. -/
def somewhere (edge : W → X → X → Prop) : Frame X A W :=
  { f with limitedBy x y := ∃ w, (now f edge w).limitedBy x y }

/-- Weaker on its face: there is a possible bearer for the other
side and a possible boundary condition, with independent witnesses.
The subject's presence somewhere will be supplied separately. -/
def separately (edge : W → X → X → Prop) : Frame X A W :=
  { f with limitedBy x y := (∃ w, f.holds w y) ∧ ∃ w, edge w x y }

def limiter (s y : X) :=
  Substance f y ∧ y ≠ s ∧ PartI.Shares f.has y s ∧ f.limitedBy s y

variable (edge : W → X → X → Prop)

/-- An absence of possible limits is stronger than an absence here.
This equivalence does not need a principle of sufficient reason. -/
theorem allWorlds (s : X) :
    InfiniteInKind (somewhere f edge) s ↔ ∀ w, InfiniteInKind (now f edge w) s := by
  constructor
  · rintro inf w ⟨y,sy,ne,shared,bound⟩
    exact inf ⟨y,sy,ne,shared,w,bound⟩
  · rintro all ⟨y,sy,ne,shared,w,bound⟩
    exact all w ⟨y,sy,ne,shared,bound⟩

variable {s y : X}

/-- The two invocations of I.7 in the demonstration. No assumption
that every named thing occurs, and no use of uniqueness. -/
theorem coPresent (a4 : A4 f) (r : Reasons f) (sub : Substance f s)
    (actual : ∃ w, f.holds w s) (other : Substance f y) (possible : ∃ w, f.holds w y) :
    ∀ w, f.holds w s ∧ f.holds w y :=
  fun w => ⟨(p7 f a4 r.substances sub actual).2 w,(p7 f a4 r.substances other possible).2 w⟩

/-- With both substances present somewhere, the only remaining
variation in actual limitation is variation of the boundary itself. -/
theorem boundaryAt (a4 : A4 f) (r : Reasons f) (sub : Substance f s)
    (actual : ∃ w, f.holds w s) (other : Substance f y) (possible : ∃ w, f.holds w y)
    (w : W) : (now f edge w).limitedBy s y ↔ edge w s y := by
  obtain ⟨here,there⟩ := coPresent f a4 r sub actual other possible w
  exact ⟨fun h => h.2.2,fun h => ⟨here,there,h⟩⟩

theorem jointIff (a4 : A4 f) (r : Reasons f) (sub : Substance f s)
    (actual : ∃ w, f.holds w s) (y : X) :
    limiter (somewhere f edge) s y ↔ limiter (separately f edge) s y := by
  constructor
  · rintro ⟨sy,ne,share,w,_,hy,bound⟩
    exact ⟨sy,ne,share,⟨w,hy⟩,w,bound⟩
  · rintro ⟨sy,ne,share,possible,w,bound⟩
    exact ⟨sy,ne,share,w,(boundaryAt f edge a4 r sub actual sy possible w).mpr bound⟩

/-- For this very pair, transport from possible limitation to a limit
here costs exactly the corresponding transport of the boundary. -/
theorem transportIff (a4 : A4 f) (r : Reasons f) (sub : Substance f s)
    (actual : ∃ w, f.holds w s) (other : Substance f y) (possible : ∃ w, f.holds w y)
    (w : W) :
    ((somewhere f edge).limitedBy s y → (now f edge w).limitedBy s y) ↔
      ((∃ v, edge v s y) → edge w s y) := by
  have atWorld := boundaryAt f edge a4 r sub actual other possible
  constructor
  · rintro move ⟨v,bound⟩
    exact (atWorld w).mp (move ⟨v,(atWorld v).mpr bound⟩)
  · rintro move ⟨v,bound⟩
    exact (atWorld w).mpr (move ⟨v,(atWorld v).mp bound⟩)

/-- If boundary conditions persist to this world, testing here is
enough for modal infinity. Only substantial candidates matter. -/
theorem persistentIff (a4 : A4 f) (r : Reasons f) (sub : Substance f s)
    (actual : ∃ v, f.holds v s) (w : W)
    (persist : ∀ y, Substance f y → y ≠ s → PartI.Shares f.has y s →
      (∃ v, edge v s y) → edge w s y) :
    InfiniteInKind (somewhere f edge) s ↔ InfiniteInKind (now f edge w) s := by
  refine ⟨fun inf => (allWorlds f edge s).mp inf w,?_⟩
  rintro here ⟨y,sy,ne,share,v,bound⟩
  have possible : ∃ u, f.holds u y := ⟨v,bound.2.1⟩
  have move := (transportIff f edge a4 r sub actual sy possible w).mpr (persist y sy ne share)
  exact here ⟨y,sy,ne,share,move ⟨v,bound⟩⟩

/-- A local form of I.5 compares only substances present together
at a designated world. -/
def uniqueAt (w : W) := ∀ x y, Substance f x → Substance f y →
  f.holds w x → f.holds w y → PartI.Shares f.has x y → x = y

theorem localOfP5 (separate : Discernible f) (unity : AttributeUnity f)
    (fixed : FixedModes f) (w : W) : uniqueAt f w :=
  fun _ _ sx sy _ _ => p5 f separate.substances unity fixed sx sy

/-- A reading of I.8 that actually needs the second application of
I.7. Uniqueness at one world suffices. The boundary need not obtain
there, but the would-be limiter must have a possible bearer. -/
theorem fromOneWorld (a4 : A4 f) (r : Reasons f) {w : W} (one : uniqueAt f w)
    (sub : Substance f s) (actual : ∃ v, f.holds v s)
    (bearer : ∀ y, limiter f s y → ∃ v, f.holds v y) :
    Necessary f s ∧ InfiniteInKind f s := by
  refine ⟨(p7 f a4 r.substances sub actual).2,?_⟩
  rintro ⟨y,sy,ne,share,bound⟩
  obtain ⟨here,there⟩ := coPresent f a4 r sub actual sy (bearer y ⟨sy,ne,share,bound⟩) w
  exact ne (one y s sy sub there here share)

/-- For a joint witness, the bearer premise is automatic. -/
theorem modalInfinity (a4 : A4 f) (r : Reasons f) {w : W} (one : uniqueAt f w)
    (sub : Substance f s) (actual : ∃ v, f.holds v s) :
    Necessary f s ∧ InfiniteInKind (somewhere f edge) s := by
  apply fromOneWorld (somewhere f edge) a4
    ⟨r.inner,r.explain,r.absence⟩ (w := w) one sub actual
  rintro y ⟨_,_,_,v,_,present,_⟩
  exact ⟨v,present⟩

end Ethica.Proofs.I.PossibleLimits
