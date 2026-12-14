import Ethica.Proofs.FormOfIdea

namespace Ethica.Proofs.II.ModeIdentity
open I PartII
variable {X A W : Type} {f : Frame X A W}

/-- A companion to Ideas in which the carrier consists of individuals.
The attribute under which one considers a
mode need not be unique. No fixed point of the idea map is required. -/
structure Reading (f : Frame X A W) where
  thought : A
  extension : A
  distinct : thought ≠ extension
  idea : X → X
  object : X → X
  faithful : ∀ x, object (idea x) = x
  aspect : X → A → Prop
  thinking : ∀ x, aspect (idea x) thought

def named (i : Ideas f) : Reading f where
  thought := i.thought
  extension := i.extension
  distinct := i.distinct
  idea := i.idea
  object := i.object
  faithful := i.faithful
  aspect x a := i.aspect x = a
  thinking := i.thinking

def order (r : Reading f) (x y : X) := f.needs (r.object y) (r.object x)

def Parallel (r : Reading f) :=
  ∀ x y, Path f.cause x y ↔ Path (order r) (r.idea x) (r.idea y)

theorem namedCost (i : Ideas f) (a4 : A4 f) :
    Parallel (named i) ↔ FiniteAnalysis f (fun _ => True) :=
  parallelCost a4 i

/-- No comparison of causal orders is involved in the exclusion.
One-valuedness at this very individual is enough. -/
theorem single (r : Reading f) {x} (ext : r.aspect x r.extension)
    (one : ∀ a b, r.aspect x a → r.aspect x b → a = b) : r.idea x ≠ x := by
  intro eq
  exact r.distinct (one _ _ (eq ▸ r.thinking x) ext)

theorem distinctNames (i : Ideas f) {x} (ext : i.aspect x = i.extension) :
    i.idea x ≠ x :=
  single (named i) ext (fun _ _ a b => a.symm.trans b)

/-- The parallelism of represented contents has the same cost
even when an extended individual can be its own idea. -/
theorem cost (a4 : A4 f) (r : Reading f) : Parallel r ↔ CausalReading f := by
  constructor
  · intro yes x y need
    exact (yes x y).mpr (.edge (by simp only [order,r.faithful,need]))
  intro back x y
  refine ⟨p7Contents a4 r.faithful,fun path => ?_⟩
  have recover {a b} (h : Path (order r) a b) : Path f.cause (r.object a) (r.object b) := by
    induction h with
    | edge e => exact back _ _ e
    | step e _ ih => exact joinPath (back _ _ e) ih
  simpa only [r.faithful] using recover path

/-- Distinct things can share a duration. If a repertoire distinguishes
all the individuals in the comparison, preservation of its tests does
force literal identity. -/
theorem identify (r : Reading f) {J : Type} (test : J → X → Prop) {x}
    (same : ∀ j, test j x ↔ test j (r.idea x))
    (separate : ∀ u v, (∀ j, test j u ↔ test j v) → u = v) :
    r.idea x = x ∧ r.idea (r.idea x) = x ∧ r.object x = x := by
  have eq := (separate _ _ same).symm
  exact ⟨eq,(congrArg r.idea eq).trans eq,by simpa only [eq] using r.faithful x⟩

/-- A relation on unqualified individuals cannot both record
this causal connection and forbid every crossing of attributes. -/
theorem conflict (r : Reading f) {x y} (body : r.aspect x r.extension)
    (same : r.idea y = y) (edge : f.cause x y) :
    ¬ (∀ u v, r.aspect u r.extension → r.aspect v r.thought → ¬ f.cause u v) :=
  fun forbid => forbid x y body (same ▸ r.thinking y) edge

end Ethica.Proofs.II.ModeIdentity
