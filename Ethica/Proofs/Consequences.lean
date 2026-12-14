import Ethica.Proofs.Conatus

namespace Ethica.Proofs.III

open PartII

variable {X A W S O V K : Type} {f : I.Frame X A W} {i : II.Ideas f}

/-- Each contributing idea supplies its content. Holding a contribution
out of a test is different from giving it a particular value. A result
is described by its answers to the questions indexed by K. -/
structure Response (f : I.Frame X A W) (S V K : Type) where
  input : X → S → V
  answer : (X → V → Prop) → X → K → Prop
  localInputs : ∀ u v y, (∀ z, f.cause z y → u z = v z) → answer u y = answer v y

namespace Response

variable (r : Response f S V K)

def probe : I.Probe X (S × K) :=
  fun group y test =>
    r.answer (fun z v => group z ∧ r.input z test.1 = v) y test.2

theorem localProbe : I.LocalProbe f r.probe := by
  intro u v y agree k
  apply iff_of_eq
  unfold probe
  apply congrFun
  apply r.localInputs
  intro z cause
  funext a
  exact propext (and_congr (agree z cause) Iff.rfl)

/-- What follows from just this contribution, as in the test of
a single contributor against silence in I.36 (observations). -/
def alone (x y : X) (v : V) : K → Prop :=
  r.answer (fun z w => z = x ∧ v = w) y

def effect (x y : X) (s : S) := r.alone x y (r.input x s)

theorem singleton (x y : X) (s : S) (k : K) :
    r.probe (· = x) y (s,k) ↔ r.effect x y s k := by
  apply iff_of_eq
  unfold probe effect alone
  apply congrFun
  apply r.localInputs
  intro z _
  funext w
  apply propext
  constructor <;> rintro ⟨rfl,eq⟩ <;> exact ⟨rfl,eq⟩

def produces (x y : X) := I.DifferentOutput r.probe x y

/-- The extra semantic reading of I.A4. A full account of this
effect must give access to the content of its required idea. -/
def reveals (x y : X) := Determines (r.effect x y) (r.input x)

def readsNeeds (x : X) :=
  ∀ y, r.produces x y → f.needs y x → r.reveals x y

/-- III.D1–2 applied to a particular consequence. The variation
from silence establishes contribution independently of sufficiency. -/
def acts (view : S → O) (x y : X) :=
  r.produces x y ∧ ∃ law : O → K → Prop, ∀ s, law (view s) = r.effect x y s

def suffers (view : S → O) (x y : X) :=
  r.produces x y ∧ ∃ s t, view s = view t ∧ r.effect x y s ≠ r.effect x y t

theorem exclusive {view : S → O} {x y : X} :
    r.acts view x y → ¬ r.suffers view x y := by
  rintro ⟨_,law,works⟩ ⟨_,s,t,same,diff⟩
  exact diff ((works s).symm.trans ((congrArg law same).trans (works t)))

/-- D1 in negative form. Once production is established, failure of
every rule through the subject alone is equivalent to a conflicting pair.
The candidate rule uses the union of all compatible answers. -/
theorem partialIff (view : S → O) {x y : X} (hit : r.produces x y) :
    r.suffers view x y ↔ ¬ r.acts view x y := by
  refine ⟨fun loss act => r.exclusive act loss, fun no => ?_⟩
  apply Classical.byContradiction
  intro none
  have unique (s t) (same : view s = view t) : r.effect x y s = r.effect x y t :=
    Classical.byContradiction fun diff => none ⟨hit,s,t,same,diff⟩
  apply no
  refine ⟨hit,fun o k => ∃ t, view t = o ∧ r.effect x y t k,fun s => ?_⟩
  funext k
  exact propext ⟨fun ⟨t,eq,yes⟩ => Eq.mp (congrFun (unique t s eq) k) yes,
    fun yes => ⟨s,rfl,yes⟩⟩

theorem action (j : II.Judgment S O V) {x y : X}
    (content : j.reality = r.input x) (made : r.produces x y) (clear : II.Adequate j) :
    r.acts j.signal x y := by
  refine ⟨made, r.alone x y ∘ j.interpret, fun s => ?_⟩
  exact congrArg (r.alone x y) ((II.supportedTruth j clear s).trans (congrFun content s))

theorem passion (j : II.Judgment S O V) {x y : X}
    (content : j.reality = r.input x) (made : r.produces x y)
    (recover : r.reveals x y) (unclear : ¬ II.Adequate j) :
    r.suffers j.signal x y := by
  obtain ⟨s,t,same,diff⟩ := (fromReport j).2 unclear
  rw [content] at diff
  exact ⟨made,s,t,same,fun eq => diff (recover s t eq)⟩

/-- Jointly recorded contributions from outside the subject must
differ somewhere when an actual effect escapes the subject's rule. -/
theorem outside {B : Type} (owner : X) (env : S → X → B)
    (j : II.Judgment S O V) {x y : X} (content : j.reality = r.input x)
    (joint : ∀ s t, j.signal s = j.signal t → (∀ z, z ≠ owner → env s z = env t z) →
      j.reality s = j.reality t) (passive : r.suffers j.signal x y) :
    ∃ s t z, z ≠ owner ∧ j.signal s = j.signal t ∧ env s z ≠ env t z ∧
      r.effect x y s ≠ r.effect x y t := by
  obtain ⟨_,s,t,same,diff⟩ := passive
  apply Classical.byContradiction
  intro no
  have eq := joint s t same (fun z other => Classical.byContradiction fun ne =>
    no ⟨s,t,z,other,same,ne,diff⟩)
  rw [content] at eq
  exact diff (congrArg (r.alone x y) eq)

variable (x : X)

/-- Across all possible reports, deriving adequacy from the ability
to explain even one consequence costs recovery at each output. -/
theorem eachCost (a4 : I.A4 f) :
    r.readsNeeds x ↔
      ∀ view : S → K → Prop, (∃ y, r.acts view x y) → Determines view (r.input x) := by
  constructor
  · rintro reads view ⟨y,made,law,works⟩ s t same
    apply reads y made (a4 _ _ (I.producer r.localProbe made))
    exact (works s).symm.trans ((congrArg law same).trans (works t))
  · intro rule y made _
    exact rule (r.effect x y) ⟨y,made,id,fun _ => rfl⟩

/-- Consider only those outputs changed by this source relative to silence. -/
def family (s : S) (y : {z // r.produces x z}) := r.effect x y.val s

theorem together (s t : S) : r.family x s = r.family x t ↔
    ∀ y, r.produces x y → r.effect x y s = r.effect x y t := by
  exact ⟨fun eq y hit => congrFun eq ⟨y,hit⟩,fun all => funext fun y => all y y.property⟩

/-- The existential part of III.1 needs less than the distributive
claim in its demonstration. The family can reveal the whole content
even when no individual consequence does. -/
theorem somePassion (combined : Determines (r.family x) (r.input x))
    (view : S → O) (missing : ¬ Determines view (r.input x)) :
    ∃ y, r.suffers view x y := by
  apply Classical.byContradiction
  intro none
  apply missing
  intro s t same
  exact combined s t ((r.together x s t).mpr fun y made =>
    Classical.byContradiction fun diff => none ⟨y,made,s,t,same,diff⟩)

theorem someCost :
    Determines (r.family x) (r.input x) ↔
      ∀ view : S → {z // r.produces x z} → K → Prop,
        ¬ Determines view (r.input x) → ∃ y, r.suffers view x y := by
  refine ⟨fun together => r.somePassion x together, ?_⟩
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,made,s,t,same,diff⟩ := all (r.family x) fail
  exact diff ((r.together x s t).mp same y made)

theorem combine (a4 : I.A4 f) (reads : r.readsNeeds x) {y} (hit : r.produces x y) :
    Determines (r.family x) (r.input x) := by
  intro s t same
  exact reads y hit (a4 _ _ (I.producer r.localProbe hit)) s t
    ((r.together x s t).mp same y hit)

/-- A sufficient test for recovery. The interpretation of an output
is allowed to read a set of answers, with no unique naming required. -/
theorem decode {y : X} (read : (K → Prop) → V)
    (faithful : ∀ s, read (r.effect x y s) = r.input x s) : r.reveals x y :=
  fun s t eq => (faithful s).symm.trans ((congrArg read eq).trans (faithful t))

/-- The actual result with the other inputs still present. -/
def jointResult (y : X) (s : S) := r.answer (fun z v => r.input z s = v) y

theorem withBackground (j : II.Judgment S O V) (content : j.reality = r.input x)
    (clear : II.Adequate j) (y : X)
    (fixed : ∀ z, z ≠ x → f.cause z y → Determines j.signal (r.input z)) :
    Determines j.signal (r.jointResult y) := by
  intro s t same
  apply r.localInputs
  intro z cause
  have eq : r.input z s = r.input z t := by
    by_cases e : z = x
    · rw [e,← content]
      exact clear s t same
    · exact fixed z e cause s t same
  exact congrArg Eq eq

end Response

variable (h : I.Ground f) (p : I.Production f) (m : II.Mind i)
  (r : Response f S V K) (j : II.Judgment S O V) {x : X}

include h p in
/-- III.1. I.36 (observations) provides a consequence. Adequacy of the idea gives
the subject a rule for every such consequence. The reverse information
flow is only required for the claim about inadequate ideas. -/
theorem isolatedEffects (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) :
    (∃ y, r.produces x y ∧ f.cause x y ∧ f.needs y x) ∧
    (II.Adequate j → ∃ y, r.acts j.signal x y) ∧
    (Determines (r.family x) (r.input x) → ¬ II.Adequate j → ∃ y, r.suffers j.signal x y) ∧
    ∀ y, r.produces x y →
      (II.Adequate j → r.acts j.signal x y) ∧
      (r.readsNeeds x → ¬ II.Adequate j → r.suffers j.signal x y) := by
  obtain ⟨y,made,cause,need⟩ := I.probeEffect h p r.localProbe visible x held
  refine ⟨⟨y,made,cause,need⟩,fun clear => ⟨y,r.action j content made clear⟩,
    fun joint no => r.somePassion x joint j.signal (by rwa [← content]),?_⟩
  intro z hit
  have required := h.cognition _ _ (I.producer r.localProbe hit)
  exact ⟨r.action j content hit, fun reads => r.passion j content hit (reads z hit required)⟩

include h p in
/-- III.3 classifies origins for a given idea, with no claim that
the person as a whole is incapable of both action and passion. -/
theorem isolatedOrigins (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) :
    ((∃ y, r.suffers j.signal x y) → ¬ II.Adequate j) ∧
    (r.readsNeeds x → ((∃ y, r.acts j.signal x y) ↔ II.Adequate j)) ∧
    (Determines (r.family x) (r.input x) →
      ((∃ y, r.suffers j.signal x y) ↔ ¬ II.Adequate j)) := by
  obtain ⟨_,act,suffer,each⟩ := isolatedEffects h p m r j visible held content
  have lack : (∃ y, r.suffers j.signal x y) → ¬ II.Adequate j := by
    rintro ⟨y,passion⟩ clear
    exact r.exclusive ((each y passion.1).1 clear) passion
  refine ⟨lack,fun reads => ⟨?_,act⟩,fun combined => ⟨lack,suffer combined⟩⟩
  rintro ⟨y,action⟩
  exact Classical.byContradiction fun no =>
    r.exclusive action ((each y action.1).2 reads no)

include h p in
/-- This half of III.3 uses only the positive direction of III.1.
No recovery from an observed effect is required. -/
theorem passiveOrigin (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) {y : X} (passive : r.suffers j.signal x y) :
    ¬ II.Adequate j :=
  (isolatedOrigins h p m r j visible held content).1 ⟨y,passive⟩

end Ethica.Proofs.III
