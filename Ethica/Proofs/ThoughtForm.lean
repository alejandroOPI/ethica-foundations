import Ethica.Proofs.Nature

namespace Ethica.Proofs.I

/-! I.31. Keep a basic concept distinct from a thing on which
another thing depends. The former is an aid to conceiving an act.
The latter is the bearer, to be identified by the argument. -/
namespace ThoughtForm

variable {X A W R K V : Type} {f : Frame X A W}

/-- Data only. Resources can include the names of attributes and
references to objects. An arbitrary resource need name no attribute. -/
structure Formation (X A R : Type) where
  key : A → R
  conceive : A → (R → Prop) → Prop
  form : X → (R → Prop) → Prop

/-- A contrast concerns the kind of act, independently of how many
objects it reaches. Reports need identify neither the actor nor
individual objects of the act. -/
structure Operations (X R K V : Type) where
  kind : X → K
  report : X → R → V

variable {d : Formation X A R} {o : Operations X R K V} {x : X} {c : R}

def Discerns (form : (R → Prop) → Prop) (o : Operations X R K V) (x : X) :=
  ∀ u, form u → ∀ y, (∀ j, u j → o.report x j = o.report y j) → o.kind x = o.kind y

/-- The two acts agree on every report outside c. This mentions
neither successful conception nor the ontology of the actors. -/
def Contrast (o : Operations X R K V) (x : X) (c : R) :=
  ∃ y, o.kind x ≠ o.kind y ∧ ∀ j, j ≠ c → o.report x j = o.report y j

theorem requires {form : (R → Prop) → Prop} (distinguishes : Discerns form o x)
    (different : Contrast o x c) : Indispensable form c := by
  obtain ⟨y,diff,same⟩ := different
  intro u formed
  apply Classical.byContradiction
  intro missing
  exact diff (distinguishes u formed y fun j hj => same j fun eq => missing (eq ▸ hj))

/-- The converse is uniform over all formation rules that distinguish
the operation. Test the rule admitting precisely the stock of all
other resources. A single rule may require arbitrary extra aids. -/
theorem contrastIff :
    Contrast o x c ↔ ∀ form, Discerns form o x → Indispensable form c := by
  refine ⟨fun h _ ok => requires ok h,fun all => ?_⟩
  apply Classical.byContradiction
  intro none
  let others := fun j => j ≠ c
  have discerns : Discerns (· = others) o x := by
    rintro _ rfl y same
    exact Classical.byContradiction fun ne => none ⟨y,ne,same⟩
  exact all _ discerns others rfl rfl

/-- A D4 reading. If an aid can be left out in presenting an
attribute, there is a way of conceiving its bearer without that aid.
Different omissions may require different presentations. -/
def Bearer (f : Frame X A W) (d : Formation X A R) :=
  ∀ s, Substance f s → ∀ a, f.has s a → ∀ j,
    (∃ u, d.conceive a u ∧ ¬ u j) → ∃ v, d.form s v ∧ ¬ v j

/-- The corresponding D5 reading for explanations of modes. This is
the requirement called Inherits in II.1, stated for basic resources. -/
def Modal (f : Frame X A W) (expr : X → A → Prop) (d : Formation X A R) :=
  ∀ x a, ¬ Substance f x → expr x a → ∀ j,
    Indispensable (d.form x) j → Indispensable (d.conceive a) j

theorem bearerIff :
    Bearer f d ↔ ∀ s, Substance f s → ∀ a, f.has s a → ∀ j,
      Indispensable (d.form s) j → Indispensable (d.conceive a) j := by
  constructor
  · intro law s sub a has j need u formed
    apply Classical.byContradiction
    intro no
    obtain ⟨v,ok,absent⟩ := law s sub a has j ⟨u,formed,no⟩
    exact absent (need v ok)
  · rintro law s sub a has j ⟨u,ok,no⟩
    apply Classical.byContradiction
    intro none
    exact no (law s sub a has j (fun v hv =>
      Classical.byContradiction fun absent => none ⟨v,hv,absent⟩) u ok)

/-- Under I.10 with two names the D4 reading has an exact cost.
There is no single indispensable aid to forming the bearer. No one
stock need dispense with all the aids at once. -/
theorem bearerCost (h : Ground f)
    (exchange : Exchangeable f d.key d.conceive) (omits : Omission f d.key d.conceive)
    {a b : A} (different : d.key a ≠ d.key b) :
    Bearer f d ↔ ∀ s, Substance f s → ∀ j, ¬ Indispensable (d.form s) j := by
  rw [bearerIff]
  refine ⟨fun law s sub j need => ?_,fun none s sub _ _ j required =>
    (none s sub j required).elim⟩
  obtain ⟨g,r⟩ := root h
  have each (i : A) : f.has s i := (r.1.2 s sub).symm ▸ r.1.1.2.1 i
  have only (i) := (p10 f _ _ exchange omits sub (each i)).1 j (law s sub i (each i) j need)
  exact different ((only a).symm.trans (only b))

/-- It suffices if each stock for conceiving an attribute also
allows the conception of its bearer. -/
theorem fromPresentations (access : ∀ s, Substance f s → ∀ a, f.has s a →
    ∀ u, d.conceive a u → d.form s u) : Bearer f d := by
  rintro s sub a has _ ⟨u,ok,no⟩
  exact ⟨u,access s sub a has u ok,no⟩

/-- The first step uses only access to the bearer. Neither production
nor the rule for explaining modes enters the exclusion. -/
theorem excludes (h : Ground f) (exchange : Exchangeable f d.key d.conceive)
    (omits : Omission f d.key d.conceive) (access : Bearer f d)
    (other : ∃ b, d.key b ≠ c) (need : Indispensable (d.form x) c) :
    ¬ Substance f x := by
  intro sub
  obtain ⟨g,r⟩ := root h
  obtain ⟨b,ne⟩ := other
  have has : f.has x b := (r.1.2 x sub).symm ▸ r.1.1.2.1 b
  exact ne ((p10 f _ _ exchange omits sub has).1 c
    (bearerIff.mp access x sub b has c need)).symm

end ThoughtForm

open ThoughtForm

variable {X A W R K V : Type} {f : Frame X A W}

/-- I.31. The relevant aid need not be given as the name of an
attribute. I.16 and the modal transfer identify an actual expression
through an eternal attribute. D3 and I.24 exclude the producing
substance. No bound on the range of the act or its duration occurs. -/
theorem p31 (h : Ground f) (p : Production f) (d : Formation X A R)
    (exchange : Exchangeable f d.key d.conceive) (omits : Omission f d.key d.conceive)
    (access : Bearer f d) (inherits : Modal f p.express d)
    (o : Operations X R K V) {x : X} {thought : R}
    (discerns : Discerns (d.form x) o x)
    (different : Contrast o x thought) (other : ∃ b, d.key b ≠ thought) :
    ∃ g, Root f g ∧ ModeOf f x g ∧ ¬ Substance f x ∧ Follows p g x ∧ f.cause g x ∧
      ¬ Intrinsic f x ∧ (∀ v, f.holds v x → f.holds v g) ∧
      (∀ v u, Admissible f v u x → u g) ∧
      (∃ u, d.form x u ∧ u thought) ∧
      (∀ j, Indispensable (d.form x) j ↔ j = thought) ∧
      (∃ a, d.key a = thought ∧ p.express x a ∧ EternalAspect f g a ∧ InfiniteInKind f g) ∧
      ∀ a, p.express x a → d.key a = thought := by
  have need := requires discerns different
  have non := excludes h exchange omits access other need
  obtain ⟨g,r,always,all⟩ := coverageOnly h p.express p.articulate
  have via (a) (way : p.express x a) : d.key a = thought :=
    ((p10 f _ _ exchange omits r.1.1.1 (r.1.1.2.1 a)).1 thought
      (inherits x a non way thought need)).symm
  obtain ⟨a,has,way⟩ := all x
  have cause := p.efficacy g x a r.1.1.1 has way
  have ne : x ≠ g := fun eq => non (eq.symm ▸ r.1.1.1)
  obtain ⟨outside,concept⟩ := p24 h.cognition cause (Ne.symm ne)
  have unique (j : R) : Indispensable (d.form x) j ↔ j = thought := by
    refine ⟨fun required => ?_,fun eq => eq.symm ▸ need⟩
    exact ((p10 f _ _ exchange omits r.1.1.1 has).1 j
      (inherits x a non way j required)).trans (via a way)
  -- If no conception succeeded, every aid would be indispensable.
  have possible : ∃ u, d.form x u := by
    obtain ⟨b,distinct⟩ := other
    apply Classical.byContradiction
    intro none
    exact distinct ((unique _).mp fun u ok => (none ⟨u,ok⟩).elim)
  obtain ⟨u,formed⟩ := possible
  exact ⟨g,r,⟨r.1.1.1,ne,(r.2 x).1,h.cognition g x cause⟩,non,all x,cause,outside,
    (r.2 x).2.2,concept,⟨u,formed,need u formed⟩,unique,
    ⟨a,via a way,way,fun v => ⟨always v,has⟩,r.1.1.2.2.2⟩,via⟩

end Ethica.Proofs.I
