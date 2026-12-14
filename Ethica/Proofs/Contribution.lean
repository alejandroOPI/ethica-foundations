import Ethica.Proofs.Power

namespace Ethica.Proofs.I
namespace Contribution
open EssenceProduction

variable {X A W N : Type} {f : Frame X A W} {p : Production f} {r : Rules X A} {x y : X} {a : A}

/-- Disable clauses using x as an input. Leave every other
clause intact, including clauses producing x from other things. -/
def without (r : Rules X A) (x : X) : Rules X A :=
  fun a y req => r a y req ∧ ¬ req x

def Loss (p : Production f) (r : Rules X A) (x : X) :=
  ∃ y a, Generated p r y a ∧ ¬ Generated p (without r x) y a

theorem restore (der : Generated p (without r x) y a) : Generated p r y a := by
  induction der with
  | source sub hit => exact .source sub hit
  | apply mode rule _ ih => exact .apply mode rule.1 ih

def step (r : Rules X A) (a : A) (y : X) (u : X → Prop) :=
  ∃ req, r a y req ∧ ∀ z, req z → u z

def Break (p : Production f) (r : Rules X A) (x y : X) (a : A) :=
  let u := fun z => Generated p (without r x) z a
  ¬ Substance f y ∧ u x ∧ ¬ u y ∧
    step r a y u ∧ ¬ step r a y (fun z => u z ∧ z ≠ x)

theorem first (der : Generated p r y a) (lost : ¬ Generated p (without r x) y a) :
    ∃ z, Break p r x z a := by
  induction der with
  | source sub hit => exact (lost (.source sub hit)).elim
  | @apply y a req mode rule inputs ih =>
    by_cases all : ∀ z, req z → Generated p (without r x) z a
    · have used : req x := Classical.byContradiction fun no => lost (.apply mode ⟨rule,no⟩ all)
      refine ⟨y,mode,all _ used,lost,⟨req,rule,all⟩,?_⟩
      rintro ⟨other,law,prev⟩
      exact lost (.apply mode ⟨law,fun hit => (prev _ hit).2 rfl⟩ (fun z hit => (prev z hit).1))
    · apply Classical.byContradiction
      intro no
      exact all fun z use => Classical.byContradiction fun gone => no (ih z use gone)

theorem lostIff : Loss p r x ↔ ∃ y a, Break p r x y a := by
  constructor
  · rintro ⟨y,a,der,lost⟩
    obtain ⟨z,gap⟩ := first der lost
    exact ⟨z,a,gap⟩
  · rintro ⟨y,a,mode,_,gone,⟨req,rule,prev⟩,_⟩
    exact ⟨y,a,.apply mode rule (fun z use => restore (prev z use)),gone⟩

/-- A proposed supply to y under a is admissible if each input
has a derivation that never uses y. No input is the result itself. -/
def Prior (p : Production f) (r : Rules X A) (a : A) (y : X) (u : X → Prop) :=
  ∀ z, u z → z ≠ y ∧ Generated p (without r y) z a

/-- A route works with these inputs but no alternative within
the very same supply works once x is removed. -/
def ContributionAt (p : Production f) (r : Rules X A) (x y : X) (a : A) :=
  ¬ Substance f y ∧ ∃ u, Prior p r a y u ∧ step r a y u ∧
    ¬ step r a y (fun z => u z ∧ z ≠ x)

theorem bypass {z : X} (der : Generated p (without r x) z a)
    (missing : ¬ Generated p (without r x) y a) : Generated p (without r y) z a := by
  induction der with
  | source sub hit => exact .source sub hit
  | apply mode rule inputs ih =>
    exact .apply mode ⟨rule.1,fun use => missing (inputs y use)⟩ (fun z h => ih z h missing)

theorem ofLoss (lost : Loss p r x) : ∃ y a, ContributionAt p r x y a := by
  obtain ⟨y,a,mode,here,gone,yes,no⟩ := lostIff.mp lost
  refine ⟨y,a,mode,fun z => Generated p (without r x) z a,?_,yes,no⟩
  exact fun z der => ⟨fun eq => gone (eq ▸ der),bypass der gone⟩

/-- A stock retains the productive rules if each admissible input
family has a sufficient subfamily contained in that stock. -/
def Retains (p : Production f) (r : Rules X A) (keep : X → Prop) :=
  ∀ a y, ¬ Substance f y → ∀ req, r a y req → Prior p r a y req →
    step r a y (fun z => req z ∧ keep z)

def Irredundant (p : Production f) (r : Rules X A) :=
  ∀ keep, Retains p r keep → ∀ w x, f.holds w x → ¬ Substance f x → keep x

theorem restrict {keep : X → Prop} {u : X → Prop}
    (sufficesHere : Retains p r keep) (mode : ¬ Substance f y)
    (prior : Prior p r a y u) (yes : step r a y u) :
    step r a y (fun z => u z ∧ keep z) := by
  obtain ⟨req,rule,given⟩ := yes
  obtain ⟨sub,law,uses⟩ := sufficesHere a y mode req rule (fun z h => prior z (given z h))
  exact ⟨sub,law,fun z h => ⟨given z (uses z h).1,(uses z h).2⟩⟩

theorem kept {keep : X → Prop} (sufficesHere : Retains p r keep)
    (hit : ContributionAt p r x y a) : keep x := by
  obtain ⟨mode,u,prior,yes,no⟩ := hit
  obtain ⟨req,rule,inputs⟩ := restrict sufficesHere mode prior yes
  exact Classical.byContradiction fun miss => no ⟨req,rule,fun z h =>
    ⟨(inputs z h).1,fun eq => miss (eq ▸ (inputs z h).2)⟩⟩

theorem routesIff :
    Irredundant p r ↔ ∀ w x, f.holds w x → ¬ Substance f x → ∃ y a, ContributionAt p r x y a := by
  constructor
  · intro minimal w z held mode
    apply Classical.byContradiction
    intro none
    suffices Retains p r (· ≠ z) from minimal _ this w z held mode rfl
    intro a y other req law ready
    exact Classical.byContradiction fun no =>
      none ⟨y,a,other,req,ready,⟨req,law,fun _ h => h⟩,no⟩
  · intro routes keep stays w z held mode
    obtain ⟨_,_,hit⟩ := routes w z held mode
    exact kept stays hit

/-- The additional link from clauses of I.25 to efficient causes.
On admissible supplies the rule consults only causes of the product. -/
def Local (p : Production f) (r : Rules X A) :=
  ∀ a y, ¬ Substance f y → ∀ u v, Prior p r a y u → Prior p r a y v →
    (∀ z, f.cause z y → (u z ↔ v z)) → (step r a y u ↔ step r a y v)

theorem effect (actual : Solution p r p.express) (loc : Local p r)
    (hit : ContributionAt p r x y a) :
    x ≠ y ∧ p.express x a ∧ p.express y a ∧ f.cause x y := by
  obtain ⟨mode,u,prior,yes,no⟩ := hit
  have edge : f.cause x y := by
    apply Classical.byContradiction
    intro idle
    apply no
    apply (loc a y mode u _ prior (fun z hz => prior z hz.1) _).mp yes
    exact fun z cause => ⟨fun h => ⟨h,fun eq => idle (eq ▸ cause)⟩,And.left⟩
  obtain ⟨req,rule,uses⟩ := yes
  have need : req x := Classical.byContradiction fun miss =>
    no ⟨req,rule,fun z h => ⟨uses z h,fun eq => miss (eq ▸ h)⟩⟩
  have expressed (z) (h : req z) :=
    contained actual (restore (prior z (uses z h)).2)
  exact ⟨(prior x (uses x need)).1,expressed x need,
    (actual.2 y mode a).mpr ⟨req,rule,expressed⟩,edge⟩

theorem breaksCoverage (h : Ground f) (cover : ForcedCoverage p r)
    (cut : ¬ ForcedCoverage p (without r x)) : Loss p r x := by
  apply Classical.byContradiction
  intro no
  apply cut
  apply (coverageIff h).mpr
  intro y
  obtain ⟨a,der⟩ := (coverageIff h).mp cover y
  exact ⟨a,Classical.byContradiction fun gone => no ⟨y,a,der,gone⟩⟩

end Contribution

open EssenceProduction Contribution

variable {X A W N : Type} {f : Frame X A W} {p : Production f}

/-- I.36. The Latin quantifies over existing things. I.25 supplies
their common cause of essence and existence. I.34 identifies that
source's essence with its power. For a mode, identify a distinct
product under the very attribute through which the mode contributes.
The source itself has its own production by I.16 and efficacy. -/
theorem p36 (h : Ground f) (p : Production f) (d : Account p N)
    (loc : Local p d.rules) (minimal : Irredundant p d.rules) :
    ∃ g, Root f g ∧ CausalPower.Universal d.constitution (d.constitution.essence g) ∧
    ∀ w x, f.holds w x →
      ∃ y a, f.cause x y ∧ f.needs y x ∧ p.express x a ∧ p.express y a ∧ PowersOf p g a ∧
        d.makes g x ∧ d.makes g y ∧
        (¬ Substance f x → x ≠ y ∧ ContributionAt p d.rules x y a) := by
  obtain ⟨g,r,_,attr,idn⟩ := p34 h p
  obtain ⟨s,rs,all⟩ := p25 h p d.constitution d.unique d.makes d.transfer d.compose
    d.rules d.actual d.productive d.coverage
  rw [r.1.2 s rs.1.1.1] at all
  refine ⟨g,r,(idn _ d.unique _).mpr rfl,?_⟩
  intro w x held
  have has (a) : PowersOf p g a := Eq.mpr (congrFun attr a) (r.1.1.2.1 a)
  by_cases sub : Substance f x
  · have eq := r.1.2 _ sub
    subst x
    obtain ⟨t,rt,_,range,_⟩ := p16 h p.express
    rw [r.1.2 t rt.1.1.1] at range
    obtain ⟨a,own,hit⟩ := range.mp p.articulate g
    have edge := p.efficacy g g a sub own hit
    exact ⟨g,a,edge,h.cognition _ _ edge,hit,hit,has a,(all g).2,(all g).2,
      fun no => (no sub).elim⟩
  obtain ⟨y,a,hit⟩ := routesIff.mp minimal w x held sub
  obtain ⟨ne,hx,hy,edge⟩ := effect d.actual loc hit
  exact ⟨y,a,edge,h.cognition _ _ edge,hx,hy,has a,(all x).2,(all y).2,fun _ => ⟨ne,hit⟩⟩

end Ethica.Proofs.I
