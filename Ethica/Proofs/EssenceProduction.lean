import Ethica.Proofs.Nature
import Ethica.PartII.Parallelism

namespace Ethica.Proofs.I.EssenceProduction

open PartII

variable {X A W : Type} {f : Frame X A W} {makes : X → X → Prop}

theorem fromConception (h : Ground f) (p : Production f) (essenceCause : X → X → Prop)
    (bridge : ∀ s x, f.needs x s → Substance f s → essenceCause s x) :
    ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ essenceCause g x := by
  obtain ⟨g, r, causes⟩ := p18 h p
  exact ⟨g, r, fun x => ⟨(causes x).1,
    bridge g x (h.cognition g x (causes x).1) r.1.1.1⟩⟩

/-- In the presence of I.18, the premise of the demonstration
already has the strength of the whole conclusion, for any proposed
relation of efficient causation of essence. -/
theorem bridgeIff (h : Ground f) (p : Production f) (makes : X → X → Prop) :
    (∀ s x, f.needs x s → Substance f s → makes s x) ↔
    ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ makes g x := by
  refine ⟨fromConception h p makes,?_⟩
  rintro ⟨g,r,all⟩ s x _ sub
  exact (r.1.2 s sub).symm ▸ (all x).2

/-- No nonempty collection consisting solely of modes receives all
its essential causes from within. Only one incoming edge is needed
for the collection as a whole. No names of producers are prescribed. -/
def Crosses (f : Frame X A W) (makes : X → X → Prop) :=
  ∀ group : X → Prop, (∃ x, group x) → (∀ x, group x → ¬ Substance f x) →
    ∃ x y, group x ∧ ¬ group y ∧ makes y x

/-- A chain from outside must cross the boundary somewhere. -/
theorem enters {group : X → Prop} {y x : X} (path : Path makes y x)
    (out : ¬ group y) (atEnd : group x) :
    ∃ v u, group v ∧ ¬ group u ∧ makes u v := by
  induction path with
  | edge link => exact ⟨_,_,atEnd,out,link⟩
  | @step a b c link _ ih =>
    by_cases here : group b
    · exact ⟨b,a,here,out,link⟩
    exact ih here atEnd

/-- Exact cost of mediated efficient causation for the modes.
The possible obstruction is the collection of all modes unreached
by any finite chain. The argument uses no converse to A4. -/
theorem crossesIff {g : X} (r : Root f g) :
    Crosses f makes ↔ ∀ x, ¬ Substance f x → Path makes g x := by
  constructor
  · intro cross x mode
    apply Classical.byContradiction
    intro miss
    let cut := fun z => ¬ Substance f z ∧ ¬ Path makes g z
    obtain ⟨v,u,inside,out,link⟩ :=
      cross cut ⟨x,mode,miss⟩ (fun _ member => member.1)
    by_cases sub : Substance f u
    · exact inside.2 (.edge (r.1.2 u sub ▸ link))
    apply out
    refine ⟨sub,fun path => inside.2 ?_⟩
    have append {a b c} (chain : Path makes a b) (last : makes b c) : Path makes a c := by
      induction chain with
      | edge first => exact .step first (.edge last)
      | step first _ ih => exact .step first (ih last)
    exact append path link
  · rintro all group ⟨x,here⟩ modes
    exact enters (all x (modes x here)) (fun yes => modes _ yes r.1.1.1) here

/-- A local sufficient test for a given complexity measure. Assign a complexity to each
nature. Every mode has at least one producer of lesser complexity.
Other producers may induce cycles or an infinite regress. -/
theorem ranked (rank : X → Nat)
    (lower : ∀ x, ¬ Substance f x → ∃ y, makes y x ∧ rank y < rank x) :
    Crosses f makes := by
  rintro group ⟨x,member⟩ modes
  generalize eq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨y,link,lt⟩ := lower x (modes x member)
    by_cases yes : group y
    · exact ih (rank y) (lt_of_lt_of_eq lt eq) y yes rfl
    exact ⟨x,y,member,yes,link⟩

variable {N : Type}

/-- I.20 is used only for the source itself. When essence and
existence coincide, an efficient cause of the latter is a cause
of the former. For the modes we obtain an exact additional cost.
The reverse implication does not require identity of any mode's
essence and existence. -/
theorem viaIdentity (h : Ground f) (p : Production f) (c : Constitution f N)
    (unique : Individuates c) (makes : X → X → Prop)
    (same : ∀ y x, c.essence x = c.existence x → f.cause y x → makes y x) :
    Crosses f makes ↔ ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ Path makes g x := by
  constructor
  · intro cross
    obtain ⟨g,r,caused⟩ := p18 h p
    obtain ⟨s,rs,identity⟩ := p20 h c unique
    rw [r.1.2 _ rs.1.1.1] at identity
    refine ⟨g,r,fun x => ⟨(caused x).1,?_⟩⟩
    by_cases sub : Substance f x
    · rw [r.1.2 _ sub]
      exact .edge (same g g identity (caused g).1)
    exact (crossesIff r).mp cross x sub
  rintro ⟨g,r,all⟩
  exact (crossesIff r).mpr fun x _ => (all x).2

/-- With composition the same condition is exact for I.25 in the
given relation. No premise infers causation from a conceptual
requirement. -/
theorem composed (h : Ground f) (p : Production f) (c : Constitution f N)
    (unique : Individuates c) (makes : X → X → Prop)
    (same : ∀ y x, c.essence x = c.existence x → f.cause y x → makes y x)
    (combine : ∀ y z x, makes y z → makes z x → makes y x) :
    Crosses f makes ↔ ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ makes g x := by
  rw [viaIdentity h p c unique makes same]
  have collapse {u v} (path : Path makes u v) : makes u v := by
    induction path with
    | edge link => exact link
    | step link _ ih => exact combine _ _ _ link ih
  constructor
  · rintro ⟨g,r,all⟩
    exact ⟨g,r,fun x => ⟨(all x).1,collapse (all x).2⟩⟩
  rintro ⟨g,r,all⟩
  exact ⟨g,r,fun x => ⟨(all x).1,.edge (all x).2⟩⟩

/-- I.25S appeals to I.16. A rule gives one sufficient family of
inputs to an expression under a given attribute. Other families
can give the same expression. No source is specified in a rule. -/
abbrev Rules (X A : Type) := A → X → (X → Prop) → Prop

variable {p : Production f} {rules : Rules X A}

/-- Hold the substantial expressions fixed. Solve the productive
equations for the modes, allowing even an empty range of modes. -/
def Solution (p : Production f) (rules : Rules X A) (e : X → A → Prop) :=
  (∀ s, Substance f s → ∀ a, e s a ↔ p.express s a) ∧
  ∀ x, ¬ Substance f x → ∀ a,
    e x a ↔ ∃ req, rules a x req ∧ ∀ y, req y → e y a

/-- Only I.16's coverage must survive changes of solution.
The individual expressions need not agree. -/
def ForcedCoverage (p : Production f) (rules : Rules X A) :=
  ∀ e, Solution p rules e → Articulate f e

/-- A derivation permits arbitrarily many premises. Every branch
terminates at a substantial expression, with no uniform bound. -/
inductive Generated (p : Production f) (rules : Rules X A) : X → A → Prop
  | source {s a} : Substance f s → p.express s a → Generated p rules s a
  | apply {x a req} : ¬ Substance f x → rules a x req →
      (∀ y, req y → Generated p rules y a) → Generated p rules x a

theorem least : Solution p rules (Generated p rules) := by
  constructor
  · intro s sub a
    refine ⟨fun proof => ?_,Generated.source sub⟩
    cases proof with
    | source _ hit => exact hit
    | apply mode _ _ => exact (mode sub).elim
  intro x mode a
  constructor
  · intro proof
    cases proof with
    | source sub _ => exact (mode sub).elim
    | apply _ law inputs => exact ⟨_,law,inputs⟩
  · rintro ⟨_,law,inputs⟩
    exact .apply mode law inputs

theorem contained {e : X → A → Prop} (sol : Solution p rules e)
    {x a} (proof : Generated p rules x a) : e x a := by
  induction proof with
  | source sub hit => exact (sol.1 _ sub _).mpr hit
  | apply mode law _ ih => exact (sol.2 _ mode _).mpr ⟨_,law,ih⟩

theorem coverageIff (h : Ground f) :
    ForcedCoverage p rules ↔ ∀ x, ∃ a, Generated p rules x a := by
  constructor
  · intro cover
    obtain ⟨_,_,_,range,_⟩ := p16 h (Generated p rules)
    intro x
    obtain ⟨a,_,hit⟩ := range.mp (cover _ least) x
    exact ⟨a,hit⟩
  · intro all e sol x _ _ _
    obtain ⟨a,hit⟩ := all x
    exact ⟨a,contained sol hit⟩

/-- The local causal commitment. In each applicable production
of a modal expression, at least one actual input contributes to
the essence of the product. No claim is made for unused rules. -/
def Productive (p : Production f) (rules : Rules X A) (makes : X → X → Prop) :=
  ∀ a x req, ¬ Substance f x → rules a x req → (∀ y, req y → p.express y a) →
    ∃ y, req y ∧ makes y x

/-- Follow an essential contributor at each step of a derivation.
A causal regress elsewhere in the very same model is harmless. -/
theorem entry (h : Ground f) (actual : Solution p rules p.express)
    (localLaw : Productive p rules makes) (cover : ForcedCoverage p rules) :
    Crosses f makes := by
  rintro group ⟨x,member⟩ modes
  obtain ⟨a,proof⟩ := (coverageIff h).mp cover x
  induction proof with
  | source sub _ => exact (modes _ member sub).elim
  | @apply x a req mode law inputs ih =>
    obtain ⟨y,used,edge⟩ := localLaw a x req mode law
      (fun z yes => contained actual (inputs z yes))
    by_cases inside : group y
    · exact ih y used inside
    exact ⟨x,y,member,inside,edge⟩

end Ethica.Proofs.I.EssenceProduction

namespace Ethica.Proofs.I

open EssenceProduction

/-- I.25 via the scholium. The same conclusion as the demonstration
for a separately supplied relation of efficient causes of essence.
The added coverage premise speaks only about expressions. -/
theorem p25 {X A W N : Type} {f : Frame X A W} (h : Ground f) (p : Production f)
    (c : Constitution f N) (unique : Individuates c) (makes : X → X → Prop)
    (same : ∀ y x, c.essence x = c.existence x → f.cause y x → makes y x)
    (combine : ∀ y z x, makes y z → makes z x → makes y x)
    (rules : Rules X A) (actual : Solution p rules p.express)
    (localLaw : Productive p rules makes) (cover : ForcedCoverage p rules) :
    ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ makes g x :=
  (composed h p c unique makes same combine).mp (entry h actual localLaw cover)

end Ethica.Proofs.I
