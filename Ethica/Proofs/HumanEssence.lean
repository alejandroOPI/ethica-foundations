import Ethica.Proofs.Ideas

namespace Ethica.Proofs.II

open I

variable {X A W : Type} {f : Frame X A W}

namespace HumanEssence

/-- II.D2, existence clause. Read the two implications as necessary
conditions on constitution. Co-presence alone need not explain a form. -/
def Constitutes (f : Frame X A W) (x human : X) :=
  ∀ w, f.holds w x ↔ f.holds w human

/-- The two formulations in the first half of II.D2. -/
theorem givenRemoved (x human : X) :
    Constitutes f x human ↔
      (∀ w, f.holds w x → f.holds w human) ∧
      (∀ w, ¬ f.holds w x → ¬ f.holds w human) := by
  constructor
  · exact fun form => ⟨fun w => (form w).mp,fun w no here => no ((form w).mpr here)⟩
  · exact fun ⟨given,removed⟩ w => ⟨given w,fun here =>
      Classical.byContradiction fun no => removed w no here⟩

end HumanEssence

open HumanEssence

/-- II.10. The individual in II.A1 occurs somewhere and can be
absent. Use II.D2 first to obtain an instance of the proposed
substance for I.7, then to transfer its presence back to the human. -/
theorem p10 (a4 : I.A4 f) (r : I.SubstanceReasons f) {human : X}
    (actual : ∃ w, f.holds w human) (absent : ∃ w, ¬ f.holds w human) :
    ∀ x, Substance f x → ¬ Constitutes f x human := by
  rintro x sub form
  obtain ⟨v,here⟩ := actual
  obtain ⟨w,away⟩ := absent
  have always := (I.p7 f a4 r sub ⟨v,(form v).mpr here⟩).2
  exact away ((form w).mp (always w))

namespace HumanEssence

/-- Limit the comparison to the individuals admitted as human. Only substances
with a matching history of presence need the modal step of I.7. -/
theorem restrictedCost (person : X → Prop) :
    (∀ h, person h → (∃ w, f.holds w h) → (∃ w, ¬ f.holds w h) →
      ∀ x, Substance f x → ¬ Constitutes f x h) ↔
    (∀ x, Substance f x → (∃ h, person h ∧ Constitutes f x h) →
      (∃ w, f.holds w x) → Necessary f x) := by
  constructor
  · rintro exclude x sub ⟨h,admit,form⟩ ⟨u,here⟩ v
    apply Classical.byContradiction
    intro away
    exact exclude h admit ⟨u,(form u).mp here⟩ ⟨v,fun live => away ((form v).mpr live)⟩ x sub form
  · rintro stable h admit ⟨u,here⟩ ⟨v,away⟩ x sub form
    exact away ((form v).mp (stable x sub ⟨h,admit,form⟩ ⟨u,(form u).mpr here⟩ v))

/-- With the person variable unrestricted, self-comparison is available.
The universal schema then recovers all of I.7's modal demand under A4. -/
theorem unrestrictedCost (a4 : I.A4 f) :
    (∀ h, (∃ w, f.holds w h) → (∃ w, ¬ f.holds w h) →
      ∀ x, Substance f x → ¬ Constitutes f x h) ↔ Nonempty (SubstanceReasons f) := by
  constructor
  · intro exclude
    apply (substanceReasonCost f a4).mpr
    exact fun x sub => (restrictedCost (f := f) (fun _ => True)).mp
      (fun h _ => exclude h) x sub ⟨x,trivial,fun _ => Iff.rfl⟩
  · exact fun ⟨r⟩ _ => p10 a4 r

/-- The local part of the corollary. Classifying the bearer as God
will use additional hypotheses below. -/
theorem modeOf (a1 : I.A1 f) (a4 : I.A4 f) (r : I.SubstanceReasons f) {human x : X}
    (actual : ∃ w, f.holds w human) (absent : ∃ w, ¬ f.holds w human)
    (form : Constitutes f x human) : ∃ s, ModeOf f x s :=
  (a1 x).resolve_left fun sub => p10 a4 r actual absent x sub form

/-- The exact exceptions when the two witnesses of II.A1 are dropped.
Under I.7 a substance can match only constant histories of existence.
A substance absent everywhere does not acquire existence from I.7. -/
theorem constantIff (a4 : I.A4 f) (r : I.SubstanceReasons f) {human x : X} (sub : Substance f x) :
    Constitutes f x human ↔
      (Necessary f x ∧ Necessary f human) ∨ (∀ w, ¬ f.holds w x ∧ ¬ f.holds w human) := by
  constructor
  · intro form
    by_cases occurs : ∃ w, f.holds w x
    · have live := (I.p7 f a4 r sub occurs).2
      exact Or.inl ⟨live,fun w => (form w).mp (live w)⟩
    · exact Or.inr fun w =>
        ⟨fun here => occurs ⟨w,here⟩,fun here => occurs ⟨w,(form w).mpr here⟩⟩
  · rintro (⟨xLive,hLive⟩|absent) w
    · exact iff_of_true (xLive w) (hLive w)
    · exact iff_of_false (absent w).1 (absent w).2

/-- II.10 corollary. D5 already supplies the conceptual
requirement. I.18 supplies causation of existence. Articulation gives an expression,
without singling out one attribute as the only one. The final two
clauses distinguish the dependence in the second scholium from II.D2. -/
theorem modifications (h : Ground f) (p : Production f) {human : X}
    (actual : ∃ w, f.holds w human) (absent : ∃ w, ¬ f.holds w human) :
    ∃ g, Root f g ∧ ∀ x, Constitutes f x human →
      ModeOf f x g ∧ (∃ a, f.has g a ∧ p.express x a) ∧
      f.cause g x ∧ Involves f x g ∧
      (∀ w, f.holds w x → f.holds w g) ∧ ¬ Constitutes f g x := by
  obtain ⟨r⟩ := h.reasons
  obtain ⟨g,root,effects⟩ := I.p18 h p
  refine ⟨g,root,fun x form => ?_⟩
  obtain ⟨s,sx⟩ := modeOf h.classification h.cognition r actual absent form
  have mode : ModeOf f x g := root.1.2 s sx.1 ▸ sx
  obtain ⟨a,express⟩ := p.articulate x g mode.1 mode.2.2.1
  refine ⟨mode,⟨a,root.1.1.2.1 a,express⟩,(effects x).1,
    .via mode.2.2.2 (.self _),(root.2 x).2.2,?_⟩
  intro give
  exact p10 h.cognition r actual absent g mode.1 fun w => (give w).trans (form w)

/-- Add the conceptual reciprocity of the second formulation of II.D2.
A thing may be required for a human without requiring that human. -/
def Reciprocal (f : Frame X A W) (x human : X) :=
  Constitutes f x human ∧ Involves f human x ∧ Involves f x human

theorem identityIff {human x : X} (sub : Substance f x) :
    Reciprocal f x human ↔ x = human := by
  constructor
  · exact fun form => (involvesSelf f sub form.2.2).symm
  · rintro rfl
    exact ⟨fun _ => Iff.rfl,.self _,.self _⟩

/-- II.7's finite analysis at one target covers all the requirements
encountered on the way to one of its concepts. The reflexive case
does not assert the existence of a causal loop. -/
theorem requirementPath {targets : X → Prop}
    (analysis : FiniteAnalysis f targets) {x y z : X} (selected : targets x)
    (used : I.Involves f x y) (part : I.Involves f y z) :
    y = z ∨ PartII.Path f.cause z y := by
  induction part with
  | self => exact .inl rfl
  | @via u v w step _ ih =>
    have first := analysisCost.mp analysis x selected u used v step
    have next := used.trans (.via step (.self _))
    right
    rcases ih next with eq | path
    · exact eq ▸ first
    · exact joinPath path first

/-- The II.D2 criterion from II.10 extends beyond substances when
requirements can be traced to causes and distinct things have
different causal pasts. Only one of the two must be a target. -/
theorem mutualIdentity {targets : X → Prop}
    (separate : DistinctPasts f) (analysis : FiniteAnalysis f targets)
    {x y : X} (selected : targets x) (xy : I.Involves f x y) (yx : I.Involves f y x) :
    y = x := by
  rcases requirementPath analysis selected (.self _) xy with eq | back
  · exact eq.symm
  rcases requirementPath analysis selected xy yx with eq | front
  · exact eq
  exact separate y x fun _ => ⟨fun p => joinPath p back,fun p => joinPath p front⟩

theorem identityByAnalysis {targets : X → Prop}
    (separate : DistinctPasts f) (analysis : FiniteAnalysis f targets)
    {x y : X} (selected : targets x) :
    Reciprocal f y x ↔ y = x := by
  constructor
  · exact fun pair => mutualIdentity separate analysis selected pair.2.1 pair.2.2
  · rintro rfl
    exact ⟨fun _ => Iff.rfl,.self _,.self _⟩

/-- II.10 scholium 1. A common nature here means being conceived under
at least one common attribute. The individuals need not be distinguished
by when they exist. D2's reciprocal conception keeps one substance from
serving as the form of two distinct individuals. -/
theorem plurality (disc : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fixed : FixedModes f)
    {u v x y : X} (distinct : u ≠ v)
    (common : ∃ a, UnderAttribute f u a ∧ UnderAttribute f v a)
    (left : Reciprocal f x u) (right : Reciprocal f y v) :
    ¬ (Substance f x ∧ Substance f y) := by
  rintro ⟨sx,sy⟩
  obtain rfl := (identityIff sx).mp left
  obtain rfl := (identityIff sy).mp right
  obtain ⟨a,⟨i,first,_,hi⟩,⟨j,second,_,hj⟩⟩ := common
  exact distinct (I.p5 f disc unity fixed sx sy
    ⟨a,involvesSelf f sx first ▸ hi,involvesSelf f sy second ▸ hj⟩)

/-- To exclude substance for each individual it remains to pass from
one to the other. The exact extra condition for this pair is that
substantial status be uniform across their two forms. -/
theorem scholium (disc : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fixed : FixedModes f)
    {u v x y : X} (distinct : u ≠ v)
    (common : ∃ a, UnderAttribute f u a ∧ UnderAttribute f v a)
    (left : Reciprocal f x u) (right : Reciprocal f y v) :
    (¬ Substance f x ∧ ¬ Substance f y) ↔ (Substance f x ↔ Substance f y) := by
  have clash := plurality disc unity fixed distinct common left right
  exact ⟨fun ⟨l,r⟩ => iff_of_false l r,
    fun same => ⟨fun sx => clash ⟨sx,same.mp sx⟩,fun sy => clash ⟨same.mpr sy,sy⟩⟩⟩

end HumanEssence
end Ethica.Proofs.II
