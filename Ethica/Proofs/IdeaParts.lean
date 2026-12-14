import Ethica.Proofs.ObjectPerception

namespace Ethica.Proofs.II.IdeaParts

open I PartII

variable {X A W J K : Type} {f : Frame X A W}

/-- Postulate 1 read as a joint rule for bodily formation. The
background supplies external contributions. Every rule needs the
listed individuals, and one rule needs nothing else beyond the
background. No ordering or mental part relation is supplied. -/
structure Formation (r : CausalAccount f) (body : X) (pieces : J → X) where
  many : ∃ j k : J, j ≠ k
  distinct : Function.Injective pieces
  background : X → Prop
  separate : ∀ j, ¬ background (pieces j)
  joint : r.rule body (fun z => background z ∨ ∃ j, pieces j = z)
  needed : ∀ req, r.rule body req → ∀ j, req (pieces j)

/-- An additional order on requirements for the strict reading.
A joint rule for formation need not admit these levels. -/
structure Assembly (r : CausalAccount f) (body : X) (pieces : J → X)
    extends Formation r body pieces where
  level : X → Nat
  ordered : ∀ x y, f.needs y x → level x ≤ level y
  lower : ∀ j, level (pieces j) < level body

/-- Temporal agreement is local to the designated objects. -/
def Agreement (i : Ideas f) (body : X) (pieces : J → X) :=
  IdeaEvents.agrees i body ∧ ∀ j, IdeaEvents.agrees i (pieces j)

/-- Conceptual priority with strictly more content in the whole.
The relevant content is that of the referent of each idea. -/
def Strict (i : Ideas f) (part whole : X) :=
  Path (IdeaOrder f i) part whole ∧ ¬ Path (IdeaOrder f i) whole part ∧
  PartI.Reality.Enriches (Content f (i.object part)) (Content f (i.object whole))

def Composite (p : Production f) (i : Ideas f) (w : W) (mind : X) (pieces : J → X) :=
  (∃ j k : J, j ≠ k) ∧ Function.Injective (fun j => i.idea (pieces j)) ∧
    f.holds w mind ∧ ∃ g, Root f g ∧ Included p i g (i.object mind) ∧
      ∀ j, Included p i g (pieces j) ∧ f.holds w (i.idea (pieces j)) ∧
        Strict i (i.idea (pieces j)) mind

variable {r : CausalAccount f} {body : X} {pieces : J → X} {w : W}

/-- Keep all original pieces, and designate one further piece. -/
def enlarge (pieces : J → X) (y : X) : Option J → X
  | some j => pieces j
  | none => y

/-- Holding the joint rule fixed, when can a background contributor
be counted among the pieces? This concerns one layer only. Postulate
I still calls for a separate formation of the new piece itself. -/
theorem adjoinIff (build : Formation r body pieces) {y : X}
    (bg : build.background y) :
    (∃ b : Formation r body (enlarge pieces y),
      ∀ z, b.background z ↔ build.background z ∧ z ≠ y) ↔
    ∀ req, r.rule body req → req y := by
  constructor
  · rintro ⟨b,_⟩ req rule
    exact b.needed req rule none
  · intro need
    have inj : Function.Injective (enlarge pieces y) := by
      rintro (_|j) (_|k) eq
      · rfl
      · exact (build.separate k ((show y = pieces k from eq) ▸ bg)).elim
      · exact (build.separate j ((show pieces j = y from eq).symm ▸ bg)).elim
      · exact congrArg some (build.distinct eq)
    have joint : r.rule body (fun z =>
        (build.background z ∧ z ≠ y) ∨ ∃ j, enlarge pieces y j = z) := by
      have same : (fun z => (build.background z ∧ z ≠ y) ∨ ∃ j, enlarge pieces y j = z) =
          (fun z => build.background z ∨ ∃ j, pieces j = z) := by
        funext z
        apply propext
        constructor
        · rintro (⟨old,_⟩|⟨_|j,eq⟩)
          · exact .inl old
          · exact .inl ((show y = z from eq) ▸ bg)
          · exact .inr ⟨j,eq⟩
        · rintro (old|⟨j,eq⟩)
          · by_cases eq : z = y
            · exact .inr ⟨none,eq.symm⟩
            · exact .inl ⟨old,eq⟩
          · exact .inr ⟨some j,eq⟩
      rw [same]
      exact build.joint
    obtain ⟨j,_,_⟩ := build.many
    refine ⟨⟨⟨none,some j,by simp⟩,inj,fun z => build.background z ∧ z ≠ y,
      ?_,joint,?_⟩,fun _ => Iff.rfl⟩
    · rintro (_|k) ⟨old,ne⟩
      · exact ne rfl
      · exact build.separate k old
    · rintro req rule (_|k)
      · exact need req rule
      · exact build.needed req rule k

private theorem includesAlong {x y : X} (path : Involves f y x) :
    ∀ c, Content f x c → Content f y c := by
  induction path with
  | self => exact fun _ => id
  | via need _ ih =>
    rintro (z|a) mem
    · exact Involves.via need (ih (.inl z) mem)
    · obtain ⟨z,uses,has⟩ := ih (.inr a) mem
      exact ⟨z,Involves.via need uses,has⟩

/-- II.7 forwards a causal path. The precise remaining obstacle
to strict containment is a return path of conceptual dependence. -/
theorem strictIff (a4 : I.A4 f) (i : Ideas f) {x y : X} (cause : Path f.cause x y) :
    Strict i (i.idea x) (i.idea y) ↔ ¬ Involves f x y := by
  have path := II.p7Forward a4 i cause
  have uses : Involves f y x := by
    simpa only [i.faithful] using ideaInvolves i path _ (.self _)
  unfold Strict
  rw [i.faithful,i.faithful]
  constructor
  · rintro ⟨_,_,_,c,member,no⟩ back
    exact no (includesAlong back c member)
  · intro apart
    refine ⟨path,fun back => apart ?_,includesAlong uses,.inl y,Involves.self y,apart⟩
    simpa only [i.faithful] using ideaInvolves i back _ (.self _)

theorem Assembly.strict (build : Assembly r body pieces) (a4 : I.A4 f) (i : Ideas f) (j : J) :
    Strict i (i.idea (pieces j)) (i.idea body) := by
  have path : Path f.cause (pieces j) body :=
    .edge (r.produces _ _ build.joint _ (Or.inr ⟨j,rfl⟩))
  have levels {x y} (need : Involves f x y) : build.level y ≤ build.level x := by
    induction need with
    | self => exact Nat.le_refl _
    | via edge _ ih => exact Nat.le_trans ih (build.ordered _ _ edge)
  exact (strictIff a4 i path).mpr fun back => Nat.not_le_of_gt (build.lower j) (levels back)

/-- Presence of the body supplies an active rule. Indispensability
locates each component within that rule, whoever else contributed. -/
theorem Formation.present (build : Formation r body pieces) (here : f.holds w body)
    (j : J) : f.holds w (pieces j) := by
  obtain ⟨req,rule,acts⟩ := r.covers w body here
  exact r.present _ _ _ (acts _ (build.needed req rule j))

/-- II.8 supplies formal inclusion for the body and its components
under one bearer. Actuality uses the separate local agreement. -/
theorem composite (h : Ground f) (p : Production f) (i : Ideas f)
    (build : Assembly r body pieces) (here : f.holds w body)
    (same : Agreement i body pieces) : Composite p i w (i.idea body) pieces := by
  let dates : Scope f Unit := ⟨fun x v _ => f.holds v x,fun _ _ => False,f.cause⟩
  obtain ⟨g,root,_,_,all,_⟩ := II.byExpression h p i dates dates.present
  refine ⟨build.many,?_,(same.1 w).mpr here,g,root,all _,fun j =>
    ⟨all _,(same.2 j w).mpr (build.present here j),build.strict h.cognition i j⟩⟩
  intro j k eq
  exact build.distinct (by simpa only [i.faithful] using congrArg i.object eq)

/-- Which ideas suffice to display all the inputs of one complete
explanation of the referent? The stock may include irrelevant items. -/
def explains (r : CausalAccount f) (i : Ideas f) (mind : X) (stock : X → Prop) :=
  ∃ req, r.rule (i.object mind) req ∧ ∀ z, req z → stock (i.idea z)

/-- With external contributions supplied, exactly the stocks
containing every component idea display a complete rule. -/
theorem explainsIff (build : Formation r body pieces) (i : Ideas f)
    (stock : X → Prop) (outside : ∀ z, build.background z → stock (i.idea z)) :
    explains r i (i.idea body) stock ↔ ∀ j, stock (i.idea (pieces j)) := by
  unfold explains
  rw [i.faithful]
  constructor
  · rintro ⟨req,rule,cover⟩ j
    exact cover _ (build.needed req rule j)
  · intro all
    refine ⟨_,build.joint,?_⟩
    rintro x (bg|⟨j,rfl⟩)
    · exact outside _ bg
    · exact all j

/-- Removing just one component idea, even from a stock containing
every other idea, destroys this explanatory sufficiency. -/
theorem indispensable (build : Formation r body pieces) (i : Ideas f) (j : J) :
    ¬ explains r i (i.idea body) (fun y => y ≠ i.idea (pieces j)) := by
  have outside (x) (hx : build.background x) (eq : i.idea x = i.idea (pieces j)) : False := by
    have same : x = pieces j := by simpa only [i.faithful] using congrArg i.object eq
    exact build.separate j (same ▸ hx)
  intro enough
  exact (explainsIff build i _ outside).mp enough j rfl

/-- Actual formation requires activity, not merely presence.
Background circumstances are held fixed at their contributing values. -/
theorem formationIff (build : Formation r body pieces) (i : Ideas f)
    (same : IdeaEvents.agrees i body) (v : W)
    (outside : ∀ z, build.background z → r.exerts v z body) :
    f.holds v (i.idea body) ↔ ∀ j, r.exerts v (pieces j) body := by
  rw [same v]
  constructor
  · intro formed j
    obtain ⟨req,rule,acts⟩ := r.covers v body formed
    exact acts _ (build.needed req rule j)
  · intro all
    apply r.sufficient _ _ build.joint
    rintro x (bg|⟨j,rfl⟩)
    · exact outside _ bg
    · exact all j

/-- An observational test of a proposed stock of component ideas.
Suppose the selected components exert themselves and all background
contributions are available. Does the whole idea always occur? -/
def predicts (build : Assembly r body pieces) (i : Ideas f) (stock : X → Prop) :=
  ∀ v, (∀ z, build.background z → r.exerts v z body) →
    (∀ j, stock (i.idea (pieces j)) → r.exerts v (pieces j) body) → f.holds v (i.idea body)

def variesAlone (build : Assembly r body pieces) :=
  ∀ j, ∃ v, (∀ z, build.background z → r.exerts v z body) ∧
    (∀ k, k ≠ j → r.exerts v (pieces k) body) ∧ ¬ r.exerts v (pieces j) body

/-- The precise additional condition for the observational test
to detect every missing component, even if some sources are correlated. -/
theorem predictionIff (build : Assembly r body pieces) (i : Ideas f)
    (same : IdeaEvents.agrees i body) :
    (∀ stock, predicts build i stock ↔ ∀ j, stock (i.idea (pieces j))) ↔
      variesAlone build := by
  constructor
  · intro test j
    apply Classical.byContradiction
    intro never
    let stock := fun y => y ≠ i.idea (pieces j)
    have enough : predicts build i stock := by
      intro v ext active
      apply (formationIff build.toFormation i same v ext).mpr
      have others (k) (diff : k ≠ j) : r.exerts v (pieces k) body := by
        apply active k
        intro eq
        exact diff (build.distinct (by simpa only [i.faithful] using congrArg i.object eq))
      intro k
      by_cases diff : k = j
      · subst k
        exact Classical.byContradiction fun no => never ⟨v,ext,others,no⟩
      · exact others k diff
    exact (test stock).mp enough j rfl
  · intro varies stock
    constructor
    · intro sufficient j
      obtain ⟨v,ext,others,missing⟩ := varies j
      apply Classical.byContradiction
      intro absent
      have live := sufficient v ext (fun k use => others k (fun eq => absent (eq ▸ use)))
      exact missing ((formationIff build.toFormation i same v ext).mp live j)
    · exact fun all v ext active =>
        (formationIff build.toFormation i same v ext).mpr fun j => active j (all j)

theorem Strict.trans {i : Ideas f} {x y z : X} (left : Strict i x y) (right : Strict i y z) :
    Strict i x z := by
  obtain ⟨c,extra,missing⟩ := left.2.2.2
  exact ⟨joinPath left.1 right.1,fun back => right.2.1 (joinPath back left.1),
    fun k hit => right.2.2.1 k (left.2.2.1 k hit),c,right.2.2.1 c extra,missing⟩

/-- Postulate 1 applied twice. Different components can have common
subcomponents, so injectivity is proved within each family only. -/
theorem nested (h : Ground f) (p : Production f) (i : Ideas f)
    (build : Assembly r body pieces) (here : f.holds w body)
    (same : Agreement i body pieces) {children : J → K → X}
    (sub : ∀ j, Assembly r (pieces j) (children j))
    (agree : ∀ j k, IdeaEvents.agrees i (children j k)) :
    Composite p i w (i.idea body) pieces ∧
    ∀ j, Composite p i w (i.idea (pieces j)) (children j) ∧
      ∀ k, Strict i (i.idea (children j k)) (i.idea body) :=
  ⟨composite h p i build here same,fun j =>
    ⟨composite h p i (sub j) (build.present here j) ⟨same.2 j,agree j⟩,fun k =>
      ((sub j).strict h.cognition i k).trans (build.strict h.cognition i j)⟩⟩

end Ethica.Proofs.II.IdeaParts
