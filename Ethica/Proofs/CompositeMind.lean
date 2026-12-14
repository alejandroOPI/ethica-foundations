import Ethica.Proofs.IdeaParts

namespace Ethica.Proofs.II

open I PartII OtherObjects IdeaParts

variable {X A W J K V L : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {body : X} {pieces : J → X}

namespace IdeaParts

/-- Include the idea itself as well as ideas on which it depends. -/
def supplies (i : Ideas f) (x z : X) :=
  z = x ∨ Path (IdeaOrder f i) (i.idea z) (i.idea x)

/-- An external cause may explain part of the content without
being a component. Keep all these sources in view, including
contributors to other rules for producing the same body. -/
def outside (f : Frame X A W) (body : X) (pieces : J → X) (x : X) :=
  f.cause x body ∧ ∀ j, pieces j ≠ x

def accounts (i : Ideas f) (body : X) (pieces : J → X) (keep : J → Prop) (z : X) :=
  (∃ x, outside f body pieces x ∧ supplies i x z) ∨
  ∃ j, keep j ∧ supplies i (pieces j) z

theorem lastEdge {R : X → X → Prop} {z b : X} (p : Path R z b) :
    ∃ x, R x b ∧ (z = x ∨ Path R z x) := by
  induction p with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | step e _ ih =>
    obtain ⟨x,last,rfl|initialPath⟩ := ih
    · exact ⟨_,last,Or.inr (.edge e)⟩
    · exact ⟨x,last,Or.inr (.step e initialPath)⟩

theorem Assembly.cause (build : Assembly r body pieces) (j : J) :
    f.cause (pieces j) body :=
  r.produces _ _ build.joint _ (Or.inr ⟨j,rfl⟩)

theorem supported (a4 : I.A4 f) (i : Ideas f) (build : Assembly r body pieces) (z : X) :
    accounts i body pieces (fun _ => True) z →
      Path (IdeaOrder f i) (i.idea z) (i.idea body) := by
  have step (x) (edge : f.cause x body) (pre : supplies i x z) :
      Path (IdeaOrder f i) (i.idea z) (i.idea body) := by
    have tail := p7Forward a4 i (.edge edge)
    rcases pre with rfl|path
    · exact tail
    · exact joinPath path tail
  rintro (⟨x,out,pre⟩|⟨j,_,pre⟩)
  · exact step x out.1 pre
  · exact step _ (build.cause j) pre

/-- Restrict finite analysis to the direct requirements of the
chosen body. The components can have further conceptual requirements
which have no analysis in terms of causes. -/
def atWhole (f : Frame X A W) (b : X) :=
  ∃ s : Draft f, ∀ x, f.needs b x → Detected s x b

theorem localCost :
    atWhole f body ↔ ∀ x, f.needs body x → Path f.cause x body := by
  constructor
  · rintro ⟨s,all⟩ x need
    exact detectedPath s (all x need)
  · exact fun paths => ⟨fullDraft f,fun _ need => pathDetected (paths _ need)⟩

theorem atWholeOfAnalysis (full : FiniteAnalysis f (· = body)) : atWhole f body :=
  localCost.mpr (analysisCost.mp full body rfl body (.self _))

/-- Split off just the final conceptual requirement. Recover its
causal chain and keep the preceding conceptual path unchanged. -/
theorem byFinalStep (a4 : I.A4 f) (i : Ideas f)
    (build : Assembly r body pieces) (locality : atWhole f body) (z : X) :
    Path (IdeaOrder f i) (i.idea z) (i.idea body) ↔
      accounts i body pieces (fun _ => True) z := by
  constructor
  · intro path
    let need (x y : X) := f.needs y x
    have underlying : Path need z body := by
      simpa only [i.faithful] using
        map_path i.object (IdeaOrder f i) need (fun _ _ h => h) path
    obtain ⟨x,last,first⟩ := lastEdge underlying
    obtain ⟨u,edge,tail⟩ := lastEdge (localCost.mp locality x last)
    have prior : supplies i u z := by
      have earlier : supplies i x z := by
        rcases first with rfl|earlier
        · exact Or.inl rfl
        · exact Or.inr (map_path i.idea need (IdeaOrder f i)
            (by intro v w h; simp only [IdeaOrder,i.faithful]; exact h) earlier)
      rcases tail with rfl | later
      · exact earlier
      rcases earlier with rfl|pre
      · exact Or.inr (p7Forward a4 i later)
      · exact Or.inr (joinPath pre (p7Forward a4 i later))
    by_cases found : ∃ j, pieces j = u
    · obtain ⟨j,rfl⟩ := found
      exact Or.inr ⟨j,trivial,prior⟩
    · exact Or.inl ⟨u,⟨edge,fun j same => found ⟨j,same⟩⟩,prior⟩
  · exact supported a4 i build z

/-- The reverse direction of II.7 is needed only at the selected
whole. All the conceptual requirements of the whole come through
the components and other direct causes, and conversely. -/
theorem decomposition (a4 : I.A4 f) (i : Ideas f)
    (build : Assembly r body pieces) (analysis : FiniteAnalysis f (· = body)) (z : X) :
    Path (IdeaOrder f i) (i.idea z) (i.idea body) ↔
      accounts i body pieces (fun _ => True) z := by
  constructor
  · intro path
    obtain ⟨x,last,initialPath⟩ := lastEdge ((II.byAnalysis a4 i analysis z body rfl).mpr path)
    have prior : supplies i x z := initialPath.imp_right (p7Forward a4 i)
    by_cases hit : ∃ j, pieces j = x
    · obtain ⟨j,rfl⟩ := hit
      exact Or.inr ⟨j,trivial,prior⟩
    · exact Or.inl ⟨x,⟨last,fun j eq => hit ⟨j,eq⟩⟩,prior⟩
  · exact supported a4 i build z

/-- Does omitting one component lose any conceptual requirement?
It suffices to check whether its own idea occurs elsewhere. If
it does, every prior idea travels along the same path. -/
theorem lossIff (a4 : I.A4 f) (i : Ideas f)
    (build : Assembly r body pieces) (analysis : FiniteAnalysis f (· = body)) (j : J) :
    (∃ z, Path (IdeaOrder f i) (i.idea z) (i.idea body) ∧
      ¬ accounts i body pieces (· ≠ j) z) ↔
      ¬ accounts i body pieces (· ≠ j) (pieces j) := by
  constructor
  · rintro ⟨z,path,miss⟩ retained
    have via {x y} (l : supplies i y z) (r : supplies i x y) : supplies i x z := by
      rcases l with rfl | a
      · exact r
      rcases r with rfl | b
      · exact Or.inr a
      · exact Or.inr (joinPath a b)
    apply miss
    rcases (decomposition a4 i build analysis z).mp path with out|⟨k,_,prior⟩
    · exact Or.inl out
    by_cases eq : k = j
    · subst k
      rcases retained with ⟨x,ext,step⟩|⟨k,other,step⟩
      · exact Or.inl ⟨x,ext,via prior step⟩
      · exact Or.inr ⟨k,other,via prior step⟩
    · exact Or.inr ⟨k,eq,prior⟩
  · exact fun absent => ⟨pieces j,p7Forward a4 i (.edge (build.cause j)),absent⟩

end IdeaParts

/-- The hypotheses used to identify this particular mind's
object in II.13. No identification or composition conclusion
is included among these data. -/
structure BodyEvidence (o : Observer i V) (p : Production f) (r : CausalAccount f)
    (body : X) (K : Type) where
  event : X → X → Prop
  domain : X → Prop
  q : Probe X K
  reg : Registration o r event
  locality : LocalProbe f q
  readable : ReadsPower p domain q
  covered : ∀ x, o.object x → domain x
  realized : Realized (f := f) o.object event q
  extended : i.aspect body = i.extension
  felt : ∃ e, event body e ∧ o.sees (i.idea e)
  vary : ¬ o.object body → ∀ e, event body e →
    ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧ ¬ f.holds v (i.idea e)
  a5 : OtherObjects.A5 i o.sees
  add : Additive q
  channels : ∀ x, domain x → ∀ e k, Allowed i e →
    q (· = x) e k → q (· = body) e k
  identify : ∀ x, domain x →
    (∃ e, DifferentOutput q x e ∧ DifferentOutput q body e) →
    (∀ a, p.express x a → p.express body a) → x = body

namespace IdeaParts

/-- At most one further idea in addition to all the background.
No restriction on which idea is proposed, even the whole itself. -/
def simpleOver (r : CausalAccount f) (i : Ideas f) (mind : X) (background : X → Prop) :=
  ∃ y, explains r i mind (fun u => u = y ∨ ∃ z, background z ∧ i.idea z = u)

/-- Explanatory composition. The parts are distinct ideas, their
objects actually contribute together, and the stock criterion says
exactly which component ideas are needed over the background. -/
structure Composed (r : CausalAccount f) (i : Ideas f) (w : W) (mind : X)
    (pieces : J → X) (background : X → Prop) : Prop where
  distinct : Function.Injective (fun j => i.idea (pieces j))
  common : ∃ req, r.rule (i.object mind) req ∧ (∀ j, req (pieces j)) ∧
    ∀ x, req x → r.exerts w x (i.object mind)
  inputs : ∀ j, i.idea (pieces j) ≠ mind ∧ IdeaOrder f i (i.idea (pieces j)) mind
  complete : ∀ stock, (∀ z, background z → stock (i.idea z)) →
    (explains r i mind stock ↔ ∀ j, stock (i.idea (pieces j)))
  multiple : ¬ simpleOver r i mind background

theorem composed (a4 : I.A4 f) (i : Ideas f) (build : Formation r body pieces)
    {w : W} (here : f.holds w body) :
    Composed r i w (i.idea body) pieces build.background := by
  have injective : Function.Injective i.idea := fun _ _ eq => by
    simpa only [i.faithful] using congrArg i.object eq
  have distinct := injective.comp build.distinct
  refine ⟨distinct,?_,?_,explainsIff build i,?_⟩
  · rw [i.faithful]
    obtain ⟨req,rule,active⟩ := r.covers _ _ here
    exact ⟨req,rule,build.needed _ rule,active⟩
  · intro j
    have mem := build.needed _ build.joint j
    exact ⟨fun eq => r.external _ _ build.joint _ mem (injective eq),
      II.p7Edge a4 i (r.produces _ _ build.joint _ mem)⟩
  · rintro ⟨y,enough⟩
    have all := (explainsIff build i _ (fun z bg => Or.inr ⟨z,bg,rfl⟩)).mp enough
    have forced (j) : i.idea (pieces j) = y := by
      rcases all j with eq|⟨z,bg,eq⟩
      · exact eq
      · exact (build.separate j (injective eq ▸ bg)).elim
    obtain ⟨j,k,ne⟩ := build.many
    exact ne (distinct ((forced j).trans (forced k).symm))

end IdeaParts

/-- II.15. Postulate I supplies the two bodily formations. II.8
includes all their ideas under one root. II.7 carries the exercised
causes to direct requirements of the first idea and its components.
No ranking, dating of component ideas or reverse analysis is needed. -/
theorem byFormationRules (o : Observer i V) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    {children : J → L → X} (sub : ∀ j, Formation r (pieces j) (children j)) :
    First o.toActivity (i.idea o.subject) ∧ o.subject = body ∧ f.holds o.now body ∧
    Composed r i o.now (i.idea o.subject) pieces build.background ∧
    ∃ g, Root f g ∧ Included p i g body ∧ ∀ j, Included p i g (pieces j) ∧
      Composed r i o.now (i.idea (pieces j)) (children j) (sub j).background ∧
      ∀ k, Included p i g (children j k) ∧
        Path (IdeaOrder f i) (i.idea (children j k)) (i.idea o.subject) := by
  obtain ⟨_,eq,_,here,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  let dates : Scope f Unit := ⟨fun x v _ => f.holds v x,fun _ _ => False,f.cause⟩
  obtain ⟨g,root,_,_,all,_⟩ := II.byExpression h p i dates dates.present
  refine ⟨(firstIdea o.toActivity o.a3 o.focus _).mpr rfl,eq,here,?_⟩
  rw [eq]
  have main := composed h.cognition i build here
  refine ⟨main,g,root,all _,fun j => ?_⟩
  have part := composed h.cognition i (sub j) (build.present here j)
  exact ⟨all _,part,fun k => ⟨all _,.step (part.inputs k).2 (.edge (main.inputs j).2)⟩⟩

/-- Extension for uses requiring strict content, temporal agreement
and a decomposition of every conceptual requirement. -/
theorem p15Strict (o : Observer i V) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (build : Assembly r body pieces)
    (same : Agreement i body pieces) {children : J → L → X}
    (sub : ∀ j, Assembly r (pieces j) (children j))
    (agree : ∀ j k, IdeaEvents.agrees i (children j k))
    (analysis : atWhole f body) :
    First o.toActivity (i.idea o.subject) ∧ Composite p i o.now (i.idea o.subject) pieces ∧
    (∀ j, Composite p i o.now (i.idea (pieces j)) (children j) ∧
      ∀ k, Strict i (i.idea (children j k)) (i.idea o.subject)) ∧
    (∀ stock, (∀ z, build.background z → stock (i.idea z)) →
      (explains r i (i.idea o.subject) stock ↔ ∀ j, stock (i.idea (pieces j)))) ∧
    ∀ z, Path (IdeaOrder f i) (i.idea z) (i.idea o.subject) ↔
      accounts i body pieces (fun _ => True) z := by
  obtain ⟨first,eq,here,main,g,root,inc,more⟩ := byFormationRules o h p ev build.toFormation
    (fun j => (sub j).toFormation)
  refine ⟨first,?_,?_,main.complete,?_⟩
  · rw [eq]
    exact ⟨build.many,main.distinct,(same.1 _).mpr here,g,root,by rwa [i.faithful],fun j =>
      ⟨(more j).1,(same.2 j _).mpr (build.present here j),build.strict h.cognition i j⟩⟩
  · rw [eq]
    intro j
    have alive := build.present here j
    have prior := (sub j).strict h.cognition i
    exact ⟨⟨(sub j).many,(more j).2.1.distinct,(same.2 j _).mpr alive,g,root,by rw [i.faithful]; exact (more j).1,
      fun k => ⟨((more j).2.2 k).1,(agree j k _).mpr ((sub j).present alive k),prior k⟩⟩,
      fun k => (prior k).trans (build.strict h.cognition i j)⟩
  · rw [eq]
    exact byFinalStep h.cognition i build analysis

end Ethica.Proofs.II
