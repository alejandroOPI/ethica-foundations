import Ethica.Proofs.ObjectPerception

namespace Ethica.Proofs.II.ReflectiveOrder

open I PartII IdeaEvents

variable {X A W V : Type} {f : Frame X A W} {i : Ideas f}

/-- II.7 orders the ideas by what their objects require. Lifting a
source of this effect to a cause of its idea uses the order of the
ideas as themselves things. Allow intermediate causes in thought. -/
def Lifts (i : Ideas f) (e : X) :=
  ∀ x, f.cause x e → Path f.cause (i.idea x) (i.idea e)

variable (o : Observer i V) {r : CausalAccount f} {b e : X}

/-- At the very same constitutive view, first-order perception
settles the presence of the original idea. -/
theorem firstSettlement (seen : o.sees (i.idea e)) :
    settles i (o.view (i.idea o.subject)) o.now e := by
  obtain ⟨_,z,first,known⟩ := seen
  rw [(firstIdea o.toActivity o.a3 o.focus z).mp first] at known
  exact known

/-- Local completeness of the higher dates is enough. No claim
about the report at a different act or a different mind is used. -/
def CompleteAt (e : X) :=
  ∀ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v →
    f.holds v (i.idea e) → f.holds v (i.idea (i.idea e))

theorem settlementIff (seen : o.sees (i.idea e)) :
    settles i (o.view (i.idea o.subject)) o.now (i.idea e) ↔ CompleteAt o e :=
  ⟨fun knows v same _ => knows v same,
    fun dates v same => dates v same (firstSettlement o seen v same)⟩

/-- The first clause concerns a conceptual dependence in thought.
The second concerns the information available to this very observer.
In particular there is no causal path from a body to a thought here. -/
theorem reflectAlong (h : Ground f) (seen : o.sees (i.idea e))
    (mind : f.holds o.now (i.idea b)) (path : Path f.cause (i.idea b) (i.idea e))
    (dates : CompleteAt o e) :
    contributes i o.now (i.idea b) (i.idea e) ∧
      settles i (o.view (i.idea o.subject)) o.now (i.idea e) :=
  ⟨⟨mind,firstSettlement o seen _ rfl,p7Forward h.cognition i path⟩,
    (settlementIff o seen).mpr dates⟩

/-- Under finite analysis at the idea of this event, precisely a
mental causal path and local completeness of the dates remain to
be shown. A common divine bearer alone supplies neither. -/
theorem reflectIff (h : Ground f) (seen : o.sees (i.idea e))
    (mind : f.holds o.now (i.idea b)) (analysis : FiniteAnalysis f (· = i.idea e)) :
    (contributes i o.now (i.idea b) (i.idea e) ∧
      settles i (o.view (i.idea o.subject)) o.now (i.idea e)) ↔
    Path f.cause (i.idea b) (i.idea e) ∧ CompleteAt o e := by
  rw [contributesIff h i _ _ _ analysis,settlementIff o seen]
  exact ⟨fun h => ⟨h.1.2.2,h.2⟩,
    fun h => ⟨⟨mind,firstSettlement o seen _ rfl,h.1⟩,h.2⟩⟩

theorem reflect (h : Ground f) (seen : o.sees (i.idea e))
    (use : input r o.now b e) (mind : f.holds o.now (i.idea b))
    (lift : Lifts i e) (dated : agrees i (i.idea e)) :
    contributes i o.now (i.idea b) (i.idea e) ∧
      settles i (o.view (i.idea o.subject)) o.now (i.idea e) := by
  obtain ⟨req,law,member,_⟩ := use
  exact reflectAlong o h seen mind (lift b (r.produces e req law b member))
    (fun v _ => (dated v).mpr)

/-- A sufficient bridge from the objective order to the formal
order. Only links ending in the selected idea need to be formal
requirements, and only its requirements need finite analysis. -/
theorem fromOrder (a4 : A4 f) (analysis : FiniteAnalysis f (· = i.idea e))
    (formal : ∀ x, IdeaOrder f i (i.idea x) (i.idea e) → f.needs (i.idea e) (i.idea x)) :
    Lifts i e := by
  intro x edge
  exact analysisCost.mp analysis _ rfl _ (.self _) _ (formal x (p7Edge a4 i edge))

/-- The ideas of the inputs to a rule. Other premises in thought
are permitted. No assertion about perception enters this condition. -/
def FollowsRule (r : CausalAccount f) (i : Ideas f) (e : X) (req : X → Prop) :=
  ∃ thought, r.rule (i.idea e) thought ∧ ∀ x, req x → thought (i.idea x)

/-- A single exercised rule may suffice even if idle sources have no
counterparts in thought. Only the rule's incidence is needed when
the higher dates are supplied independently. -/
theorem byRule (h : Ground f) (seen : o.sees (i.idea e))
    (use : input r o.now b e) (mind : f.holds o.now (i.idea b))
    (lift : ∀ req, r.rule e req → req b → (∀ x, req x → r.exerts o.now x e) →
      FollowsRule r i e req)
    (dated : agrees i (i.idea e)) :
    contributes i o.now (i.idea b) (i.idea e) ∧
      settles i (o.view (i.idea o.subject)) o.now (i.idea e) := by
  obtain ⟨req,law,member,acts⟩ := use
  obtain ⟨thought,rule,includes⟩ := lift req law member acts
  exact reflectAlong o h seen mind (.edge (r.produces _ _ rule _ (includes b member)))
    (fun v _ => (dated v).mpr)

/-- A different test uses variation in the body's sources. Remove
one indispensable contributor to the affection while keeping every
other actual contribution to its idea available. The altered world
need not share the first view. -/
def Interrupt (r : CausalAccount f) (i : Ideas f) (w : W) (b e : X) :=
  ∃ v, ¬ f.holds v b ∧ ∀ z, z ≠ i.idea b →
    r.exerts w z (i.idea e) → r.exerts v z (i.idea e)

/-- No assumption that rules are copied. If the body's contribution
can be isolated, the idea of the body must figure in every exercised
rule for the idea of this affection. Otherwise an entire sufficient
rule would survive the removal of the body. -/
theorem indispensable (seen : o.sees (i.idea e))
    (required : ∀ req, r.rule e req → req b)
    (faithful : ∀ v, f.holds v (i.idea e) → f.holds v e)
    (test : Interrupt r i o.now b e) :
    input r o.now (i.idea b) (i.idea e) ∧
    ∀ req, r.rule (i.idea e) req → (∀ z, req z → r.exerts o.now z (i.idea e)) →
      req (i.idea b) := by
  obtain ⟨v,away,other⟩ := test
  have all (req) (law : r.rule (i.idea e) req)
      (acts : ∀ z, req z → r.exerts o.now z (i.idea e)) : req (i.idea b) := by
    apply Classical.byContradiction
    intro missing
    have remains := r.sufficient _ _ law v (fun z hz =>
      other z (fun eq => missing (eq ▸ hz)) (acts z hz))
    obtain ⟨need,rule,active⟩ := r.covers v e (faithful v remains)
    exact away (r.present _ _ _ (active b (required need rule)))
  obtain ⟨req,rule,active⟩ := r.covers _ _ (firstSettlement o seen _ rfl)
  exact ⟨⟨req,rule,all _ rule active,active⟩,all⟩

theorem byInterruption (h : Ground f) (seen : o.sees (i.idea e))
    (required : ∀ req, r.rule e req → req b)
    (faithful : ∀ v, f.holds v (i.idea e) → f.holds v e)
    (test : Interrupt r i o.now b e) (dates : CompleteAt o e) :
    contributes i o.now (i.idea b) (i.idea e) ∧
      settles i (o.view (i.idea o.subject)) o.now (i.idea e) := by
  have use := (indispensable o seen required faithful test).1
  obtain ⟨_,_,_,_,_,dep⟩ := exercised r i h use
  exact ⟨dep,(settlementIff o seen).mpr dates⟩

end Ethica.Proofs.II.ReflectiveOrder
