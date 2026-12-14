import Ethica.Proofs.KnowingIdeas

namespace Ethica.Proofs.II.Form

open I PartII IdeaEvents BodilyKnowledge ReflectiveOrder SelfAccess SecondOrder

variable {X A W V B K C H Act T : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body e : X} {n : Nat}
  {q : Scope f T} {p : Production f} {concepts : Concepts f p.express C}

/-- Compare existence in the observer's alternatives with one
selected instant of each world, only at the three levels in use. -/
structure Aligned (i : Ideas f) (q : Scope f T) (clock : W → T) (x : X) : Prop where
  base : ∀ v, q.present x v (clock v) ↔ f.holds v x
  first : ∀ v, q.present (i.idea x) v (clock v) ↔ f.holds v (i.idea x)
  second : ∀ v, q.present (i.idea (i.idea x)) v (clock v) ↔ f.holds v (i.idea (i.idea x))

/-- A registered event is a mode. If the body is an indispensable
input, its possible absence also gives the event a gap. -/
theorem limited (h : Ground f) {w : W} (use : input r w body e)
    (need : ∀ req, r.rule e req → req body) (gap : ∃ v, ¬ f.holds v body)
    {clock : W → T} (times : ∀ v, q.present e v (clock v) ↔ f.holds v e) :
    ModeWithGap q e ∧ q.present e w (clock w) ∧
    ∃ v, ¬ f.holds v body ∧ ¬ q.present e v (clock v) := by
  obtain ⟨req,law,key,active⟩ := use
  obtain ⟨v,away⟩ := gap
  have missing : ¬ q.present e v (clock v) := by
    intro present
    obtain ⟨alt,rule,acts⟩ := r.covers v e ((times v).mp present)
    exact away (r.present _ _ _ (acts _ (need alt rule)))
  exact ⟨⟨fun sub => r.external _ _ law _ key
    (sub.2 body (h.cognition _ _ (r.produces _ _ law _ key))),fun all => missing (all _ _)⟩,
    (times _).mpr (r.sufficient _ _ law _ active),v,away,missing⟩

/-- Two tests for the formal connection in thought. In one case
the other contributors can remain active upon removal of the body.
In the other case the ideas of the inputs figure in a rule for the
idea of the effect. These tests can be made event by event. -/
def links (r : CausalAccount f) (i : Ideas f) (w : W) (b e : X) :=
  Interrupt r i w b e ∨
  ∀ req, r.rule e req → req b → (∀ z, req z → r.exerts w z e) → FollowsRule r i e req

theorem connects (o : Observer i V) (seen : o.sees (i.idea e))
    (use : input r o.now body e) (need : ∀ req, r.rule e req → req body)
    (same : agrees i e) (test : links r i o.now body e) :
    f.cause (i.idea body) (i.idea e) := by
  rcases test with remove|parallel
  · obtain ⟨⟨req,rule,key,_⟩,_⟩ := indispensable o seen need (fun v => (same v).mp) remove
    exact r.produces _ _ rule _ key
  · obtain ⟨req,law,key,active⟩ := use
    obtain ⟨_,rule,copy⟩ := parallel req law key active
    exact r.produces _ _ rule _ (copy _ key)

variable (d : Trials o Nat) (a : Display o)

/-- A connected route from the two regresses to self-knowledge.
The first application of II.20 concerns the mind, the second repeats
the argument at each affection, as II.22 requests. No reflective
perception, agreement of dates, or causal path in thought is an input.
The two tests above supply alternative routes to the mental cause. -/
theorem fromCalendar (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (reg : d.Registered r body)
    {outside : X → Prop} (post : Regeneration.Postulate r i body outside)
    (base : W → B) (loss : Regeneration.Interrupt r body outside base (d.date n))
    (access : Access d r body base n)
    {concepts : Concepts f p.express C} (order : Order f H Act) (real : Realizes p order)
    (laws : DatedLaws q) (calendar : Dating i q) (explain : ExplanationBy concepts)
    (pass : Passage concepts)
    (mental : ∀ z, ModeWithGap q z → ¬ Substance f (i.idea z) ∧ p.express (i.idea z) i.thought)
    (clock : W → T)
    (select : ∀ w, w = o.now ∨ w = d.date n → ∀ v, ¬ f.holds v body →
      SourceChoice i q w (clock w) v (clock v))
    (now : LiveAt q o.now (clock o.now))
    (trial : LiveAt q (d.date n) (clock (d.date n)))
    (atBody : Aligned i q clock body)
    (atEvent : ∀ z, d.event n body z → Aligned i q clock z)
    (analysis : ∀ x, x = body ∨ d.event n body x →
      FiniteAnalysis f (fun z => z = x ∨ z = i.idea x))
    (need : ∀ z, d.event n body z → ∀ req, r.rule z req → req body)
    (tests : ∀ z, d.event n body z → links r i (d.date n) body z) :
    (∀ z, d.event n body z → (d.during n).sees (i.idea z) ∧
      aware a (d.date n) (i.idea (i.idea z))) ∧
    ¬ knowsSelf i body base (d.date n) ∧
    (knowsSelf i body (a.atLevel 1) (d.date n) ↔ witness d a body n) := by
  obtain ⟨eq,_,_,_,_,_,_,_,pair⟩ := byTwoChoices o h p ev order real laws calendar explain pass mental
    (analysis body (.inl rfl)) clock atBody.base (select _ (.inl rfl)) now
  have dates := (agreements pair clock atBody.base atBody.first atBody.second).1
  have member : o.object body := eq ▸ o.includes
  have localLaws (z) (hit : d.event n body z) :
      Path f.cause (i.idea body) (i.idea z) ∧ CompleteAt (d.during n) z := by
    have seen := d.represented h reg n z hit
    have matchTime := atEvent z hit
    obtain ⟨finite,here,v,gone,missing⟩ := limited h ((reg.laws n).active body z member hit)
      (need z hit) (eq ▸ o.absent) matchTime.base
    obtain ⟨_,_,both⟩ := paired (p := p) h laws calendar explain pass
      (fun x gap _ _ => mental x gap) (select _ (.inr rfl) v gone)
      (analysis z (.inr hit)) trial finite.1 missing here
    have same := agreements both clock matchTime.base matchTime.first matchTime.second
    have edge := connects (d.during n) seen ((reg.laws n).active body z member hit)
      (need z hit) same.1 (tests z hit)
    exact ⟨.edge edge,fun v _ => (same.2 v).mpr⟩
  obtain ⟨no,iff,_⟩ := p23 d a h p ev reg post base loss access dates
    (fun z hit => (localLaws z hit).1) (fun z hit => (localLaws z hit).2)
  exact ⟨fun z hit => p22 d a h p ev reg hit (localLaws z hit).1 (localLaws z hit).2,no,iff⟩

end Ethica.Proofs.II.Form
