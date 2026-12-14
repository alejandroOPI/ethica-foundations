import Ethica.Proofs.FormOfIdea
import Ethica.Proofs.ReflectiveOrder
import Ethica.Proofs.SecondOrder
import Ethica.Proofs.BodilyKnowledge
import Ethica.Proofs.SelfAccess

namespace Ethica.Proofs.II

open I PartII Form IdeaEvents ReflectiveOrder BodilyKnowledge SelfAccess

variable {X A W V K B C T : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body e : X} {n : Nat}
  (d : Trials o Nat) (a : Display o)

/-- The referent at this level is the first act. As for ordinary
perception we require both a contribution to the object of the idea
and a settlement of its presence. The second act must belong to the
same expression in thought. Both views come from one observer. -/
def Form.aware (w : W) (y : X) :=
  ∃ m, First o.toActivity m ∧ Represents i (i.idea m) m ∧
    expression i (i.idea m) = expression i m ∧
    contributes i w m (i.object y) ∧ ∀ v, a.atLevel 1 w = a.atLevel 1 v → f.holds v y

/-- II.22. Only the formal path for the particular bodily contribution
is used. On the worlds kept open by the first idea it suffices that
a present idea of this event also have a present idea. -/
theorem p22 (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : d.event n body e)
    (path : Path f.cause (i.idea body) (i.idea e))
    (dates : CompleteAt (d.during n) e) :
    (d.during n).sees (i.idea e) ∧ aware a (d.date n) (i.idea (i.idea e)) := by
  obtain ⟨eq,first,_,stands,_,same,_⟩ := p21 o h p ev
  have seen := d.represented h reg n e hit
  subst body
  obtain ⟨link,settled⟩ := reflectAlong (d.during n) h seen (d.actual n _ first.1) path dates
  exact ⟨seen,_,first,stands,same,by rw [i.faithful]; exact link,
    fun v equal => settled v ((a.same _ _ _).mp equal)⟩

namespace Form

/-- With the observer's own extended subject already specified, there is
no identification problem left for II.13. Given the path in thought, the
remaining condition for II.22 is exactly the presence of the higher idea
throughout the current alternatives. No finite analysis is required. -/
theorem awareAtSource (h : Ground f) (ext : i.aspect o.subject = i.extension)
    (reg : d.Registered r o.subject) (hit : d.event n o.subject e)
    (path : Path f.cause (i.idea o.subject) (i.idea e)) :
    aware a (d.date n) (i.idea (i.idea e)) ↔ CompleteAt (d.during n) e := by
  constructor
  · rintro ⟨_,_,_,_,_,known⟩ v same _
    exact known v ((a.same _ _ _).mpr same)
  intro next
  have first := (firstIdea o.toActivity o.a3 o.focus _).mpr rfl
  obtain ⟨link,settled⟩ := reflectAlong (d.during n) h (d.represented h reg n e hit)
    (d.actual n _ first.1) path next
  exact ⟨_,first,⟨i.faithful _,rfl⟩,(thought ext 1).trans (thought ext 0).symm,
    by rw [i.faithful]; exact link,fun v same => settled v ((a.same _ _ _).mp same)⟩

/-- When the order of the event's idea is finitely analyzed we
can read the conditions in II.22 back off the reflected perception. -/
theorem cost (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : d.event n body e)
    (analysis : FiniteAnalysis f (· = i.idea e)) :
    aware a (d.date n) (i.idea (i.idea e)) ↔
      Path f.cause (i.idea body) (i.idea e) ∧ CompleteAt (d.during n) e := by
  refine ⟨?_,fun ⟨path,dates⟩ => (p22 d a h p ev reg hit path dates).2⟩
  rintro ⟨m,first,_,_,link,known⟩
  have eq := (p21 o h p ev).1
  have ident := (firstIdea o.toActivity o.a3 o.focus m).mp first
  subst body m
  rw [i.faithful] at link
  exact (reflectIff _ h (d.represented h reg n e hit) (d.actual n _ first.1) analysis).mp
    ⟨link,fun v same => known v ((a.same _ _ _).mpr same)⟩

/-- One way to discharge the two conditions. Apply II.20's argument
to the affection. Match its dates to the observer's worlds and
let the rule for its idea require the ideas of its inputs. -/
theorem byFormation (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : d.event n body e)
    {q : Scope f T} {calendar : Dating i q} {concepts : Concepts f p.express C}
    {explain : ExplanationBy concepts} {g : X} {t : T}
    (pair : SecondOrder.Paired calendar explain g (d.date n) t e)
    (atTime : W → T)
    (mind : ∀ v, q.present (i.idea e) v (atTime v) ↔ f.holds v (i.idea e))
    (higher : ∀ v, q.present (i.idea (i.idea e)) v (atTime v) ↔ f.holds v (i.idea (i.idea e)))
    (rules : ∀ req, r.rule e req → req body → (∀ z, req z → r.exerts (d.date n) z e) →
      FollowsRule r i e req) :
    (d.during n).sees (i.idea e) ∧ aware a (d.date n) (i.idea (i.idea e)) := by
  have member : o.object body := (p21 o h p ev).1 ▸ o.includes
  obtain ⟨req,law,need,acts⟩ := (reg.laws n).active body e member hit
  obtain ⟨thought,rule,inputs⟩ := rules req law need acts
  apply p22 d a h p ev reg hit (.edge (r.produces _ _ rule _ (inputs body need)))
  exact fun v _ yes => (higher v).mp ((pair.dates v _).mp ((mind v).mpr yes))

/-- Knowledge of an actually perceived affection includes the mind
as a conceptual requirement. The last conjunct represents the idea
of that very affection in the reflective order. -/
def witness (body : X) (n : Nat) :=
  ∃ z, d.event n body z ∧ (d.during n).sees (i.idea z) ∧
    IdeaOrder f i (i.idea body) (i.idea z) ∧ aware a (d.date n) (i.idea (i.idea z))

/-- The positive direction of II.23 at a specified event. The negative
argument from interruption of supplies concerns the unaided report.
It is unnecessary when the body has already registered this event. -/
theorem atEvent (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (member : o.object body) (hit : d.event n body e) (dates : agrees i body)
    (path : Path f.cause (i.idea body) (i.idea e)) (next : CompleteAt (d.during n) e) :
    knowsSelf i body (a.atLevel 1) (d.date n) ∧
    aware a (d.date n) (i.idea (i.idea e)) ∧ witness d a body n := by
  have pass := transfer i body (o.view (i.idea o.subject)) (a.atLevel 1) (d.date n)
    dates (a.same 1 (d.date n))
  obtain ⟨seen,again⟩ := p22 d a h p ev reg hit path next
  obtain ⟨req,rule,own,_⟩ := (reg.laws n).active body e member hit
  exact ⟨pass.mpr (byEvent d reg member hit),again,e,hit,seen,
    p7Edge h.cognition i (r.produces _ _ rule _ own),again⟩

end Form

/-- II.23. Transfer ignorance at the unaided view separately from
knowledge at the full one. Only the body's own dates must agree
everywhere. The higher dates are local to each perceived event. -/
theorem p23 (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) {outside : X → Prop}
    (post : Regeneration.Postulate r i body outside) (base : W → B)
    (loss : Regeneration.Interrupt r body outside base (d.date n))
    (access : Access d r body base n) (dates : agrees i body)
    (lift : ∀ z, d.event n body z → Path f.cause (i.idea body) (i.idea z))
    (next : ∀ z, d.event n body z → CompleteAt (d.during n) z) :
    ¬ knowsSelf i body base (d.date n) ∧
    (knowsSelf i body (a.atLevel 1) (d.date n) ↔ witness d a body n) ∧
    ∀ P : W → Prop, (∀ v, P v → f.holds v (i.idea body)) →
      Knows (fun s t => a.atLevel 1 s = a.atLevel 1 t) P (d.date n) → witness d a body n := by
  obtain ⟨eq,_,_,gap,iff⟩ := byBodilySignals d h p ev reg post base loss access
  have pass := transfer i body (o.view (i.idea o.subject)) (a.atLevel 1) (d.date n)
    dates (a.same 1 (d.date n))
  have both : knowsSelf i body (a.atLevel 1) (d.date n) ↔ witness d a body n := by
    constructor
    · intro known
      obtain ⟨z,hit,_⟩ := iff.mp (pass.mp known)
      exact (atEvent d a h p ev reg (eq ▸ o.includes) hit dates (lift z hit) (next z hit)).2.2
    · rintro ⟨z,hit,_⟩
      exact pass.mpr (byEvent d reg (eq ▸ o.includes) hit)
  exact ⟨unaided i body base (d.date n) dates gap,both,fun _ entails known =>
    both.mp (ofTrait i body _ _ entails known)⟩

end Ethica.Proofs.II
