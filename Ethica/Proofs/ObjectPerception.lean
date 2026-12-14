import Ethica.Proofs.Body
import Ethica.Proofs.IdeaEvents
import Ethica.Proofs.OtherObjects

namespace Ethica.Proofs.II

open I IdeaEvents OtherObjects

variable {X A W V K : Type} {f : Frame X A W} {i : Ideas f}

/-- The actual individual and the information available at each of
its acts. The object predicate can include more than the referent of
the first idea. No particular body is designated at this stage. -/
structure Observer (i : Ideas f) (V : Type) extends Activity i where
  subject : X
  a3 : A3 toActivity
  focus : Focus toActivity subject
  absent : ∃ w, ¬ f.holds w subject
  object : X → Prop
  includes : object subject
  view : X → W → V

variable (o : Observer i V)

/-- A demanding reading of perception. Some object contributes
to the content, and the occurrence of the idea is settled by the
information at the constitutive act. Neither clause uses event. -/
def Observer.sees (y : X) :=
  (∃ x, o.object x ∧ contributes i o.now x (i.object y)) ∧
  ∃ z, First o.toActivity z ∧ ∀ v, o.view z o.now = o.view z v → f.holds v y

/-- For an occurrence in an object there is an exercised rule with
this input. The first idea's information preserves the activity of
the inputs to that rule, which can include other bodies. -/
structure Registration (r : CausalAccount f) (event : X → X → Prop) : Prop where
  dated : ∀ x e, o.object x → event x e → agrees i e
  active : ∀ x e, o.object x → event x e → input r o.now x e
  stable : ∀ x e, o.object x → event x e → ∀ u, r.exerts o.now u e →
    ∀ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v → r.exerts v u e

variable {r : CausalAccount f} {event : X → X → Prop}

/-- II.12. First derive conceptual dependence. Then transport an
entire sufficient rule, so that joint causation is allowed. -/
theorem p12 (h : Ground f) (reg : Registration o r event) :
    Perceives i o.object event o.sees := by
  intro x member e hit
  have use := reg.active x e member hit
  obtain ⟨_,_,_,_,_,dep⟩ := exercised r i h use
  obtain ⟨z,first,_,eq,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  subst z
  refine ⟨⟨x,member,by rw [i.faithful]; exact dep⟩,_,first,?_⟩
  apply (settlesIff r i _ (reg.dated x e member hit)).mpr
  obtain ⟨req,rule,_,acts⟩ := use
  exact fun v same => ⟨req,rule,fun u hu => reg.stable x e member hit u (acts u hu) v same⟩

/-- The first half of II.13. Under II.A4 some affection of the
body is felt. If the body were omitted, its state could vary at
fixed information, erasing that affection. This independence is
substantive, especially for correlated bodies. -/
theorem feltBody {body : X} (felt : ∃ e, event body e ∧ o.sees (i.idea e))
    (vary : ¬ o.object body → ∀ e, event body e →
      ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧ ¬ f.holds v (i.idea e)) :
    o.object body := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨e,hit,_,z,first,settled⟩ := felt
  obtain ⟨v,same,no⟩ := vary missing e hit
  rw [(firstIdea o.toActivity o.a3 o.focus z).mp first] at settled
  exact no (settled v same)

/-- II.13. Recover the body from sensation. For exclusion, use
I.36 and II.A5 on the outputs perceived by II.12. The powers of
candidates with an overlapping output must distinguish them. -/
theorem byResponseProfiles (h : Ground f) (reg : Registration o r event)
    (p : Production f) {domain : X → Prop} {q : Probe X K}
    (locality : LocalProbe f q) (readable : ReadsPower p domain q)
    (covered : ∀ x, o.object x → domain x)
    (realized : Realized (f := f) o.object event q)
    (body : X) (extended : i.aspect body = i.extension)
    (felt : ∃ e, event body e ∧ o.sees (i.idea e))
    (vary : ¬ o.object body → ∀ e, event body e →
      ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧ ¬ f.holds v (i.idea e))
    (a5 : A5 i o.sees) (add : Additive q)
    (channels : ∀ x, domain x → ∀ e k, Allowed i e →
      q (· = x) e k → q (· = body) e k)
    (identify : ∀ x, domain x →
      (∃ e, DifferentOutput q x e ∧ DifferentOutput q body e) →
      (∀ a, p.express x a → p.express body a) → x = body) :
    (∀ x, o.object x ↔ x = body) ∧ o.subject = body ∧ i.aspect body = i.extension ∧
      f.holds o.now body ∧ ¬ Substance f body ∧ (∃ s, ModeOf f body s) := by
  have member := feltBody o felt vary
  have unique := byProfile i o.object event o.sees body h p locality readable covered realized
    (p12 o h reg) a5 (covered _ member) add channels identify
  have eq := unique _ o.includes
  obtain ⟨_,_,_,_,here,mode⟩ := focused h o.toActivity o.a3 o.focus o.absent
  exact ⟨fun x => ⟨unique x,fun same => same.symm ▸ member⟩,eq,extended,eq ▸ here,eq ▸ mode,
    (h.classification body).resolve_left (eq ▸ mode)⟩

/-- A precise cost for the stronger reading of II.12 when the
source already contributes. Different sufficient rules may fire in
different alternatives. Preserving every actual input is sufficient
but this test only requires some complete rule at each alternative. -/
theorem seesIff (r : CausalAccount f) {x e : X} (member : o.object x)
    (same : agrees i e) (dep : contributes i o.now x e) :
    o.sees (i.idea e) ↔ ∀ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v →
      ∃ req, r.rule e req ∧ ∀ z, req z → r.exerts v z e := by
  rw [← settlesIff r i _ same]
  have first := firstIdea o.toActivity o.a3 o.focus
  constructor
  · rintro ⟨_,y,hy,settled⟩
    rw [(first y).mp hy] at settled
    exact settled
  · exact fun known => ⟨⟨x,member,by rwa [i.faithful]⟩,_,(first _).mpr rfl,known⟩

/-- II.14 needs only the first half of II.13. Even if there are
other objects of this mind, any family of distinct bodily events
has an equally large family of perceived ideas. -/
theorem bodilyCapacity (h : Ground f) (reg : Registration o r event) {body : X}
    (felt : ∃ e, event body e ∧ o.sees (i.idea e))
    (vary : ¬ o.object body → ∀ e, event body e →
      ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧ ¬ f.holds v (i.idea e))
    {J : Type} (events : J → X) (distinct : Function.Injective events)
    (occur : ∀ j, event body (events j)) :
    ∃ ideas : J → X, (∀ j, o.sees (ideas j)) ∧
      (∀ j, ideas j = i.idea (events j)) ∧ Function.Injective ideas := by
  have member := feltBody o felt vary
  refine ⟨fun j => i.idea (events j),fun j => p12 o h reg body member _ (occur j),fun _ => rfl,?_⟩
  intro j k eq
  exact distinct (by simpa only [i.faithful] using congrArg i.object eq)

end Ethica.Proofs.II
