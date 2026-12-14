import Ethica.Proofs.ObjectPerception

namespace Ethica.Proofs.II.BodyVariation

open I IdeaEvents

section
variable {X A W V : Type} {f : Frame X A W} {i : Ideas f}

/-- The coordinates are the presence bits of a family of bodies.
Changing one can change dependent events. It need not leave other
modes fixed. This assumption mentions no observer or perception. -/
def switchable (f : Frame X A W) (bodies : X → Prop) :=
  ∀ x, bodies x → ∀ w : W, ∀ b : Bool, ∃ v,
    (f.holds v x ↔ b = true) ∧
    ∀ y, bodies y → y ≠ x → (f.holds w y ↔ f.holds v y)

/-- The constitutive act reads only coordinates of its objects. -/
def localView (o : Observer i V) (bodies : X → Prop) :=
  ∀ w v, (∀ y, bodies y → o.object y → (f.holds w y ↔ f.holds v y)) →
    o.view (i.idea o.subject) w = o.view (i.idea o.subject) v

/-- An event genuinely requiring its bearer. Every sufficient rule
must use that body's contribution, including rules not exercised now. -/
def required (i : Ideas f) (r : CausalAccount f) (event : X → X → Prop) :=
  ∀ x e, event x e → agrees i e ∧ ∀ req, r.rule e req → req x

variable (o : Observer i V) {bodies : X → Prop} {r : CausalAccount f}
  {event : X → X → Prop} {x : X}

/-- One change suffices for every affection of the omitted body.
No assumption refers to the visibility of any particular event. -/
theorem withdraw (free : switchable f bodies) (locality : localView o bodies)
    (depends : required i r event) (body : bodies x) (missing : ¬ o.object x) :
    ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧
      ¬ f.holds v x ∧ ∀ e, event x e → ¬ f.holds v (i.idea e) := by
  obtain ⟨v,off,rest⟩ := free x body o.now false
  have absent : ¬ f.holds v x := fun live => Bool.false_ne_true (off.mp live)
  refine ⟨v,locality _ _ (fun y hy member =>
    rest y hy (fun eq => missing (eq ▸ member))),absent,?_⟩
  intro e hit shown
  obtain ⟨same,all⟩ := depends x e hit
  obtain ⟨req,rule,active⟩ := r.covers v e ((same v).mp shown)
  exact absent (r.present v x e (active x (all req rule)))

theorem vary (free : switchable f bodies) (locality : localView o bodies)
    (depends : required i r event) (body : bodies x) :
    ¬ o.object x → ∀ e, event x e →
      ∃ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ∧
        ¬ f.holds v (i.idea e) := by
  intro missing e hit
  obtain ⟨v,same,_,off⟩ := withdraw o free locality depends body missing
  exact ⟨v,same,off e hit⟩

theorem recover (free : switchable f bodies) (locality : localView o bodies)
    (depends : required i r event) (body : bodies x)
    (felt : ∃ e, event x e ∧ o.sees (i.idea e)) :
    o.object x :=
  feltBody o felt (vary o free locality depends body)

/-- A limitation of combining these two readings. If the same
event is an affection of distinct independently variable bodies,
a local observer registering one cannot have that body alone
as its object. This concerns events in both, beyond co-causation. -/
theorem sharedAffection (h : Ground f) (reg : Registration o r event)
    (free : switchable f bodies) (locality : localView o bodies)
    (depends : required i r event) {y e : X}
    (member : o.object x) (other : bodies y) (ne : y ≠ x)
    (left : event x e) (right : event y e) :
    o.object y ∧ ¬ (∀ z, o.object z ↔ z = x) := by
  have seen := p12 o h reg x member e left
  have included := recover o free locality depends other ⟨e,right,seen⟩
  exact ⟨included,fun only => ne ((only y).mp included)⟩

end
end Ethica.Proofs.II.BodyVariation
