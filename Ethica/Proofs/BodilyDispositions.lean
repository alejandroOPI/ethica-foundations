import Ethica.Proofs.Body

namespace Ethica.Proofs.II.BodilyDispositions

open I

variable {S X C Y J D A W : Type} {f : Frame X A W}

/-- The occurrences in this body over all trials, counted without
repetition. An occurrence in an external recipient does not by
itself enlarge this repertoire. -/
def repertoire (event : S → X → X → Prop) (body e : X) :=
  ∃ s, event s body e

/-- A single bodily occurrence in each trial supports its whole
response profile. Each test condition can admit many outcomes. -/
def ResponseLaw (event : S → X → X → Prop) (body : X)
    (profile : S → C → Y → Prop) (response : X → C → Y → Prop) :=
  ∀ s, ∃ e, event s body e ∧ ∀ c y, profile s c y ↔ response e c y

/-- Compare the same question at the same setting. The question
witnessing a difference can vary with the pair of trials. -/
def Distinguishes (profile : S → C → Y → Prop) (trials : J → S) :=
  ∀ j k, j ≠ k → ∃ c y, ¬ (profile (trials j) c y ↔ profile (trials k) c y)

variable (event : S → X → X → Prop) (body : X) (profile : S → C → Y → Prop)

theorem selected (response : X → C → Y → Prop) (trials : J → S)
    (law : ResponseLaw event body profile response) (distinct : Distinguishes profile trials) :
    ∃ es : J → X, Function.Injective es ∧ ∀ j, event (trials j) body (es j) := by
  let es := fun j => Classical.choose (law (trials j))
  have spec (j) := Classical.choose_spec (law (trials j))
  refine ⟨es,?_,fun j => (spec j).1⟩
  intro j k same
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,y,diff⟩ := distinct j k ne
  apply diff
  exact ((spec j).2 c y).trans ((congrArg (fun e => response e c y) same).to_iff.trans
    ((spec k).2 c y).symm)

theorem lowerBound (response : X → C → Y → Prop) (trials : J → S)
    (law : ResponseLaw event body profile response) (distinct : Distinguishes profile trials) :
    ∃ es : J → X, Function.Injective es ∧ ∀ j, ∃ s, event s body (es j) := by
  obtain ⟨es,inj,occurs⟩ := selected event body profile response trials law distinct
  exact ⟨es,inj,fun j => ⟨trials j,occurs j⟩⟩

/-- When trials carry an additional environmental parameter we can
still compare any subfamily on which this parameter is fixed. -/
theorem controlled (environment : S → D) (response : X → D → C → Y → Prop)
    (trials : J → S) (common : D) (fixed : ∀ j, environment (trials j) = common)
    (law : ∀ s, ∃ e, event s body e ∧
      ∀ c y, profile s c y ↔ response e (environment s) c y)
    (distinct : Distinguishes profile trials) :
    ∃ es : J → X, Function.Injective es ∧ ∀ j, event (trials j) body (es j) := by
  apply selected (fun j => event (trials j)) body (fun j => profile (trials j))
    (fun e => response e common) id _ distinct
  intro j
  obtain ⟨e,hit,eq⟩ := law (trials j)
  rw [fixed j] at eq
  exact ⟨e,hit,eq⟩

/-- A causal interpretation of an affection. Both bodies are
distinct, and both act in the same exercised sufficient rule.
The order of arguments marks which body undergoes the event. -/
def contact (r : CausalAccount f) (date : S → W) (s : S) (x y e : X) :=
  event s x e ∧ x ≠ y ∧
    ∃ req, r.rule e req ∧ req x ∧ req y ∧ ∀ z, req z → r.exerts (date s) z e

theorem physical (r : CausalAccount f) (date : S → W) (s : S) :
    PhysicalAxiom f (contact event r date s) := by
  rintro x y e ⟨_,_,req,rule,hx,hy,_⟩ z (rfl|rfl)
  · exact r.produces _ _ rule _ hx
  · exact r.produces _ _ rule _ hy

theorem actual (r : CausalAccount f) (date : S → W) {s : S} {x y e : X}
    (hit : contact event r date s x y e) :
    f.holds (date s) x ∧ f.holds (date s) y ∧ f.holds (date s) e := by
  obtain ⟨_,_,req,rule,left,right,active⟩ := hit
  exact ⟨r.present _ _ _ (active x left),r.present _ _ _ (active y right),
    r.sufficient _ req rule _ active⟩

/-- Postulate III concerns what happens to the body itself.
Postulate VI reverses the direction: the external body receives
the effect. Compare dispositions for the very same target. -/
def received (r : CausalAccount f) (date : S → W) (s : S) (x e : X) :=
  ∃ y, contact event r date s x y e

def outward (r : CausalAccount f) (date : S → W) (s : S) (target result : X) :=
  contact event r date s target body result

/-- Under controlled conditions a distinct external profile requires
a distinct received disposition. The response law connecting them
is additional to the causal participation of both bodies. -/
theorem fromContact (r : CausalAccount f) (date : S → W)
    (environment : S → D) (response : X → D → X → X → Prop)
    (trials : J → S) (common : D) (fixed : ∀ j, environment (trials j) = common)
    (law : ∀ s, ∃ e, received event r date s body e ∧ ∀ t y,
      outward event body r date s t y ↔ response e (environment s) t y)
    (distinct : Distinguishes (outward event body r date) trials) :
    ∃ es : J → X, Function.Injective es ∧ ∀ j, repertoire event body (es j) ∧
      f.holds (date (trials j)) (es j) ∧
      ∃ y, y ≠ body ∧ f.cause body (es j) ∧ f.cause y (es j) := by
  obtain ⟨es,inj,occurs⟩ := controlled (received event r date) body
    (outward event body r date) environment response trials common fixed law distinct
  refine ⟨es,inj,?_⟩
  intro j
  obtain ⟨y,hit⟩ := occurs j
  have cause := physical event r date _ _ _ _ hit
  exact ⟨⟨trials j,hit.1⟩,(actual event r date hit).2.2,y,Ne.symm hit.2.1,
    cause _ (Or.inl rfl),cause _ (Or.inr rfl)⟩

end Ethica.Proofs.II.BodilyDispositions
