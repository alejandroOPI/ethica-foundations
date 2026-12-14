import Ethica.Proofs.IntellectualContent

namespace Ethica.Proofs.I.DeterminateThought

variable {X A W C K : Type} {f : Frame X A W} {d : Presentation X A C}

/-- Inspect the way a content is presented, e.g. as understanding
or desiring an object. No bound on the range of objects is needed. -/
def agreesOn (shows : C → K → Prop) (c y : C) :=
  ∀ k, shows c k ↔ shows y k

def identifiesMode (f : Frame X A W) (d : Presentation X A C)
    (g : X) (shows : C → K → Prop) (c : C) :=
  ∀ x w, f.holds w x → agreesOn shows c (d.thing x) → ModeOf f x g

/-- Exactly which observations suffice to classify every actual
bearer? Even if several modes agree, confusion with the unique
substance is the only obstacle. The criterion is meaningful
also when the observation is impossible, so require a witness when
using the result to infer that a mode exists. -/
theorem criterion (h : Ground f) {g : X} (r : Root f g)
    (shows : C → K → Prop) (c : C) :
    identifiesMode f d g shows c ↔ ¬ agreesOn shows c (d.thing g) := by
  constructor
  · intro all same
    obtain ⟨w,here⟩ := h.realized r.1.1.1
    exact (all g w here same).2.1 rfl
  intro diff x _ _ same
  rcases h.classification x with sub | ⟨t,mode⟩
  · exact (diff (r.1.2 x sub ▸ same)).elim
  · exact r.1.2 t mode.1 ▸ mode

/-- Project only the two operations in question. If the whole
admits the first, some aspect admits it. A second operation co-present
under that same aspect is available in the whole. No presentation of
the substance has to be identical to an aspect. -/
def Transfer (f : Frame X A W) (d : Presentation X A C) (shows : C → K → Prop) (i j : K) :=
  ∀ s, Substance f s → shows (d.thing s) i →
    ∃ a, shows (d.aspect s a) i ∧ (shows (d.aspect s a) j → shows (d.thing s) j)

theorem locate (h : Ground f) (shows : C → K → Prop) {c : C} (real : InNature f d c)
    {i j : K} (yes : shows c i) (no : ¬ shows c j) (via : Transfer f d shows i j)
    (whole : ∀ s, Substance f s → ∀ a, f.has s a →
      shows (d.aspect s a) i → shows (d.aspect s a) j) :
    ∃ g, Root f g ∧ identifiesMode f d g shows c ∧
      ∃ x w, f.holds w x ∧ c = d.thing x ∧ ModeOf f x g ∧
        ¬ Substance f x ∧ ∀ thought : A, UnderAttribute f x thought := by
  let known := fun x => (∃ w, f.holds w x) ∧ shows (d.thing x) i
  let field := fun x a => shows (d.aspect x a) i ∧ (shows (d.aspect x a) j → shows (d.thing x) j)
  obtain ⟨g,r,range⟩ := Intellect.directRange h id field known
    (fun _ tested => tested.1) (fun x tested sub => via x sub tested.2)
  have test : identifiesMode f d g shows c := by
    intro x w here same
    rcases (range x ⟨⟨w,here⟩,(same i).mp yes⟩).2 with ⟨eq,⟨a,access⟩,has,_⟩ | mode
    · change x = g at eq
      subst x
      exact (no ((same j).mpr (access.2 (whole g r.1.1.1 a (has a access) access.1)))).elim
    · exact mode.1
  refine ⟨g,r,test,?_⟩
  obtain ⟨x,w,here,item | ⟨sub,a,attr,item⟩⟩ := real
  · have mode := test x w here (item ▸ fun _ => Iff.rfl)
    exact ⟨x,w,here,item,mode,fun sub => mode.2.1 (r.1.2 x sub),
      fun a => ⟨g,.via mode.2.2.2 (.self _),mode.1,r.1.1.2.1 a⟩⟩
  · subst c
    exact (no (whole x sub a attr yes)).elim

end Ethica.Proofs.I.DeterminateThought
