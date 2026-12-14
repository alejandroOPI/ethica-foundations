import Ethica.Proofs.BodyVariation
import Ethica.Proofs.Association
import Ethica.Proofs.PowerVariation

namespace Ethica.Proofs.V

open I II

variable {X A W : Type} {f : Frame X A W} {i : Ideas f} {r : CausalAccount f}

/-- The register classifies types of affections independently of their
dates. No observer, active thought or living body is required at a date. -/
structure Register (X W : Type) where
  body : X
  date : Nat → W
  mode : X → Prop

namespace Register

variable (s : Register X W) (i : Ideas f) (r : CausalAccount f)

/-- One direction of the dating condition of II.8C, restricted to
the designated ideas of affections. The referent is e, not the
external thing presented by means of e. -/
def sound := ∀ e, s.mode e → ∀ n,
  f.holds (s.date n) (i.idea e) → f.holds (s.date n) e

/-- Apply II.8C on the chosen calendar. Only modes of this
body have to agree with the scope at the dates being tested. -/
theorem ofDating {q : Scope f Nat} (d : Dating i q) (w : W)
    (finite : ∀ e, s.mode e → ModeWithGap q e)
    (align : ∀ e, s.mode e → ∀ n,
      (f.holds (s.date n) (i.idea e) → q.present (i.idea e) w n) ∧
      (q.present e w n → f.holds (s.date n) e)) : s.sound i := by
  intro e hit n here
  have dated := (d.realized e (finite e hit) w n).mp ((align e hit n).1 here)
  apply (align e hit n).2
  simpa only [i.faithful] using d.sound _ _ _ dated

/-- The static bearer condition used in II.13. A possible cause
of an event need not occur in all its sufficient rules. -/
def required := III.PowerVariation.requiresBody r s.body s.mode

theorem ofVariation
    (law : BodyVariation.required i r (fun b e => b = s.body ∧ s.mode e)) :
    s.sound i ∧ s.required r :=
  ⟨fun _ hit n => ((law _ _ ⟨rfl,hit⟩).1 (s.date n)).mp,
   fun _ hit => (law _ _ ⟨rfl,hit⟩).2⟩

/-- A current idea of an affection assigned to this body. -/
def affirmation (n : Nat) (e : X) :=
  s.mode e ∧ f.holds (s.date n) (i.idea e)

/-- The positive exercise in III.11 suffices for affirmation. A
thought lost in a comparison only gives this at the earlier date. -/
theorem ofThought {O T : Type} {o : Observer i O} {d : Trials o T} {n : Nat} {y : X}
    (same : ∀ t, d.date t = s.date n)
    (thought : III.PowerVariation.thinking d r s.mode y) : ∃ e, s.affirmation i n e := by
  obtain ⟨⟨e,mode,rfl⟩,t,exercise⟩ := thought
  exact ⟨e,mode,by rw [← same t]; exact III.PowerVariation.occurs exercise⟩

/-- II.17S. The content relation says what is presented as present.
The exclusion result is uniform even if content is overinclusive. -/
def image (content : Nat → X → X → Prop) (n : Nat) (x : X) :=
  ∃ e, s.affirmation i n e ∧ content n e x

/-- II.18S. Allow a finite chain of associations to recall further
companions at the same date, with no new external encounter. -/
inductive Evoked (seen : Nat → X → Prop) (n : Nat) : X → Prop
  | start {x} : seen n x → Evoked seen n x
  | next {x y} : Evoked seen n x → Stored seen x y n → Evoked seen n y

def recollection (seen : Nat → X → Prop) (n : Nat) (y : X) :=
  ∃ x, Evoked seen n x ∧ Stored seen x y n

theorem seed {seen : Nat → X → Prop} {n : Nat} {x : X}
    (hit : Evoked seen n x) : ∃ y, seen n y := by
  induction hit with
  | start now => exact ⟨_,now⟩
  | next _ _ ih => exact ih

theorem fromHistory {seen : Nat → X → Prop} {n : Nat} {x : X}
    (hit : Recalled seen (fun _ _ => True) n x) : recollection seen n x := by
  obtain ⟨cue,now,stored⟩ := hit
  exact ⟨cue,.start (III.fresh now),stored⟩

/-- The exact obstruction to recovering an exercised contribution.
If the event actually occurs, every rule firing on this occasion
must omit the body for recovery to fail. -/
theorem unsupportedIff (n : Nat) (e : X) :
    ¬ IdeaEvents.input r (s.date n) s.body e ↔
    ¬ f.holds (s.date n) e ∨
      ((∃ req, r.rule e req ∧ ∀ z, req z → r.exerts (s.date n) z e) ∧
       ∀ req, r.rule e req → (∀ z, req z → r.exerts (s.date n) z e) → ¬ req s.body) := by
  constructor
  · intro missing
    by_cases now : f.holds (s.date n) e
    · exact .inr ⟨r.covers _ _ now,fun req law acts own => missing ⟨req,law,own,acts⟩⟩
    · exact .inl now
  · rintro bad ⟨req,law,own,acts⟩
    exact bad.elim (fun gone => gone (r.sufficient _ _ law _ acts))
      (fun h => h.2 req law acts own)

variable {i r} {n : Nat} {e : X}

theorem contribution (dates : s.sound i) (needs : s.required r)
    (hit : s.affirmation i n e) : IdeaEvents.input r (s.date n) s.body e := by
  obtain ⟨req,law,acts⟩ := r.covers _ _ (dates _ hit.1 n hit.2)
  exact ⟨req,law,needs _ hit.1 _ law,acts⟩

/-- The aspect under which an affection indicates the constitution
of its own bearer in V.34. This says nothing about an outside cause. -/
def indicates (i : Ideas f) (_ : Nat) (e x : X) :=
  IncludesNature f e x ∧ IdeaOrder f i (i.idea x) (i.idea e)

theorem ownImage (a4 : A4 f) (dates : s.sound i) (needs : s.required r) (n : Nat) :
    s.image i (indicates i) n s.body ↔ ∃ e, s.affirmation i n e := by
  constructor
  · rintro ⟨e,hit,_⟩
    exact ⟨e,hit⟩
  rintro ⟨e,hit⟩
  obtain ⟨req,law,own,_⟩ := s.contribution dates needs hit
  have edge := r.produces _ _ law _ own
  exact ⟨e,hit,natureOfCause a4 edge,p7Edge a4 i edge⟩

end Register

open Register

/-- V.21. Recover a present bodily input even when the only current
idea is that of a remote cue. No trace-to-life implication is used. -/
theorem p21 (s : Register X W) (dates : s.sound i) (needs : s.required r)
    (content : Nat → X → X → Prop) {n : Nat} {x : X}
    (hit : s.image i content n x ∨ recollection (s.image i content) n x) :
    f.holds (s.date n) s.body ∧
      ∃ e, s.affirmation i n e ∧ IdeaEvents.input r (s.date n) s.body e := by
  have now : ∃ y, s.image i content n y := by
    rcases hit with image | ⟨_,chain,_⟩
    · exact ⟨_,image⟩
    · exact seed chain
  obtain ⟨_,e,idea,_⟩ := now
  obtain ⟨req,law,own,acts⟩ := s.contribution dates needs idea
  exact ⟨r.present _ _ _ (acts _ own),e,idea,req,law,own,acts⟩

/-- V.34. Isolate the clause of the general definition of affects
used in the demonstration. Whether a proposed account of passion
supplies this current affirmation is a separate obligation. -/
theorem p34 (s : Register X W) (a4 : A4 f) (dates : s.sound i) (needs : s.required r)
    (passion : Nat → Prop)
    (affirms : ∀ n, passion n → ∃ e, s.affirmation i n e) :
    ∀ n, passion n → f.holds (s.date n) s.body := by
  intro n hit
  have image := (s.ownImage a4 dates needs n).mpr (affirms n hit)
  exact (p21 s dates needs (indicates i) (.inl image)).1

end Ethica.Proofs.V
