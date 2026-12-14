import Ethica.Proofs.Association

namespace Ethica.Proofs.III

open PartIII Affect

variable {X A W F S O : Type} {f : I.Frame X A W} {i : II.Ideas f} {m : II.Mind i}

/-- The object and the date attributed to it are distinct cues.
The index n of the act of imagining is independent of that date. -/
abbrev Impressions (X : Type) := Nat → (X ⊕ Int) ⊕ Affect → Prop

def dated (x : X) (presented : Prop) (date : Option Int) : X ⊕ Int → Prop
  | .inl y => presented ∧ y = x
  | .inr t => date = some t

def focus (image : X ⊕ Int → Prop) : X ⊕ Int → Prop
  | .inl x => image (.inl x)
  | .inr _ => False

theorem stripDate (x : X) (presented : Prop) (date : Option Int) :
    focus (dated x presented date) = dated x presented none := by
  funext z
  cases z with
  | inl => rfl
  | inr => simp [focus, dated]

def paired (h : Impressions X) (n : Nat) (cue : X ⊕ Int) (a : Affect) :=
  ∃ k, k < n ∧ h k (.inl cue) ∧ h k (.inr a)

theorem dateEffect (h : Impressions X) (n : Nat) (x : X) (presented : Prop)
    (date : Option Int) (a : Affect) :
    stirred h n (dated x presented date) a ↔
      (presented ∧ paired h n (.inl x) a) ∨
      ∃ t, date = some t ∧ paired h n (.inr t) a := by
  rw [(featureHistory h n _ _).1]
  constructor
  · rintro ⟨cue, k, active, prior, pair⟩
    cases cue with
    | inl y =>
      obtain ⟨yes,rfl⟩ := active
      exact Or.inl ⟨yes, k, prior, pair⟩
    | inr t => exact Or.inr ⟨t, active, k, prior, pair⟩
  · rintro (⟨yes, k, prior, pair⟩ | ⟨t, eq, k, prior, pair⟩)
    · exact ⟨.inl x, k, ⟨yes,rfl⟩, prior, pair⟩
    · exact ⟨.inr t, k, eq, prior, pair⟩

/-- Exactly when adding the accompanying idea of time leaves the
isolated image's repertoire of recalled affects unchanged. -/
theorem recalledDate (ground : I.Ground f) {record excluded : Nat → X → Prop}
    {x e : X} {start : Nat} (entry : record start e) (event : m.event m.body e)
    (joint : f.cause m.body e ∧ f.cause x e) (length : Nat)
    (clear : ∀ k, k ≤ length → ¬ excluded (start+k) x) (h : Impressions X) :
    let n := start + length
    let response := fun date => stirred h n (dated x (II.Appears m record excluded n x) date)
    (∀ date, stirred h n (focus (dated x (II.Appears m record excluded n x) date)) =
      paired h n (.inl x)) ∧
    response none = paired h n (.inl x) ∧
      ∀ t, response (some t) = response none ↔
        ∀ a, paired h n (.inr t) a → paired h n (.inl x) a := by
  intro n response
  have appears : II.Appears m record excluded n x :=
    (II.appearanceReport m ground entry event joint length clear).1 length (Nat.le_refl _)
  have isolated : response none = paired h n (.inl x) := by
    funext a
    apply propext
    simp [response, dateEffect, appears]
  refine ⟨fun date => ?_, isolated, fun t => ?_⟩
  · rw [stripDate]
    exact isolated
  rw [isolated]
  constructor
  · intro eq a came
    have yes : response (some t) a := (dateEffect _ _ _ _ _ _).mpr (Or.inr ⟨t, rfl, came⟩)
    exact eq ▸ yes
  · intro covers
    funext a
    apply propext
    rw [show response (some t) a ↔ _ from dateEffect _ _ _ _ _ _]
    constructor
    · rintro (⟨_, yes⟩ | ⟨_, eq, yes⟩)
      · exact yes
      · cases eq
        exact covers _ yes
    · exact fun yes => Or.inl ⟨appears, yes⟩

/-- A binary judgment concerns a good event. Recalling its occurrence
is joyful, its failure painful. The date is relative to the present. -/
def forecast (outcome : Bool) : Affect := if outcome then positive 1 else negative 1

def anticipation (j : II.Judgment S O Bool) (s : S) (date : Int) (outcome : Bool)
    (h : Nat → F ⊕ (Int × Affect) → Prop) (n : Nat) (image : F → Prop) :=
  date ≠ 0 ∧ stirred h n image (date, forecast outcome) ∧
  II.Candidates j (j.signal s) outcome ∧ II.Candidates j (j.signal s) (!outcome)

theorem alternatives (j : II.Judgment S O Bool) (s : S) (b : Bool) :
    II.CanDoubt j s ↔ II.Candidates j (j.signal s) b ∧ II.Candidates j (j.signal s) (!b) := by
  constructor
  · rintro ⟨v, possible, ne⟩
    obtain ⟨t, same, answer⟩ := j.supported s
    have yes : II.Candidates j (j.signal s) (j.interpret (j.signal s)) := ⟨t,same.symm,answer.symm⟩
    generalize j.interpret (j.signal s) = z at yes ne
    cases b <;> cases z <;> cases v <;> first | exact ⟨possible, yes⟩ | exact ⟨yes, possible⟩ | exact (ne rfl).elim
  · rintro ⟨yes,no⟩
    by_cases same : b = j.interpret (j.signal s)
    · exact ⟨!b, no, by rw [← same]; cases b <;> decide⟩
    · exact ⟨b, yes, same⟩

/-- Each object can be an incidental cue for hope (true) or fear
(false) exactly when the dated event is open to doubt. -/
theorem recalledForecast (j : II.Judgment S O Bool) (s : S) (date : Int) (x : F) (outcome : Bool) :
    (∃ h n, anticipation j s date outcome h n (fun y => y = x) ∧
      ¬ anticipation j s date outcome h n (fun _ => False) ∧
      ¬ probe h n (fun y => y = x) n (.inr (date, forecast outcome))) ↔
    date ≠ 0 ∧ II.CanDoubt j s := by
  constructor
  · rintro ⟨_, _, ⟨time, _, both⟩, _⟩
    exact ⟨time, (alternatives j s outcome).mpr both⟩
  · rintro ⟨time, doubt⟩
    obtain ⟨h, triggered, absent, indirect⟩ := arbitraryCue x (date,forecast outcome)
    exact ⟨h, 1, ⟨time, triggered, (alternatives j s outcome).mp doubt⟩,
      fun also => absent also.2.1, indirect⟩

theorem certain (j : II.Judgment S O Bool) (s : S) (clear : II.ClearAt j s)
    (date : Int) (outcome : Bool) (h : Nat → F ⊕ (Int × Affect) → Prop)
    (n : Nat) (image : F → Prop) : ¬ anticipation j s date outcome h n image :=
  fun yes => ((II.certaintyReport j s).mp clear).2.1 ((alternatives j s outcome).mpr yes.2.2)

end Ethica.Proofs.III
