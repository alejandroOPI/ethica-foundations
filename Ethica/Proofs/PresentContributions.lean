import Ethica.Proofs.ExternalDuration

namespace Ethica.Proofs.II.PresentContributions
open I IdeaEvents DurationKnowledge

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {r : CausalAccount f} {event : X → X → Prop}
  {q : Scope f Nat} {now : Nat} {x : X}

/-- Keep all the sufficient rules actually exercised in an affection
with the body as an input. An additional rule in another world need
not remove any of this positive evidence. -/
def repeats (o : Observer i O) (r : CausalAccount f) (event : X → X → Prop) (v : W) :=
  ∀ e, event o.subject e → ∀ req, r.rule e req → req o.subject →
    (∀ z, req z → r.exerts o.now z e) → ∀ z, req z → r.exerts v z e

/-- Distinctions available to this mind beyond the exercised rules
of its current affections. -/
def extra (o : Observer i O) (r : CausalAccount f) (event : X → X → Prop) (v : W) :=
  repeats o r event v ∧ o.view (i.idea o.subject) o.now ≠ o.view (i.idea o.subject) v

/-- A source is still present but no longer contributes. Another
sufficient rule produces the same affection without that source.
The observer need only perceive the idea in the actual world. -/
def replacement (o : Observer i O) (r : CausalAccount f) (event : X → X → Prop) (v : W) :=
  ∃ e z, event o.subject e ∧ o.sees (i.idea e) ∧ f.holds v (i.idea e) ∧
    contributes i o.now z e ∧ f.holds v z ∧ ¬ r.exerts v z e ∧
    (∃ req, r.rule e req ∧ req o.subject ∧ req z ∧ ∀ y, req y → r.exerts o.now y e) ∧
    (∃ alt, r.rule e alt ∧ ¬ alt z ∧ ∀ y, alt y → r.exerts v y e)

theorem preserves (reg : Registration o r event) {v : W}
    (same : o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
    repeats o r event v :=
  fun e hit _ _ _ acts z part =>
    reg.stable _ e o.includes hit z (acts z part) v same

/-- Only the occurrence of the perceived effect and its contributors
needs to be transported. The evidence concerns the original rule,
even if the alternative has several sufficient rules. -/
theorem replacementIff (h : Ground f) (reg : Registration o r event) {v : W}
    (same : ∀ z, f.holds o.now z → f.holds v z) :
    replacement o r event v ↔ ¬ repeats o r event v := by
  constructor
  · rintro ⟨e,z,hit,_,_,_,_,gone,⟨req,law,body,part,acts⟩,_⟩ replay
    exact gone (replay e hit req law body acts z part)
  intro missing
  apply Classical.byContradiction
  intro none
  apply missing
  intro e hit req law body acts z part
  apply Classical.byContradiction
  intro gone
  have live := same e (r.sufficient e req law _ acts)
  obtain ⟨alt,rule,used⟩ := r.covers v e live
  have joint : input r o.now z e := ⟨req,law,part,acts⟩
  obtain ⟨_,_,_,_,_,dep⟩ := exercised r i h joint
  exact none ⟨e,z,hit,p12 o h reg _ o.includes e hit,
    (reg.dated _ _ o.includes hit v).mpr live,dep,same z dep.1,gone,
    ⟨req,law,body,part,acts⟩,alt,rule,fun key => gone (used z key),used⟩

/-- Exact separation of a physical change and an extra distinction.
No temporal variation premise enters this test. -/
theorem separates (h : Ground f) (reg : Registration o r event) {v : W}
    (same : ∀ z, f.holds o.now z → f.holds v z) :
    o.view (i.idea o.subject) o.now ≠ o.view (i.idea o.subject) v ↔
      replacement o r event v ∨ extra o r event v := by
  rw [replacementIff h reg same]
  constructor
  · intro diff
    by_cases yes : repeats o r event v
    · exact Or.inr ⟨yes,diff⟩
    exact Or.inl yes
  · exact fun cases eq => cases.elim (fun no => no (preserves reg eq)) (fun more => more.2 eq)

/-- A sufficient structural restriction on rules. Only inputs of
actual joint exercises must occur in every rule for the effect. -/
def required (o : Observer i O) (r : CausalAccount f) (event : X → X → Prop) :=
  ∀ e, event o.subject e → ∀ req, r.rule e req → req o.subject →
    (∀ z, req z → r.exerts o.now z e) → ∀ alt, r.rule e alt → ∀ z, req z → alt z

theorem noReplacement (fixed : required o r event) (v : W) :
    ¬ replacement o r event v := by
  rintro ⟨e,z,hit,_,_,_,_,_,⟨req,law,body,part,acts⟩,alt,rule,miss,_⟩
  exact miss (fixed e hit req law body acts alt rule z part)

/-- Agreement on the inventory preserves every actual exercise
involving the body whenever its inputs are indispensable. -/
theorem repeatsAt (h : Ground f) (reg : Registration o r event)
    (aligned : ∀ v z, q.present z v now ↔ f.holds v z)
    (fixed : required o r event)
    (v : W) (same : snapshot q now o.now = snapshot q now v) :
    repeats o r event v := by
  have keep (z) (here : f.holds o.now z) : f.holds v z :=
    (aligned v z).mp (Eq.mp (congrFun same z) ((aligned _ _).mpr here))
  exact Classical.byContradiction fun no =>
    noReplacement fixed v ((replacementIff h reg keep).mpr no)

/-- If the mind draws only on the actual joint exercises, and their
inputs are indispensable, derive the information bound used by both
II.30 and II.31. All present sources may be visible. -/
theorem limited (h : Ground f) (reg : Registration o r event)
    (aligned : ∀ v z, q.present z v now ↔ f.holds v z)
    (fixed : required o r event)
    (access : ∀ v, repeats o r event v →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (v : W) (same : snapshot q now o.now = snapshot q now v) :
    o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v :=
  access v (repeatsAt h reg aligned fixed v same)

/-- Even pooling all the actual exercises leaves a disagreement
on every sufficiently late date. No hypothesis limits the observer’s
full view. This concerns evidence from the affections themselves. -/
theorem unanswered (h : Ground f) (reg : Registration o r event)
    (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n) (d : Dating i q)
    (aligned : ∀ v z, q.present z v now ↔ f.holds v z)
    (mode : ModeWithGap q x) (here : q.present x o.now now)
    (renew : renewal q x o.now now) (ending : canExpire q x o.now now)
    (fixed : required o r event) :
    ∃ b, now < b ∧ ∀ n, b ≤ n →
      ∃ v, snapshot q now o.now = snapshot q now v ∧ repeats o r event v ∧
        (∀ y, o.sees y → f.holds v y) ∧ q.present x o.now n ≠ q.present x v n := by
  obtain ⟨_,_,b,late,both⟩ := fromOneEnd h laws live d mode here renew ending
    (report := snapshot q now) (fun _ eq => eq)
  refine ⟨b,late,fun n after => ?_⟩
  obtain ⟨v,same,diff⟩ := Profiles.unsettled.mp (both n after).unsettled
  refine ⟨v,same,repeatsAt h reg aligned fixed v same,?_,diff⟩
  rintro y ⟨_,_,_,known⟩
  exact (aligned v y).mp (Eq.mp (congrFun same y) ((aligned _ _).mpr (known _ rfl)))

/-- Without either restriction, any successful forecast of a late
date has a specific cost. The alternative disagrees at that very
date and every present individual remains in place. -/
theorem price (h : Ground f) (reg : Registration o r event) (laws : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) (d : Dating i q)
    (aligned : ∀ v z, q.present z v now ↔ f.holds v z)
    (mode : ModeWithGap q x) (here : q.present x o.now now)
    (renew : renewal q x o.now now) (ending : canExpire q x o.now now) :
    ∃ b, now < b ∧ ∀ n, b ≤ n →
      Profiles.Settled (o.view (i.idea o.subject)) (fun v => q.present x v n) o.now →
      ∃ v, snapshot q now o.now = snapshot q now v ∧
        q.present x o.now n ≠ q.present x v n ∧
        (replacement o r event v ∨ extra o r event v) := by
  obtain ⟨_,_,b,late,both⟩ := fromOneEnd h laws live d mode here renew ending
    (report := snapshot q now) (fun _ eq => eq)
  refine ⟨b,late,fun n after known => ?_⟩
  obtain ⟨v,same,diff⟩ := Profiles.unsettled.mp (both n after).unsettled
  have keep (z) (yes : f.holds o.now z) : f.holds v z :=
    (aligned v z).mp (Eq.mp (congrFun same z) ((aligned _ _).mpr yes))
  exact ⟨v,same,diff,(separates h reg keep).mp fun eq => diff (known v eq)⟩

end Ethica.Proofs.II.PresentContributions
