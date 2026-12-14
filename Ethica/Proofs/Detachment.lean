import Ethica.Proofs.Social
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.V

open PartIII Affect

variable {T P X F : Type}

namespace Context

variable (c : Context T P X) (x : X) (s : T → Prop) (join : T → P → Prop)

/-- A present conflict involving at least one selected attachment.
The rival can lie outside the selection. -/
def fluctuation := ∃ a b, c.love x a ∧ c.hate x b ∧ (s a ∨ s b)

/-- Only edit the accompanying thoughts of the selected feelings.
New thoughts need not present any cause. -/
def rejoin : Context T P X := { c with
  withIdea := fun a p =>
    (c.withIdea a p ∧ ¬ (s a ∧ c.presents p x)) ∨ (s a ∧ join a p) }

/-- This criterion also handles a failed separation, when a new
description presents the very same cause. -/
theorem remaining (a : T) :
    (c.rejoin x s join).cause x a ↔
      (c.cause x a ∧ ¬ s a) ∨ (s a ∧ ∃ p, join a p ∧ c.presents p x) := by
  constructor
  · rintro ⟨p, ⟨old, keep⟩ | ⟨selected, new⟩, refers⟩
    · exact Or.inl ⟨⟨p, old, refers⟩, fun ha => keep ⟨ha, refers⟩⟩
    · exact Or.inr ⟨selected, p, new, refers⟩
  · rintro (⟨⟨p, old, refers⟩, skip⟩ | ⟨selected, p, new, refers⟩)
    · exact ⟨p, Or.inl ⟨old, fun both => skip both.1⟩, refers⟩
    · exact ⟨p, Or.inr ⟨selected, new⟩, refers⟩

end Context

/-- V.2. Exactly the untouched attachments survive. No live opposition
toward this object can still use one of the separated feelings. -/
theorem p2 (c : Context T P X) (x : X) (s : T → Prop) (join : T → P → Prop)
    (other : ∀ a p, s a → join a p → ¬ c.presents p x) :
    let d := c.rejoin x s join
    (∀ a, d.love x a ↔ c.love x a ∧ ¬ s a) ∧
    (∀ a, d.hate x a ↔ c.hate x a ∧ ¬ s a) ∧
    ¬ d.fluctuation x s := by
  have cut (a) : (c.rejoin x s join).cause x a ↔ c.cause x a ∧ ¬ s a := by
    rw [Context.remaining]
    exact ⟨fun h => h.elim id (fun ⟨ha, p, added, same⟩ =>
      (other a p ha added same).elim), Or.inl⟩
  have applies (positive : Bool) :=
    ((III.p48 c (c.rejoin x s join) x positive (fun _ => Iff.rfl)).2.2.2 s (fun t _ => cut t)).1
  refine ⟨applies true,applies false,?_⟩
  · rintro ⟨a, b, love, hate, involved⟩
    exact involved.elim ((cut a).mp love.2).2 ((cut b).mp hate.2).2

/-- The cost of reading the destruction as global. There can be no
surviving attachment precisely when the selection covers every support. -/
theorem allGone (c : Context T P X) (x : X) (s : T → Prop) (join : T → P → Prop)
    (other : ∀ a p, s a → join a p → ¬ c.presents p x) :
    let d := c.rejoin x s join
    (¬ ∃ a, d.love x a ∨ d.hate x a) ↔
      ∀ a, (c.joy a ∨ c.sadness a) → c.cause x a → s a := by
  obtain ⟨love, hate, _⟩ := p2 c x s join other
  constructor
  · intro none a sign cause
    apply Classical.byContradiction
    intro skip
    cases sign with
    | inl h => exact none ⟨a, Or.inl ((love a).mpr ⟨⟨h, cause⟩, skip⟩)⟩
    | inr h => exact none ⟨a, Or.inr ((hate a).mpr ⟨⟨h, cause⟩, skip⟩)⟩
  · rintro covers ⟨a, h | h⟩
    · obtain ⟨⟨joy, cause⟩, skip⟩ := (love a).mp h
      exact skip (covers a (Or.inl joy) cause)
    · obtain ⟨⟨pain, cause⟩, skip⟩ := (hate a).mp h
      exact skip (covers a (Or.inr pain) cause)

/-- For the connection with III, use the feature model's feelings as
tokens. In this instance each idea names one object. -/
def ofEncounter (e : III.Encounter X F) (n : Nat) : Context Affect X X where
  joy a := 0 < a.joy
  sadness a := 0 < a.pain
  withIdea a x := e.response n x a ∧ e.credits n x a
  presents := Eq

theorem matching (e : III.Encounter X F) (n : Nat) (y : X) :
    ((∃ a, (ofEncounter e n).love y a) ↔ e.love n y) ∧
    ((∃ a, (ofEncounter e n).hate y a) ↔ e.hate n y) := by
  constructor <;> constructor
  · rintro ⟨a, pos, x, ⟨response, credit⟩, (rfl : x = y)⟩
    exact ⟨a, response, credit, pos⟩
  · rintro ⟨a, response, credit, pos⟩
    exact ⟨a, pos, y, ⟨response, credit⟩, rfl⟩
  · rintro ⟨a, pos, x, ⟨response, credit⟩, (rfl : x = y)⟩
    exact ⟨a, response, credit, pos⟩
  · rintro ⟨a, response, credit, pos⟩
    exact ⟨a, pos, y, ⟨response, credit⟩, rfl⟩

/-- Apply the operation just to the recalled joy. The direct hatred
remains. Other reasons for loving this object are left open. -/
theorem resolveResemblance (e : III.Encounter X F) {x y : X} {f : F} {t n k : Nat}
    (strength : 0 < k) (earlier : t < n) (original : e.seen t x)
    (pleasant : e.felt t (positive k)) (similar : e.feature x f ∧ e.feature y f)
    (present : e.seen n y) (sad : e.felt n (negative k))
    (direct : e.credits n y (negative k))
    (transfer : e.evokes n y (positive k) → e.credits n y (positive k))
    (different : x ≠ y) :
    let c := ofEncounter e n
    let s := fun a => a = positive k
    let d := c.rejoin y s (fun _ p => p = x)
    c.fluctuation y s ∧ ¬ d.fluctuation y s ∧
      (∃ a, d.hate y a) ∧ d.love x (positive k) := by
  obtain ⟨hate, _, hit⟩ := III.featureConflict e strength earlier original pleasant similar present sad direct transfer
  have cut := p2 (ofEncounter e n) y (fun a => a = positive k) (fun _ p => p = x)
    (fun _ _ _ eq same => different (eq.symm.trans same))
  obtain ⟨b, hb⟩ := (matching e n y).2.mpr hate
  have love : (ofEncounter e n).love y (positive k) :=
    ⟨strength, y, ⟨Or.inr hit, transfer hit⟩, rfl⟩
  refine ⟨⟨_, _, love, hb, Or.inl rfl⟩, cut.2.2, ⟨b, (cut.2.1 b).mpr ⟨hb, ?_⟩⟩,
    strength, x, Or.inr ⟨rfl, rfl⟩, rfl⟩
  rintro rfl
  exact Nat.lt_irrefl 0 hb.1

end Ethica.Proofs.V
