import Ethica.Proofs.Peril
import Ethica.Proofs.Echo

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type} {k n : Nat}

/-- An intention to act can coexist with an intention to refrain.
An effort prevails weakly if no competing effort is stronger. -/
structure RivalEfforts (X : Type) where
  scenes : Responses X
  act : Means scenes.pleasant
  abstain : Means scenes.painful
  actBack : act.analyzed
  abstainBack : abstain.analyzed
  alarm : Peril scenes.painful
  specified : ∀ u, act.serves true u → HEq u alarm.cue
  distinct : ∀ u, abstain.serves false u → u ≠ alarm.cue

def RivalEfforts.engaged (r : RivalEfforts X) (b : Bool) :=
  if b then r.act.tries true else r.alarm.restraint r.abstain

def RivalEfforts.prevails (r : RivalEfforts X) (force : Bool → Nat) (b : Bool) :=
  r.engaged b ∧ ∀ alt, r.engaged alt → force alt ≤ force b

def pull (love : Bool) (k n : Nat) :=
  share k love (if love then positive n else negative n)

def strength (love : Bool) (k n risk s : Nat) (b : Bool) :=
  (scale s (if b then pull love k n else negative risk)).desire

theorem pullSize (love : Bool) (k n : Nat) : (pull love k n).desire = k*n := by
  cases love <;> simp [pull, share, scale, toward, positive, negative, reverse, desire]

theorem outranks (love : Bool) (k n risk : Nat) (sensitive : 0 < s) :
    (strength love k n risk s false < strength love k n risk s true ↔ risk < k*n) ∧
    (strength love k n risk s true < strength love k n risk s false ↔ k*n < risk) := by
  have rank (x y : Affect) : (scale s x).desire < (scale s y).desire ↔ x.desire < y.desire := by
    refine ⟨?_, scaledDesire sensitive _ _⟩
    simp only [scale, desire, ← Nat.mul_add, Nat.mul_lt_mul_left sensitive]
    exact id
  have riskSize : (negative risk).desire = risk := Nat.zero_add _
  change ((scale s (negative risk)).desire < (scale s (pull love k n)).desire ↔ _) ∧
    ((scale s (pull love k n)).desire < (scale s (negative risk)).desire ↔ _)
  rw [rank, rank, pullSize, riskSize]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- In the friendly case the contemplated act benefits the other.
In the hostile case it harms them. The feared cost to oneself is
assumed avoidable by refraining. -/
theorem scaledConflict (r : RivalEfforts X) (love : Bool) (care : 0 < k) (intensity : 0 < n)
    (risk : Nat) (sensitive : 0 < s)
    (respond : seeks (pull love k n) → r.scenes.pleasant.gain)
    (route : r.act.imagined true)
    (expects : r.scenes.pleasant.a.Entity → Affect → Prop)
    (possible : ∀ u, r.act.serves true u → ∃ a, expects u a)
    (forecast : ∀ u, r.act.serves true u → ∀ a, expects u a →
      a = if love then positive n else negative n)
    (feared : 0 < risk → r.alarm.preventable r.abstain) :
    let force := strength love k n risk s
    r.act.aims true expects (approves love) ∧
    (r.prevails force true ↔ risk ≤ k*n) ∧
    (r.prevails force false ↔ k*n ≤ risk) := by
  have draw : seeks (pull love k n) := by
    cases love
    · exact hatedChange care n intensity
    · exact (lovedChange care n intensity).1
  have yes : r.engaged true := (representedMeans _ r.actBack true (respond draw) route).2
  have no (positive : 0 < risk) : r.engaged false :=
    r.alarm.plan _ (feared positive) r.abstainBack
  have pos := Nat.mul_pos care intensity
  obtain ⟨forward, backward⟩ := outranks love k n risk sensitive
  intro force
  refine ⟨r.act.aimsAt yes expects _ possible ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro u eligible a result
    rw [forecast u eligible a result]
    cases love <;> exact intensity
  · intro wins
    exact Nat.le_of_not_gt fun more =>
      Nat.not_lt_of_ge (wins.2 false (no (by omega))) (backward.mpr more)
  · intro safe
    refine ⟨yes, ?_⟩
    rintro (_ | _) _
    · exact Nat.le_of_not_gt fun less => Nat.not_lt_of_ge safe (backward.mp less)
    · exact Nat.le_refl _
  · intro wins
    exact Nat.le_of_not_gt fun more => Nat.not_lt_of_ge (wins.2 true yes) (forward.mpr more)
  · intro dangerous
    refine ⟨no (by omega), ?_⟩
    rintro (_ | _) _
    · exact Nat.le_refl _
    · exact Nat.le_of_not_gt fun less => Nat.not_lt_of_ge dangerous (forward.mp less)

/-- The observer shares the beloved's pain in the reciprocal
response and traces that response to the initiator. -/
noncomputable def reflectedHostility (beloved other : X) (suspects similar : X → Prop)
    (care : Nat) (d : Rehearsal) : Affect := by
  classical
  exact if similar beloved then
    directed (fun x => suspects x ∧ similar x) other
      (share care true (directed suspects other d.response))
    else ⟨0,0⟩

theorem transmissionIff (care : 0 < k) (beloved other : X)
    (d : Rehearsal) (suspects similar : X → Prop) :
    avoids (reflectedHostility beloved other suspects similar k d) ↔
      similar beloved ∧ similar other ∧ soleSource suspects other ∧ avoids d.observed := by
  classical
  by_cases yes : similar beloved
  · simp only [reflectedHostility, yes, ite_true, directedIff, share, toward,
      (signs care _).2, (imitationDisplay d.toDisplay d.alike d.accurate d.openMarks).2.1, true_and]
    refine ⟨fun h => ⟨h.1.1.2, h.2⟩, ?_⟩
    rintro ⟨alike, unique, hurt⟩
    exact ⟨⟨⟨unique.1, alike⟩, fun x h => unique.2 x h.1⟩, unique, hurt⟩
  · simp [reflectedHostility, yes, avoids]

theorem soleBlame (care : 0 < k) (beloved other : X)
    (similar : X → Prop) (likeBeloved : similar beloved) (likeOther : similar other)
    (d : Rehearsal) (ascribed : X → Prop) (hated : (withCauses d.observed ascribed).hate beloved ())
    (r : Account X) (noDeed : r.unearned) (link : r.traced beloved) (two : r.between beloved other) :
    let reply := directed r.names other d.response
    avoids reply ∧ 0 < (share k true reply).pain ∧
      avoids (reflectedHostility beloved other r.names similar k d) := by
  intro reply
  have hostile := (d.depicted.direction d.shown).2.2.2.mp hated.1
  have returned : avoids reply := (accountHatred d beloved other _ hated r noDeed link two).2
  have more := (weightedSympathy care ⟨0,0⟩ reply).2.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) returned)
  have unique := ((directedIff _ _ _).mp returned).1
  exact ⟨returned, Nat.lt_of_le_of_lt (Nat.zero_le _) more,
    (transmissionIff care _ _ _ _ _).mpr ⟨likeBeloved, likeOther, unique, hostile⟩⟩

/-- The observer considers explanations of the beloved's reaction.
Only sources still regarded as similar accompany the observer's own
feeling on this reading. -/
def Testimony.relay {d : Rehearsal} {beloved other : X} (r : Testimony d beloved other) (similar : X → Prop) : Explanation X where
  Thought := X
  occurs := r.names
  names := Eq
  omitted y := ¬ (similar beloved ∧ similar y)

/-- III.45. The subject of III.40 is now the beloved. The viewer
observes that very response and may trace it to the initiator. -/
theorem filteredRelay {Y : Type} (v : Outlook Y) (love : v.prior true) (fixed : v.c.noReplacement)
    (beloved other : X) (similar : X → Prop)
    (d : Rehearsal) (ascribed : X → Prop) (hated : (withCauses d.observed ascribed).hate beloved ())
    (r : Testimony d beloved other) (clear : r.presented) (noDeed : r.unearned)
    (notice : v.distinguishes d.own d.received) :
    let felt := v.reaction d.own d.received
    let account := r.relay similar
    (withCauses d.response r.names).hate other () ∧ 0 < felt.pain ∧
      ((account.accompanies felt).hate other () ↔ similar beloved ∧ similar other) := by
  intro felt account
  have answer := (echoOfHatred d beloved other ascribed hated r clear noDeed).1
  have name := ((withCausesIff _ _ _ false).mp answer).2
  have shown : account.pictured other := ⟨other,name,rfl⟩
  have rule := (outlookCredit v love fixed d.own d.received notice account other shown).2.1
  have pain := ((v.sympathy _ _ love fixed).mpr notice).2.mpr answer.1
  refine ⟨answer,pain,rule.trans ?_⟩
  constructor
  · rintro ⟨_,notLost⟩
    exact Classical.byContradiction fun no => notLost (by intro x _ eq; change x = other at eq; subst x; exact no)
  · intro yes
    exact ⟨answer.1,fun dropped => dropped other name rfl yes⟩

end Ethica.Proofs.III
