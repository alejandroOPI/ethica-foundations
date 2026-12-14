import Ethica.Proofs.Imitation
import Ethica.Proofs.TemporalAffects

namespace Ethica.Proofs.III

open PartIII Affect

variable {X S O V : Type}

theorem netResponse (hurt delight : Nat) (painful : 0 < hurt) (joyful : 0 < delight) :
    mixed ((negative hurt).add (positive delight)) ∧
    (seeks ((negative hurt).add (positive delight)) ↔ hurt < delight) ∧
    (avoids ((negative hurt).add (positive delight)) ↔ delight < hurt) := by
  simp [mixed, seeks, avoids, add, negative, positive, painful, joyful]

/-- The target causes pain in its own right. A resemblance recalls
pleasure from another encounter. Only that recollection needs transfer. -/
theorem contrary {F : Type} (e : Encounter X F) {x y : X} {f : F} {t n : Nat}
    {hurt delight : Nat} (painful : 0 < hurt) (joyful : 0 < delight)
    (earlier : t < n) (original : e.seen t x) (pleasant : e.felt t (positive delight))
    (similar : e.feature x f ∧ e.feature y f)
    (present : e.seen n y) (sad : e.felt n (negative hurt))
    (direct : e.credits n y (negative hurt))
    (transfer : e.evokes n y (positive delight) → e.credits n y (positive delight)) :
    e.hate n y ∧ e.love n y ∧ e.evokes n y (positive delight) := by
  obtain ⟨hit, love, _⟩ := featureAttachment e earlier original pleasant similar transfer
  exact ⟨⟨_, Or.inl ⟨present, sad⟩, direct, painful⟩, love joyful, hit⟩

/-- III.17 specializes the argument to equal magnitudes. The two
responses and their attributions coexist at a single time. -/
theorem featureConflict {F : Type} (e : Encounter X F) {x y : X} {f : F} {t n k : Nat}
    (strength : 0 < k) (earlier : t < n) (original : e.seen t x)
    (pleasant : e.felt t (positive k)) (similar : e.feature x f ∧ e.feature y f)
    (present : e.seen n y) (sad : e.felt n (negative k))
    (direct : e.credits n y (negative k))
    (transfer : e.evokes n y (positive k) → e.credits n y (positive k)) :
    e.hate n y ∧ e.love n y ∧ e.evokes n y (positive k) :=
  contrary e strength strength earlier original pleasant similar present sad direct transfer

def scale (k : Nat) (a : Affect) : Affect := ⟨k * a.joy, k * a.pain⟩

def share (k : Nat) (love : Bool) (a : Affect) := scale k (toward love a)

theorem signs {k : Nat} (care : 0 < k) (a : Affect) :
    (seeks (scale k a) ↔ seeks a) ∧ (avoids (scale k a) ↔ avoids a) := by
  simp only [scale, seeks, avoids, Nat.mul_lt_mul_left care, and_self]

variable {k : Nat} (care : 0 < k)
include care

theorem lovedChange (n : Nat) (pos : 0 < n) :
    seeks (share k true (positive n)) ∧ avoids (share k true (negative n)) :=
  ⟨(signs care _).1.mpr pos, (signs care _).2.mpr pos⟩

theorem hatedChange (n : Nat) (pos : 0 < n) : seeks (share k false (negative n)) :=
  (signs care _).1.mpr pos

theorem weightedSympathy (a b : Affect) :
    ((share k true a).joy < (share k true b).joy ↔ a.joy < b.joy) ∧
    ((share k true a).pain < (share k true b).pain ↔ a.pain < b.pain) := by
  simp [share, scale, toward, Nat.mul_lt_mul_left care]

theorem weightedCredit [DecidableEq X] (actor : X) (a : Affect) :
    (seeks (attributed actor actor (share k true a)) ↔ seeks a) ∧
    (avoids (attributed actor actor (share k true a)) ↔ avoids a) := by
  simp only [attributed, ite_true]
  exact signs care a

theorem weightedOpposition (a b : Affect) :
    ((share k false a).joy < (share k false b).joy ↔ a.pain < b.pain) ∧
    ((share k false a).pain < (share k false b).pain ↔ a.joy < b.joy) :=
  weightedSympathy care a.reverse b.reverse

theorem weightedReversal [DecidableEq X] (actor : X) (a : Affect) :
    (seeks (attributed actor actor (share k false a)) ↔ avoids a) ∧
    (avoids (attributed actor actor (share k false a)) ↔ seeks a) :=
  weightedCredit care actor a.reverse

theorem scaledImitation (a : Affect) :
    (seeks (scale k (imitate true ⟨0,0⟩ a)) ↔ seeks a) ∧
    (avoids (scale k (imitate true ⟨0,0⟩ a)) ↔ avoids a) := by
  rw [e3p27]
  exact signs care a

theorem scaledSelf [DecidableEq X] (actor : X) (a : Affect) :
    (seeks (attributed actor actor (scale k (imitate true ⟨0,0⟩ a))) ↔ seeks a) ∧
    (avoids (attributed actor actor (scale k (imitate true ⟨0,0⟩ a))) ↔ avoids a) := by
  simp only [attributed, ite_true]
  exact scaledImitation care a

omit care in
/-- Self-contemplation requires that the actor sees the action
as their own. Distinguish this from seeing a positive reaction. -/
theorem rehearsedCredit [DecidableEq X] (d : Rehearsal) (actor source : X) :
    (seeks (attributed source actor d.response) ↔ source = actor ∧ seeks d.observed) ∧
    (avoids (attributed source actor d.response) ↔ source = actor ∧ avoids d.observed) := by
  have same := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
  by_cases yes : source = actor
  · simp only [attributed,yes,ite_true,true_and]
    exact ⟨same.1,same.2.1⟩
  · simp [attributed,yes,seeks,avoids]

theorem weightedAgreement (own other : Affect) (yes : seeks own) (agree : seeks other) :
    seeks (own.add (scale k other)) ∧ own.joy < (own.add (scale k other)).joy ∧
    mixed (own.add (scale k other.reverse)) := by
  have rise := (signs care _).1.mpr agree
  simp only [mixed, seeks, add, reverse, scale] at *
  omega

theorem scaledEsteem (base : Affect) {a b : Nat} (more : a < b) :
    (base.add (share k true (positive a))).joy < (base.add (share k true (positive b))).joy :=
  Nat.add_lt_add_left ((weightedSympathy care _ _).1.mpr more) _

theorem comparativeJealousy [DecidableEq X] (beloved rival : X) (ours theirs : Nat) (closer : ours < theirs) :
    avoids (attributed beloved beloved (share k true (jealousy ours theirs))) ∧
    avoids (attributed rival rival (share k false (positive (theirs - ours)))) :=
  ⟨(weightedCredit care _ _).2.mpr (e3p35 _ _ closer).1, (weightedReversal care _ _).2.mpr (Nat.sub_pos_of_lt closer)⟩

omit care in
theorem desireFromRecall {episode exclude : Nat → X → Prop} {cue context : X} {t now : Nat}
    (earlier : t < now) (together : episode t cue ∧ episode t context)
    (memory : II.Trace episode exclude now cue) (wanted : X → Prop)
    (reinstate : ∀ x, II.Recalled episode exclude now x → wanted x) : wanted context :=
  reinstate context ((pairedMemory earlier together).1 memory)

theorem scaledDesire (a b : Affect) (more : a.desire < b.desire) :
    (scale k a).desire < (scale k b).desire := by
  simpa only [scale, desire, ← Nat.mul_add] using Nat.mul_lt_mul_of_pos_left more care

theorem scaledResentment (hostility : Affect) (lost : Nat) (loved : 0 < lost) :
    hostility.pain < (hostility.add (share k true (negative lost))).pain :=
  Nat.lt_add_of_pos_right (Nat.mul_pos care loved)

omit care in
theorem netBenefit (benefit risk : Nat) (safe : risk < k * benefit) :
    seeks ((share k false (negative benefit)).add (negative risk)) ∧
    seeks ((share k true (positive benefit)).add (negative risk)) := by
  simp [seeks, share, scale, toward, reverse, add, positive, negative, safe]

end Ethica.Proofs.III
