import Ethica.Proofs.Sympathy

namespace Ethica.Proofs.III

open PartIII Affect
variable {X S O V : Type} {k : Nat}

theorem hostileEcho [DecidableEq X] (care : 0 < k) (other : X) (a : Affect) (hostile : avoids a) :
    avoids (attributed other other (scale k (imitate true ⟨0,0⟩ a))) :=
  (scaledSelf care other a).2.mpr hostile

theorem warmEcho [DecidableEq X] (care : 0 < k) (other : X) (a : Affect) (warm : seeks a) :
    seeks (attributed other other (scale k (imitate true ⟨0,0⟩ a))) :=
  (scaledSelf care other a).1.mpr warm

theorem scaledShortfall (care : 0 < k) {expected received : Nat} (less : received < expected) :
    avoids (scale k (disappointment expected received)) :=
  (signs care _).2.mpr (Nat.sub_pos_of_lt less)

theorem additiveHostility (hostility answer : Affect) (hate : avoids hostility) (reply : avoids answer) :
    avoids (hostility.add answer) ∧ hostility.pain < (hostility.add answer).pain ∧
    ∃ n, seeks (hostility.add (positive n)) := by
  refine ⟨?_, ?_, hostility.pain+1, ?_⟩ <;> simp only [avoids, seeks, add, positive] at * <;> omega

def relief (prior reply : Affect) := (prior.add reply).add (positive (prior.pain - prior.joy))

theorem additiveRelief (prior reply : Affect) (hate : avoids prior) (won : seeks (prior.add reply)) :
    seeks (relief prior reply) ∧ reply.joy < (relief prior reply).joy ∧
    (relief prior reply).joy = reply.joy + prior.pain := by
  simp only [relief, avoids, seeks, add, positive] at *
  omega

theorem withoutRelief :
    ∃ prior reply, avoids prior ∧ seeks (prior.add reply) ∧ ¬ reply.joy < (prior.add reply).joy :=
  ⟨negative 1, positive 2, by change 0 < 1; decide, by change 1 < 2; decide, by change ¬ 2 < 2; decide⟩

theorem sharedPain [DecidableEq X] (care : 0 < k) (aggressor : X) (harm : Affect) (pain : avoids harm) :
    avoids (attributed aggressor aggressor (share k true harm)) :=
  (weightedCredit care _ _).2.mpr pain

theorem mixedResponse (d : Display) (alike : d.own.similar d.depicted) (accurate : d.specific)
    (hurt : avoids d.observed) (contrary : Affect) (delight : 0 < contrary.joy)
    (pure : contrary.pain = 0) :
    let combined := contrary.add d.response
    0 < contrary.joy ∧ 0 < combined.joy ∧
    (mixed combined ↔ d.own.number d.received < d.own.number (fun _ => False)) ∧
    ((∀ c, d.shown c → ¬ d.inhibited c) → mixed combined) ∧
    ((∀ c, d.shown c → d.inhibited c) → ¬ mixed combined) := by
  intro combined
  have loss : 0 < d.observed.pain := Nat.lt_of_le_of_lt (Nat.zero_le _) hurt
  have yes : 0 < combined.joy := Nat.add_pos_left delight _
  have iff : mixed combined ↔ 0 < d.response.pain := by
    rw [mixed,and_iff_right yes]
    change 0 < contrary.pain + d.response.pain ↔ _
    rw [pure,Nat.zero_add]
  have own := d.own.direction d.received
  have criterion := iff.trans (own.2.2.2.trans own.2.1)
  refine ⟨delight,yes,criterion,fun free =>
    iff.mpr ((imitationDisplay d alike accurate free).2.2.2.mpr loss),?_⟩
  intro closed both
  have blank : d.received = fun _ => False := by
    funext c
    exact propext ⟨fun yes => yes.2.2 (closed c (accurate c yes.2.1)),False.elim⟩
  have less := criterion.mp both
  rw [blank] at less
  exact Nat.lt_irrefl _ less

/-- III.47. The very loss registered by an outlook toward an
enemy is also the one whose display may provoke imitation. -/
theorem mixedDisplay (v : Outlook X) (hate : v.prior false) (restored : v.c.restores)
    (d : Display) (alike : d.own.similar d.depicted) (accurate : d.specific)
    (notice : v.distinguishes d.depicted d.shown) (hurt : avoids d.observed) :
    let contrary := v.reaction d.depicted d.shown
    let combined := contrary.add d.response
    0 < contrary.joy ∧ 0 < combined.joy ∧
    (mixed combined ↔ d.own.number d.received < d.own.number (fun _ => False)) ∧
    ((∀ c, d.shown c → ¬ d.inhibited c) → mixed combined) ∧
    ((∀ c, d.shown c → d.inhibited c) → ¬ mixed combined) := by
  have signs := (v.opposition d.depicted d.shown hate restored).mpr notice
  have joy := signs.2.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hurt)
  exact mixedResponse d alike accurate hurt _ joy (Nat.eq_zero_of_not_pos fun h =>
    Nat.lt_asymm hurt ((d.depicted.direction d.shown).2.2.1.mp (signs.1.mp h)))

theorem scaledMixed {empathy : Nat} (care : 0 < k) (similar : 0 < empathy)
    (pain : Nat) (hurt : 0 < pain) :
    mixed ((share k false (negative pain)).add (scale empathy (negative pain))) := by
  simp [mixed, add, share, toward, reverse, scale, negative, Nat.mul_pos care hurt,
    Nat.mul_pos similar hurt]

theorem scaledAttribution (a : Affect) (felt : 0 < a.desire) {less more : Nat} (drop : less < more) :
    scale 0 a = ⟨0,0⟩ ∧ (scale less a).desire < (scale more a).desire := by
  simp only [scale, desire, Nat.zero_mul, ← Nat.mul_add]
  exact ⟨trivial, Nat.mul_lt_mul_of_pos_right drop felt⟩

theorem scaledComparison (a : Affect) (felt : seeks a ∨ avoids a) {shared sole : Nat} (credit : shared < sole) :
    (scale shared a).desire < (scale sole a).desire :=
  (scaledAttribution a (by simp only [seeks, avoids, desire] at *; omega) credit).2

theorem joyScale {less more power : Nat} (positivePower : 0 < power) (some : 0 < less)
    (rise : less < more) :
    seeks (scale less (positive power)) ∧
    (scale less (positive power)).joy < (scale more (positive power)).joy :=
  ⟨(signs some _).1.mpr positivePower, Nat.mul_lt_mul_of_pos_right rise positivePower⟩

theorem strictImprovement (a : Appraisal X) (strict : ∀ x, a.effort x → x ≠ a.neutral →
    ¬ a.mind x ≤ a.mind a.neutral) :
    ∀ x, x ≠ a.neutral → (a.effort x ↔ a.body a.neutral < a.body x) :=
  fun x ne => ⟨fun seeks => (parallelScales a.toMeasures _ _).1.mpr (Nat.lt_of_not_ge (strict x seeks ne)), pursueGain a⟩

theorem failedExpectation (care : 0 < k) {power desired : Nat} (weak : power < desired) :
    avoids (scale k (disappointment desired power)) :=
  scaledShortfall care weak

end Ethica.Proofs.III
