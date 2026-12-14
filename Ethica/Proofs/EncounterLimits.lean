import Ethica.Proofs.JointContact
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II.EncounterLimits
open I PartII III.BodilyDetermination III.EssentialInputs AnswerParts
  ConstitutiveActs ConstituentBody InTheObject PerceptualRange JointContact
variable {X A W Act K D T : Type} {f : Frame X A W}
  {m : Mechanism f Act K D} {i : Ideas f} {q : Scope f T}
  {t : History f (W × T) Act} {part : X → Prop} {clock : Clock i q part}
  {body x e z : X} {v now : W} {place : X → X → Prop}

/-- Agreement is required only on inputs actually used. Restore the
other rows of the named event before invoking the stock test. -/
theorem eventOnly :
    ¬ Suffices m x (· = e) ↔ changes m (· ≠ e) x := by
  classical
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro g r k u v same
    apply Classical.byContradiction
    exact fun diff => none ⟨g,r,k,u,v,fun z _ _ h _ => by
      rw [same z (Classical.byContradiction h)],diff⟩
  rintro ⟨g,r,k,u,v,keep,diff⟩ full
  let w := fun z => if z = e then u z else v z
  apply diff
  refine (full g r k u w (by rintro z rfl; simp [w])).trans ?_
  apply m.localAnswer
  intro z j link d
  by_cases eq : z = e
  · simpa [w,eq] using keep z j link (fun no => no eq) d
  simp [w,eq]

/-- A variation of the other physical inputs defeats explanation
by the idea of the event. Reflection alone suffices here. -/
theorem otherInputs (test : IdeaInputs.Reflects i m)
    (other : changes m (· ≠ e) x) :
    ¬ Relative m (i.idea x) (· = i.idea e) := by
  intro ok
  apply eventOnly.mpr other
  simpa only [show (fun z => i.idea z = i.idea e) = (· = e) from by
    funext z
    exact propext ⟨fun h => by simpa only [i.faithful] using congrArg i.object h,congrArg i.idea⟩]
    using (down test ok)

/-- The reverse argument needs the answer comparison only at the
contributor. The number of inputs may be infinite. -/
theorem cost (test : IdeaInputs.Reflects i m) (copy : Copies i m x) :
    ¬ Relative m (i.idea x) (· = i.idea e) ↔ changes m (· ≠ e) x := by
  refine ⟨fun no => eventOnly.mp (fun full => no (up copy ?_)),otherInputs test⟩
  intro g r k u v same
  exact full g r k u v (fun z eq => same z (congrArg i.idea eq))

theorem oneSource (test : IdeaInputs.Reflects i m) (copy : Copies i m x)
    (support : supports m (sensitive m)) :
    ¬ Relative m (i.idea x) (· = i.idea e) ↔
      ∃ z j k, z ≠ e ∧ sensitive m (z,j) (x,k) :=
  (cost test copy).trans (changesIff support _ _)

/-- An individual with an indispensable input can be active on a
date without the affection. Then the input cannot be this affection.
Holding the event idea alone fixed leaves the individual's answer open. -/
theorem separate (ex : Exercises i q t m)
    (prior : ∃ y j k, sensitive m (y,j) (z,k))
    (apart : ∃ w, clock.occurs w z ∧ ¬ clock.occurs w e) :
    ¬ Relative m (i.idea z) (· = i.idea e) := by
  obtain ⟨y,j,k,hit⟩ := prior
  obtain ⟨w,yes,no⟩ := apart
  intro ok
  have same := essential (stock := fun a => i.idea a = i.idea e) hit (down ex.reflects ok)
  have eq : y = e := by simpa only [i.faithful] using congrArg i.object same
  exact no (eq ▸ requires ex.dates ex.positive hit w _ yes)

/-- II.25 and II.27 apply to opposite sides of one perceived
event. Each participant may exercise separately on a different date. -/
theorem participants (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m place body) (Perceived clock m now))
    (hit : Contact clock m place v body x e) :
    Perceived clock m now v (i.idea e) ∧
    ∀ z, (z = x ∨ z = body) → IncludesNature f e z ∧
      Happens q m v (clock.time v) (i.idea z) (i.idea e) ∧
      ((∃ y j k, sensitive m (y,j) (z,k)) →
        (∃ w, clock.occurs w z ∧ ¬ clock.occurs w e) →
        ¬ Relative m (i.idea z) (· = i.idea e)) := by
  obtain ⟨seen,left,right,one,two,_⟩ := jointly a4 ex law hit
  refine ⟨seen,?_⟩
  rintro z (rfl|rfl)
  · exact ⟨right,two,separate (clock := clock) ex⟩
  exact ⟨left,one,separate (clock := clock) ex⟩

/-- Compare only perceptions of events in the bodily repertoire.
This restricts the questions asked, without asserting their answers. -/
def sameReport (i : Ideas f) (B M : W → X → Prop) (v w : W) :=
  ∀ e, (∃ u, B u e) → (M v (i.idea e) ↔ M w (i.idea e))

/-- Keep every other received event and add none. A loss must be
traceable to a single input test at the removed contributor. -/
def Removal (clock : Clock i q part) (m : Mechanism f Act K D)
    (B : W → X → Prop) (v : W) (x : X) :=
  ∃ w, ¬ clock.occurs w x ∧ (∀ e, B w e → B v e) ∧
    ∀ e, B v e → ¬ B w e → ∃ j k, sensitive m (x,j) (e,k)

/-- A perceived encounter suffices without any removal premise. -/
theorem fromContact (ex : Exercises i q t m)
    (law : Tracks i (Received clock m place body) (Perceived clock m now))
    (hit : Contact clock m place v body x e) :
    Knows (sameReport i (Received clock m place body) (Perceived clock m now))
      (fun w => clock.occurs w x) v := by
  intro w same
  have yes := JointContact.received.mpr ⟨x,hit⟩
  have possible : ∃ u, Received clock m place body u e := ⟨v,yes⟩
  have seen := (law e possible v).mp yes
  have here := (law e possible w).mpr ((same e possible).mp seen)
  obtain ⟨_,_,_,_,_,_,j,k,use⟩ := hit
  exact requires ex.dates ex.positive use w _ here.2.2.1.1

/-- II.26 on the current exercise reading. The removal concerns
physical events only. II.14 transfers that test into perceptions. -/
theorem access (ex : Exercises i q t m)
    (law : Tracks i (Received clock m place body) (Perceived clock m now))
    (apart : x ≠ body) (ext : i.aspect x = i.extension)
    (remove : Removal clock m (Received clock m place body) v x) :
    Knows (sameReport i (Received clock m place body) (Perceived clock m now))
      (fun w => clock.occurs w x) v ↔
    ∃ e, Contact clock m place v body x e ∧ Perceived clock m now v (i.idea e) := by
  constructor
  · intro know
    obtain ⟨w,away,noNew,lost⟩ := remove
    have someLoss : ∃ e, Received clock m place body v e ∧ ¬ Received clock m place body w e := by
      apply Classical.byContradiction
      intro none
      apply away
      apply know w
      intro e event
      rw [← law _ event,← law _ event]
      exact ⟨fun hit => Classical.byContradiction (fun miss => none ⟨e,hit,miss⟩),noNew e⟩
    obtain ⟨e,hit,no⟩ := someLoss
    exact ⟨e,⟨hit.1,hit.2.1,hit.2.2.1,apart,ext,hit.2.2.1.1,lost e hit no⟩,
      (law _ ⟨v,hit⟩ v).mp hit⟩
  rintro ⟨e,hit,_⟩
  exact fromContact ex law hit

end Ethica.Proofs.II.EncounterLimits
