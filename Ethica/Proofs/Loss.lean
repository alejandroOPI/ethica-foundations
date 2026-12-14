import Ethica.Proofs.Affirmation
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type}

namespace Scene

variable (c : Scene X)

/-- Compare the same person's powers at two conditions. -/
def transition (fromState toState : X) : Affect :=
  ⟨c.a.mind toState - c.a.mind fromState,c.a.mind fromState - c.a.mind toState⟩

theorem transitionIff (x y : X) :
    (seeks (c.transition x y) ↔ c.a.body x < c.a.body y) ∧
    (avoids (c.transition x y) ↔ c.a.body y < c.a.body x) := by
  have h := parallelScales c.a.toMeasures x y
  rw [h.1,h.2.1]
  simp only [transition,seeks,avoids]
  omega

def activity (s : X) :=
  let m := c.a.observer s
  m.event m.body

/-- At the initial encounter a perceived modification presents
an external contributing cause. Record the accompanying change
in power, before either later piece of news arrives. -/
def attitude (initial : X) : V.Context Unit c.a.Entity c.a.Entity where
  joy _ := 0 < (c.transition c.a.neutral initial).joy
  sadness _ := 0 < (c.transition c.a.neutral initial).pain
  withIdea _ := c.viewer.sees
  presents z y := z = c.a.ideas.idea c.event ∧ y ≠ c.viewer.body ∧
    c.a.frame.cause y c.event

theorem attitudeIff (initial : X) (external : c.object ≠ c.viewer.body) :
    ((c.attitude initial).love c.object () ↔ c.a.body c.a.neutral < c.a.body initial) ∧
    ((c.attitude initial).hate c.object () ↔ c.a.body initial < c.a.body c.a.neutral) := by
  have idea : (c.attitude initial).cause c.object () :=
    ⟨_,(II.perceivedAffection c.viewer c.a.ground c.occurs c.causes).1,rfl,external,c.causes.2⟩
  have link := parallelScales c.a.toMeasures c.a.neutral initial
  rw [V.Context.love,V.Context.hate,and_iff_left idea,and_iff_left idea,link.1,link.2.1]
  simp only [attitude,transition]
  omega

theorem sameActivity (x : X) : EmbedsEvents (c.activity x) (c.activity x) :=
  ⟨id,fun _ h => h,fun _ _ _ _ h => h⟩

theorem bodyOrder {x y : X} (kept : EmbedsEvents (c.activity x) (c.activity y)) :
    c.a.body x ≤ c.a.body y := by
  have count := compareEvents (c.a.countBody _) (c.a.countBody _) kept
  exact Nat.le_of_not_gt fun rise => Nat.not_lt_of_ge count
    ((scaleComparison c.a.bodyScale _ _).mp rise)

/-- Every modification still available after exclusion has a
distinct counterpart available independently of this image. -/
def noReplacement := EmbedsEvents (c.activity (c.option false)) (c.activity c.a.neutral)

theorem exclusionBound (locality : c.noReplacement) :
    c.a.body (c.option false) ≤ c.a.body c.a.neutral :=
  c.bodyOrder locality

/-- The reaction to the next report, relative to having the
pleasing image before the mind. -/
def reaction (b : Bool) := c.transition (c.option true) (c.option b)

theorem reactionIff (b : Bool) :
    avoids (c.reaction b) ↔ ¬ c.seen b (c.time+1) ∧
      c.a.body (c.option false) < c.a.body (c.option true) := by
  rw [reaction,(c.transitionIff _ _).2,(c.appearances b).2]
  cases b <;> simp

/-- If both pieces of news must change power strictly from one
prior state, that state's position has an exact characterization. -/
theorem bothNews (prior : X) :
    seeks (c.transition prior (c.option true)) ∧
      avoids (c.transition prior (c.option false)) ↔
    c.a.body (c.option false) < c.a.body prior ∧
      c.a.body prior < c.a.body (c.option true) := by
  rw [(c.transitionIff _ _).1,(c.transitionIff _ _).2,and_comm]

end Scene

/-- III.19. The continuing appearance helps relative to the
neutral condition. Losing the appearance hurts relative to its
possession if no substitute makes up the difference. -/
theorem lovedOption (c : Scene X) (initial : X) (love : (c.attitude initial).love c.object ())
    (kept : EmbedsEvents (c.activity initial) (c.activity (c.option true))) :
    c.affirms ∧ seeks (c.transition c.a.neutral (c.option true)) ∧
    (∀ prior, seeks (c.transition prior (c.option true)) ∧
      avoids (c.transition prior (c.option false)) ↔
      c.a.body (c.option false) < c.a.body prior ∧ c.a.body prior < c.a.body (c.option true)) ∧
    (∀ b, avoids (c.reaction b) ↔ ¬ c.seen b (c.time+1) ∧
      c.a.body (c.option false) < c.a.body (c.option true)) ∧
    (c.noReplacement → ∀ b, (avoids (c.reaction b) ↔ ¬ c.seen b (c.time+1)) ∧
      (avoids (c.reaction b) ↔ b = false)) := by
  obtain ⟨_,_,_,external,_⟩ := love.2
  have loved : c.gain :=
    Nat.lt_of_lt_of_le ((c.attitudeIff initial external).1.mp love) (c.bodyOrder kept)
  refine ⟨gainOption c loved,(c.transitionIff _ _).1.mpr loved,c.bothNews,c.reactionIff,?_⟩
  intro localOnly b
  have less := Nat.lt_of_le_of_lt (c.exclusionBound localOnly) loved
  have iff := (c.reactionIff b).trans (and_iff_left less)
  exact ⟨iff,iff.trans (by rw [(c.appearances b).2]; cases b <;> simp)⟩

/-- III.20. Here the point of comparison is the painful image.
An excluding appearance that restores the baseline gives relief. -/
theorem hatedOption (c : Scene X) (initial : X) (hate : (c.attitude initial).hate c.object ())
    (persists : EmbedsEvents (c.activity (c.option true)) (c.activity initial))
    (relief : c.restores) :
    c.denies ∧ avoids (c.transition c.a.neutral (c.option true)) ∧
    ∀ b, seeks (c.reaction b) ↔ ¬ c.seen b (c.time+1) := by
  obtain ⟨_,_,_,external,_⟩ := hate.2
  have hated : c.loss :=
    Nat.lt_of_le_of_lt (c.bodyOrder persists) ((c.attitudeIff initial external).2.mp hate)
  obtain ⟨denial,rise⟩ := reliefOption c hated relief
  refine ⟨denial,(c.transitionIff _ _).2.mpr hated,?_⟩
  intro b
  rw [Scene.reaction,(c.transitionIff _ _).1,(c.appearances b).2]
  have gain := (parallelScales c.a.toMeasures _ _).1.mpr rise
  cases b <;> simp [gain]

end Ethica.Proofs.III
