import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.II

variable {W O P V : Type} {Answer : P → Type} {facts : ∀ p, W → Answer p}

namespace ConsequentIdeas

/-- The stock of questions is independent of any observer. Each operation
receives the earlier answers, with no extra argument for the world. -/
inductive Inference (facts : ∀ p : P, W → Answer p) : {V : Type} → (W → V) → Prop where
  | premise (p : P) : Inference facts (facts p)
  | infer {J E : Type} {D : J → Type} (questions : ∀ j, W → D j)
      (combine : (∀ j, D j) → E) (previous : ∀ j, Inference facts (questions j)) :
      Inference facts (fun v => combine (fun j => questions j v))

end ConsequentIdeas

open ConsequentIdeas

/-- II.40, informational reading. The same mind at the same occasion
can settle every consequence of questions it settles there. -/
theorem directInference40 {signal : W → O} {w : W} {target : W → V}
    (adequate : ∀ p, Profiles.Settled signal (facts p) w)
    (route : Inference facts target) : Profiles.Settled signal target w := by
  induction route with
  | premise p => exact adequate p
  | infer _ combine _ ih =>
    intro v same
    exact congrArg combine (funext fun j => ih j v same)

namespace DirectInference40Tests

abbrev World := (Bool × Bool) × Bool

def view (w : World) := w.1
def bit (j : Bool) (w : World) := if j then w.1.1 else w.1.2
def parity (w : World) := bit true w ^^ bit false w

theorem visible (w : World) (j : Bool) : Profiles.Settled view (bit j) w := by
  intro v same
  cases j
  · exact congrArg Prod.snd same
  · exact congrArg Prod.fst same

theorem derived : Inference bit parity :=
  .infer bit (fun a => a true ^^ a false) (fun j => .premise j)

theorem settled (w : World) : Profiles.Settled view parity w :=
  directInference40 (visible w) derived

def here : World := ((false, false), false)
def other : World := ((false, false), true)

theorem nonconstant : ∃ v, parity here ≠ parity v :=
  ⟨((true, false), false), by decide⟩

/-- At the same occasion neither premise alone settles parity.
Changing just the unseen bit leaves both the view and parity intact. -/
theorem combined :
    here ≠ other ∧ view here = view other ∧ parity here = parity other ∧
    ∀ j, ¬ Profiles.Settled (bit j) parity here := by
  refine ⟨by decide, rfl, settled here other rfl, ?_⟩
  intro j clear
  cases j
  · exact Bool.false_ne_true (clear ((true, false), false) rfl)
  · exact Bool.false_ne_true (clear ((false, true), false) rfl)

def changed (w : World) := parity w ^^ w.2

/-- Feeding a third, hidden bit into a further XOR breaks settlement
and therefore rules out every derivation from the two visible bits. -/
theorem hidden :
    ¬ Profiles.Settled view changed here ∧ ¬ Inference bit changed := by
  have gap : ¬ Profiles.Settled view changed here :=
    fun clear => Bool.false_ne_true (clear other rfl)
  exact ⟨gap, fun route => gap (directInference40 (visible here) route)⟩

end DirectInference40Tests
end Ethica.Proofs.II
