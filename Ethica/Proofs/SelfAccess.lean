import Ethica.Proofs.IdeaEvents
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II.SelfAccess

open I PartII

variable {X A W V R : Type} {f : Frame X A W}

/-- For arbitrary claims the exact information cost of passing
knowledge from one report to another is inclusion of the corresponding
sets of alternatives at this world. Test necessity on the first
report's own value. -/
theorem allClaims (first : W → V) (second : W → R) (w : W) :
    (∀ claim : W → Prop, Knows (fun s t => first s = first t) claim w →
      Knows (fun s t => second s = second t) claim w) ↔
    ∀ v, second w = second v → first w = first v :=
  ⟨fun all => all (fun v => first w = first v) (fun _ eq => eq),
    fun refines _ known v same => known v (refines v same)⟩

/-- For two fixed claims the cost can be lower. Every counterexample
left open by the second report requires *some* counterexample left
open by the first, possibly in a different world. -/
theorem fixedClaims (first : W → V) (second : W → R) (w : W) (p q : W → Prop) :
    (Knows (fun s t => first s = first t) p w →
      Knows (fun s t => second s = second t) q w) ↔
    (∀ v, second w = second v → ¬ q v → ∃ u, first w = first u ∧ ¬ p u) := by
  constructor
  · intro send v eq no
    apply Classical.byContradiction
    intro none
    exact no (send (fun u same => Classical.byContradiction
      fun bad => none ⟨u,same,bad⟩) v eq)
  · intro find known v eq
    apply Classical.byContradiction
    intro no
    obtain ⟨u,same,bad⟩ := find v eq no
    exact bad (known u same)

variable (i : Ideas f) (body : X)

/-- The individual registered by the mind's first idea is identified
by II.13. Here the self-claim concerns the presence of that first idea,
not the presence of a second name for it. -/
def knowsSelf (reflected : W → R) (w : W) :=
  Knows (fun s t => reflected s = reflected t) (fun v => f.holds v (i.idea body)) w

variable (direct : W → V) (reflected : W → R) (w : W)

/-- The reflected view may forget information in this direction.
It must not distinguish alternatives left open by the direct view.
Only fidelity on these particular alternatives is used. -/
theorem toBody
    (noGain : ∀ v, direct w = direct v → reflected w = reflected v)
    (sound : ∀ v, direct w = direct v → f.holds v (i.idea body) → f.holds v body)
    (known : knowsSelf i body reflected w) :
    Knows (fun s t => direct s = direct t) (fun v => f.holds v body) w :=
  fun v eq => sound v eq (known v (noGain v eq))

/-- For the converse the reflected view may be finer. Presence of
the body has to carry its idea only on the alternatives it retains. -/
theorem fromBody
    (noLoss : ∀ v, reflected w = reflected v → direct w = direct v)
    (complete : ∀ v, reflected w = reflected v → f.holds v body → f.holds v (i.idea body))
    (known : Knows (fun s t => direct s = direct t) (fun v => f.holds v body) w) :
    knowsSelf i body reflected w :=
  fun v eq => complete v eq (known v (noLoss v eq))

theorem transfer (dates : IdeaEvents.agrees i body)
    (same : ∀ v, reflected w = reflected v ↔ direct w = direct v) :
    knowsSelf i body reflected w ↔
      Knows (fun s t => direct s = direct t) (fun v => f.holds v body) w :=
  ⟨toBody i body direct reflected w (fun v => (same v).mpr) (fun v _ => (dates v).mp),
    fromBody i body direct reflected w (fun v => (same v).mp) (fun v _ => (dates v).mpr)⟩

/-- The negative part of II.19 transfers on the unaided report.
Agreement is convenient here. Its forward half alone suffices. -/
theorem unaided (base : W → V) (w : W) (dates : IdeaEvents.agrees i body)
    (gap : ¬ Knows (fun s t => base s = base t) (fun v => f.holds v body) w) :
    ¬ knowsSelf i body base w :=
  fun known => gap (toBody i body base base w (fun _ eq => eq) (fun v _ => (dates v).mp) known)

/-- The necessity argument applies to every known trait that
presupposes this self. Existence alone does not settle the trait. -/
theorem ofTrait {trait : W → Prop}
    (entails : ∀ v, trait v → f.holds v (i.idea body))
    (known : Knows (fun s t => reflected s = reflected t) trait w) :
    knowsSelf i body reflected w :=
  fun v eq => entails v (known v eq)

end Ethica.Proofs.II.SelfAccess
