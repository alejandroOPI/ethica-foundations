import Ethica.Proofs.Consequences
import Ethica.Proofs.Clarity
import Ethica.Proofs.Encounters

namespace Ethica.Proofs

variable {X A W S O V K B R T : Type} {f : I.Frame X A W} {i : II.Ideas f}
  (h : I.Ground f) (p : I.Production f) (m : II.Mind i)
  (r : III.Response f S V K) (j : II.Judgment S O V) {x y : X}

namespace IV

include h p in
/-- With the joint account of II.11 cor., a passive consequence
requires a contribution beyond the subject on the same two trials. -/
theorem outsideCause (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) (passion : r.suffers j.signal x y)
    (env : S → X → B) (joint : WithOthers j m.mind env) :
    ¬ III.Active j ∧ ∃ s t z, z ≠ m.mind ∧ j.signal s = j.signal t ∧
      env s z ≠ env t z ∧ r.effect x y s ≠ r.effect x y t := by
  have no := III.passiveOrigin h p m r j visible held content passion
  exact ⟨(reportLimits j ((III.fromReport j).2 no)).1,r.outside m.mind env j content joint passion⟩

include h p in
/-- IV.D8 asks whether this particular exercise of power can be
explained through the subject alone. Only the negative inference
requires that this specific output reveal the originating content. -/
theorem agencyByEffect (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) (exercise : r.produces x y) :
    (II.Adequate j → r.acts j.signal x y) ∧
    (r.reveals x y → ¬ II.Adequate j → r.suffers j.signal x y ∧ ¬ r.acts j.signal x y) := by
  have each := (III.isolatedEffects h p m r j visible held content).2.2.2 y exercise
  refine ⟨each.1, fun reads unclear => ?_⟩
  have loss := r.passion j content exercise reads unclear
  exact ⟨loss,fun act => r.exclusive act loss⟩

include h p in
/-- Classification of just this exercise, without any requirement
on how much the other effects of the idea reveal. -/
theorem sufficientAgencyIff (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) (exercise : r.produces x y) (reads : r.reveals x y) :
    r.acts j.signal x y ↔ II.Adequate j := by
  obtain ⟨yes,no⟩ := agencyByEffect h p m r j visible held content exercise
  exact ⟨fun act => Classical.byContradiction fun lack => (no reads lack).2 act,yes⟩

/-- Necessity when the inference must hold for every view of this
exercise. Use its own output as the view for the converse. -/
theorem exerciseCost (exercise : r.produces x y) :
    r.reveals x y ↔ ∀ view : S → K → Prop, r.acts view x y →
      PartII.Determines view (r.input x) := by
  constructor
  · rintro reads view ⟨_,law,works⟩ s t same
    exact reads s t ((works s).symm.trans ((congrArg law same).trans (works t)))
  · exact fun all => all (r.effect x y) ⟨exercise,id,fun _ => rfl⟩

end IV

namespace V

include h p in
/-- Apply V.3 to the same contribution in both conditions. Once
the mind can distinguish the form of the originating idea, a law
for the result is available. No inference from result back to
source is needed to remove passivity. -/
theorem p3 (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (content : j.reality = r.input x) (prior : S → B) (was : r.suffers prior x y)
    (reflection : S → R) (test : T → V → Prop)
    (internal : PartII.Determines j.signal reflection) (full : separatesForm test)
    (clear : clearAbout reflection j.reality test) :
    r.acts j.signal x y ∧ ¬ (∃ z, r.suffers j.signal x z) ∧
    ¬ PartII.Determines prior j.signal := by
  have split := (clearReport j reflection test internal full clear).2.2
  have enough : II.Adequate j :=
    fun s t eq => Classical.byContradiction fun ne => split s t ne eq
  have action := r.action j content was.1 enough
  refine ⟨action,fun ⟨_,loss⟩ => III.passiveOrigin h p m r j visible held content loss enough,?_⟩
  obtain ⟨_,law,works⟩ := action
  obtain ⟨_,s,t,same,diff⟩ := was
  exact fun old => diff ((works s).symm.trans
    ((congrArg law (old s t same)).trans (works t)))

end V

end Ethica.Proofs
