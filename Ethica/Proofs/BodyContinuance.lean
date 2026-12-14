import Ethica.Proofs.ExternalDuration

namespace Ethica.Proofs.II
open I DurationKnowledge

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {r : CausalAccount f} {body : X}

/-- II.30. II.A1 provides the gap for the body identified by II.13.
Allow eventual exhaustion in just one compatible history. -/
theorem p30 (o : Observer i O) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (laws : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) (d : Dating i q) (now : Nat)
    (dated : ∀ v, q.present body v now ↔ f.holds v body)
    (renew : renewal q body o.now now) (ending : canExpire q body o.now now)
    (limited : ∀ v, snapshot q now o.now = snapshot q now v →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
    let mind := i.idea o.subject
    i.object mind = body ∧ First o.toActivity mind ∧
    KnowsDuration q (prior d body) body o.now ∧ ¬ KnowsDuration q (o.view mind) body o.now ∧
      ∃ bound, now < bound ∧ ∀ n, bound ≤ n → diverge d (o.view mind) body o.now now n := by
  obtain ⟨_,eq,_,present,mode,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have finite : ModeWithGap q body := by
    obtain ⟨v,no⟩ := o.absent
    rw [eq] at no
    exact ⟨mode,fun always => no ((dated v).mp (always _ _))⟩
  exact ⟨(i.faithful _).trans eq,(firstIdea _ o.a3 o.focus _).mpr rfl,
    durationContrast h laws live d finite ((dated _).mpr present) renew ending limited⟩

end Ethica.Proofs.II
