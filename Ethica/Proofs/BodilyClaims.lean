import Ethica.Proofs.BodilyKnowledge

namespace Ethica.Proofs.II.BodilyKnowledge

open I PartII Imagery BodilyDispositions

variable {X A W B K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body : X}
  {outside : X → Prop} {base : W → B} {n : Nat}

/-- The precise cost of the informational premise. To force every
known claim by matching the base and the signal profile already
requires the full view to be fixed. Test the claim that the current
view obtains. The equivalence ranges over *all* claims. -/
theorem cost (view : W → V) (base : W → B) (signal : W → X → Prop) (w : W) :
    (∀ v, base w = base v → (∀ z, signal w z ↔ signal v z) → view w = view v) ↔
    ∀ P : W → Prop, Knows (fun s t => view s = view t) P w →
      Knows (fun s t => base s = base t ∧ ∀ z, signal s z ↔ signal t z) P w := by
  constructor
  · exact fun localView _ know v same => know v (localView v same.1 same.2)
  · intro all v same profile
    exact all (fun u => view w = view u) (fun _ eq => eq) v ⟨same,profile⟩

/-- A positive record consists entirely of ideas actually perceived
by this observer. Its presence at an alternative is tested at the
level of the corresponding physical signals, without requiring an
observer to be present there. -/
def evidence (body : X) (a : Access d r body base n) (P : W → Prop) :=
  ∃ stock : X → Prop, (∃ y, stock y) ∧
    (∀ y, stock y → (d.during n).sees y ∧
      ∃ e, i.idea e = y ∧ d.event n body e ∧ a.signal (d.date n) e) ∧
    ∀ v, base (d.date n) = base v → (∀ y, stock y → a.signal v (i.object y)) → P v

/-- Does the truth of this claim require using silence as evidence?
A positive record can support it precisely when extra signals
cannot overturn it at fixed base information. -/
theorem evidenceIff (h : Ground f) (reg : d.Registered r body)
    (a : Access d r body base n) (P : W → Prop) :
    evidence d body a P ↔
      (∃ z, a.signal (d.date n) z) ∧
      ∀ v, base (d.date n) = base v → (∀ z, a.signal (d.date n) z → a.signal v z) → P v := by
  constructor
  · rintro ⟨stock,⟨y,member⟩,seen,enough⟩
    obtain ⟨_,z,_,_,hit⟩ := seen y member
    refine ⟨⟨z,hit⟩,fun v same more => enough v same ?_⟩
    intro j key
    obtain ⟨_,e,rfl,_,sig⟩ := seen j key
    rw [i.faithful]
    exact more e sig
  · rintro ⟨⟨z,hit⟩,enough⟩
    refine ⟨fun y => ∃ e, i.idea e = y ∧ a.signal (d.date n) e,
      ⟨i.idea z,z,rfl,hit⟩,?_,?_⟩
    · rintro _ ⟨e,rfl,sig⟩
      obtain ⟨_,joint⟩ := a.joint e sig
      exact ⟨d.represented h reg _ _ joint.1,e,rfl,joint.1,sig⟩
    · intro v same all
      apply enough v same
      intro e sig
      simpa only [i.faithful] using all (i.idea e) ⟨e,rfl,sig⟩

/-- For any known assertion committing the observer to the body's
existence, II.19 provides a perceived presentation. Its positive
record supports the *specific* assertion unless additional signals
could falsify it. A single positive signal suffices for existence. -/
theorem bodilyClaim (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (post : Regeneration.Postulate r i body outside)
    (loss : Regeneration.Interrupt r body outside base (d.date n))
    (a : Access d r body base n) (P : W → Prop) (commits : ∀ v, P v → f.holds v body)
    (known : Knows (fun s t => o.view (i.idea o.subject) s = o.view (i.idea o.subject) t)
      P (d.date n)) :
    through d body n ∧ evidence d body a (fun v => f.holds v body) ∧
    (evidence d body a P ↔ ∀ v, base (d.date n) = base v →
      (∀ z, a.signal (d.date n) z → a.signal v z) → P v) := by
  obtain ⟨_,_,_,gap,iff⟩ := byBodilySignals d h p ev reg post base loss a
  have live : knowsBody d body n := fun v same => commits v (known v same)
  obtain ⟨z,_,sig,_⟩ := byContact d a gap live
  refine ⟨iff.mp live,(evidenceIff d h reg a _).mpr ⟨⟨z,sig⟩,?_⟩,?_⟩
  · intro v _ more
    obtain ⟨_,_,need,active⟩ := a.physical v z (more z sig)
    exact r.present _ _ _ (active _ need)
  · rw [evidenceIff d h reg a P]
    exact ⟨And.right,fun holds => ⟨⟨z,sig⟩,holds⟩⟩

end Ethica.Proofs.II.BodilyKnowledge
