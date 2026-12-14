import Ethica.Proofs.AnswerParts

namespace Ethica.Proofs.II
open I Determination EssenceProduction AnswerParts
  III.BodilyDetermination

variable {X A W H Act K D N : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f H Act} {m : Mechanism f Act K D}
  {p : Production f} {part : X → Prop} {x y : X}

namespace EqualDirection

/-- Restrict explanations to other ideas consulted by this law.
The source row is already held fixed by Relative. -/
def other (i : Ideas f) (m : Mechanism f Act K D) (y z : X) :=
  (∃ a, i.idea a = z) ∧ z ≠ y ∧ ¬ Substance f z ∧ ∃ j k, m.uses (z,j) (y,k)

/-- The exact cost of dropping the target's own row from the explanation.
The rule may consult that row provided it makes no difference. -/
theorem withoutSelf (copy : Copies i m x) (mode : ¬ Substance f (i.idea x)) :
    Relative m (i.idea x) (other i m (i.idea x)) ↔
      ¬ changes m (· = i.idea x) (i.idea x) := by
  classical
  have full : Relative m (i.idea x) (fun z => ∃ a, i.idea a = z) := by
    apply up copy
    intro g r k u w same
    rw [show u = w from funext fun z => same z ⟨z,rfl⟩]
  constructor
  · rintro ok ⟨g,r,k,u,w,fixed,diff⟩
    let a := fun z => if z = i.idea x then w z else u z
    have ne : g ≠ i.idea x := fun eq => mode (eq ▸ r.1.1.1)
    apply diff
    refine (ok g r k u a (by simp [a,ne]) (fun z hz => by simp [a,hz.2.1])).trans ?_
    apply m.localAnswer
    intro z j use d
    by_cases eq : z = i.idea x
    · simp [a,eq]
    simpa [a,eq] using fixed z j use eq d
  intro no g r k u w source same
  let a := fun z => if z = i.idea x then u z else w z
  let b := fun z => if ∃ h, i.idea h = z then u z else a z
  have ne : g ≠ i.idea x := fun eq => mode (eq ▸ r.1.1.1)
  have row : u g = b g := by simp [b,a,ne,source]
  refine (full g r k u b row (fun z hz => by simp [b,hz])).trans ?_
  apply Eq.trans (b := m.answer g (i.idea x) k a)
  · apply m.localAnswer
    intro z j use d
    by_cases eq : z = i.idea x
    · simp [b,a,eq]
    by_cases sub : Substance f z
    · rw [r.1.2 _ sub,← row]
      simp [a,ne,source]
    by_cases hit : ∃ h, i.idea h = z
    · have hz := same z ⟨hit,eq,sub,j,k,use⟩
      simp [b,a,eq,hit,hz]
    simp [b,hit]
  · apply Classical.byContradiction
    exact fun diff => no ⟨g,r,k,a,w,fun z _ _ ne _ => by simp [a,ne],diff⟩

/-- A private failure is equivalent to a joint intervention on just
the omitted ideas. No assumption of finitely many inputs is required. -/
theorem gap {prior : X → Prop} (all : Relative m y prior)
    (modes : ∀ z, prior z → ¬ Substance f z) :
    ¬ Relative m y part ↔ changes m (fun z => prior z ∧ ¬ part z) y := by
  classical
  constructor
  · intro missing
    apply Classical.byContradiction
    intro none
    apply missing
    intro g r k u w source same
    let b := fun z => if prior z then u z else w z
    have row : u g = b g := by simp [b,source]
    refine (all g r k u b row (fun z hz => by simp [b,hz])).trans ?_
    apply Classical.byContradiction
    intro diff
    refine none ⟨g,r,k,b,w,?_,diff⟩
    intro z j _ outside d
    by_cases hz : prior z
    · by_cases has : part z
      · simp [b,hz,same z has]
      exact (outside ⟨hz,has⟩).elim
    simp [b,hz]
  rintro ⟨g,r,k,u,w,fixed,diff⟩ ok
  let b := fun z => if z = g ∨ part z then u z else w z
  apply diff
  refine (ok g r k u b (by simp [b]) (fun z hz => by simp [b,hz])).trans ?_
  apply m.localAnswer
  intro z j use d
  by_cases hit : z = g ∨ part z
  · have eq := fixed z j use (fun s => hit.elim
      (fun e => modes _ s.1 (e.symm ▸ r.1.1.1)) s.2) d
    simpa [b,hit] using eq
  simp [b,hit]

/-- Locality at the actual date includes even a consultation that
turns out to be dispensable for this particular answer. -/
theorem suppliers (supply : ∀ w z a, t.acts w z a → Supplied t m w z) {w a} (act : t.acts w y a)
    {z} (used : other i m y z) : f.cause z y ∧ ∃ b, t.acts w z b := by
  obtain ⟨_,_,_,j,k,use⟩ := used
  exact ⟨m.causal _ _ use,supply _ _ _ act k z j use⟩

/-- Given a sufficient stock, equality of its readings transfers
the entire relation of exercise. Even the empty set of acts transfers. -/
theorem transfer (law : Governed t m) {g} (r : Root f g)
    (full : Relative m y part) (w u) (base : Readout t m w g = Readout t m u g)
    (same : ∀ z, part z → Readout t m w z = Readout t m u z) :
    t.acts w y = t.acts u y := by
  funext a
  apply propext
  rw [law,law]
  unfold Fits
  simp only [r.1.2 _ (t.divine w).1,r.1.2 _ (t.divine u).1,full g r _ _ _ base same]

end EqualDirection

open EqualDirection

/-- II.36. Neither private sufficiency nor a comparison with the
object's tests enters the law directing every exercise. The comparison
enters when restricting a full explanation to ideas alone. -/
theorem p36 (h : Ground f) (book : Account p N)
    (analysis : FiniteAnalysis f (fun _ => True)) (law : Governed t m)
    (supply : ∀ w z a, t.acts w z a → Supplied t m w z) :
    ∃ g, Root f g ∧ ∀ x, f.inside (i.idea x) g ∧ Referral.Agreement i (i.idea x) x ∧
      (∀ w a, t.acts w (i.idea x) a ↔ Directs t m book.makes w g (i.idea x) a) ∧
      (∀ w a, t.acts w (i.idea x) a →
        ∀ z, other i m (i.idea x) z → f.cause z (i.idea x) ∧ ∃ b, t.acts w z b) ∧
      (∀ part, Relative m (i.idea x) part → ∀ w u, Readout t m w g = Readout t m u g →
        (∀ z, part z → Readout t m w z = Readout t m u z) →
        t.acts w (i.idea x) = t.acts u (i.idea x)) ∧
      (Copies i m x → ¬ Substance f (i.idea x) → ¬ changes m (· = i.idea x) (i.idea x) →
        Relative m (i.idea x) (other i m (i.idea x)) ∧
        ∀ part : X → Prop, ¬ Relative m (i.idea x) part ↔
          changes m (fun z => other i m (i.idea x) z ∧ ¬ part z) (i.idea x)) := by
  obtain ⟨g,r,all⟩ := II.p32 h i analysis
  obtain ⟨j,rj,acts⟩ := I.p26 h p book law supply
  rw [r.1.2 _ rj.1.1.1] at acts
  refine ⟨g,r,fun x => ⟨(all _).1,((all _).2.2 x).mp (.inl (i.faithful x)),
    fun w a => (acts w _ a).1,fun _ _ act _ use => suppliers supply act use,
    fun _ full => EqualDirection.transfer law r full,?_⟩⟩
  intro copy mode indep
  have full := (withoutSelf copy mode).mpr indep
  refine ⟨full,fun part => ?_⟩
  exact gap full (fun _ hz => hz.2.2.1)

end Ethica.Proofs.II
