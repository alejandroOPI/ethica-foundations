import Ethica.Proofs.Strength
import Ethica.Proofs.Possibilities

namespace Ethica.Proofs.III.PerceptualCounts

variable {X A W : Type} {f : I.Frame X A W} {i : II.Ideas f}

/-- The extra perceptions can themselves be canonical ideas. What
matters here is whether they represent one of the bodily events. -/
def Extra (i : II.Ideas f) (B M : X → Prop) (y : X) :=
  M y ∧ ¬ ∃ e, B e ∧ i.idea e = y

variable {B M : X → Prop} {b m t : Nat}

/-- Enumerate the ideas of the bodily family followed by all the
other perceptions. Faithfulness prevents collisions within the first
family. The definition of the second keeps the two families disjoint. -/
theorem splitCount (represented : ∀ e, B e → M (i.idea e))
    (body : Capacity B b) (extra : Capacity (Extra i B M) t) :
    Capacity M (b + t) := by
  obtain ⟨g,one,events⟩ := (listCapacity _ _).mpr body
  obtain ⟨h,two,rest⟩ := (listCapacity _ _).mpr extra
  have first (j) := (events _).mpr ⟨j,rfl⟩
  have last (j) := (rest _).mpr ⟨j,rfl⟩
  have disjoint (j k) : i.idea (g j) ≠ h k :=
    fun eq => (last k).2 ⟨_,first j,eq⟩
  let both : Fin (b + t) → X := Fin.addCases (fun j => i.idea (g j)) h
  apply (listCapacity _ _).mp
  refine ⟨both,?_,fun y => ⟨fun seen => ?_,?_⟩⟩
  · intro j k eq
    cases j using Fin.addCases <;> cases k using Fin.addCases <;> simp [both] at eq ⊢
    · exact congrArg (Fin.castAdd t) (one (by
        simpa only [i.faithful] using congrArg i.object eq))
    · exact (disjoint _ _ eq).elim
    · exact (disjoint _ _ eq.symm).elim
    · exact congrArg (Fin.natAdd b) (two eq)
  · by_cases found : ∃ e, B e ∧ i.idea e = y
    · obtain ⟨e,inside,rfl⟩ := found
      obtain ⟨j,rfl⟩ := (events e).mp inside
      exact ⟨Fin.castAdd t j,by simp [both]⟩
    · obtain ⟨j,rfl⟩ := (rest y).mp ⟨seen,found⟩
      exact ⟨Fin.natAdd b j,by simp [both]⟩
  · rintro ⟨j,rfl⟩
    cases j using Fin.addCases <;> simp [both]
    · exact represented _ (first _)
    · exact (last _).1

theorem balance (represented : ∀ e, B e → M (i.idea e))
    (body : Capacity B b) (mind : Capacity M m) (extra : Capacity (Extra i B M) t) :
    b + t = m := by
  have count := splitCount represented body extra
  exact Nat.le_antisymm (mind.2 _ count.1) (count.2 _ mind.1)

/-- The residual count is determined once the two finite capacities
are given. It need not be postulated as a third measurement. -/
theorem remainder (represented : ∀ e, B e → M (i.idea e))
    (body : Capacity B b) (mind : Capacity M m) :
    b ≤ m ∧ Capacity (Extra i B M) (m - b) := by
  obtain ⟨g,_,all⟩ := (listCapacity _ _).mpr mind
  obtain ⟨t,extra⟩ := finiteCapacity (items := Extra i B M)
    ((List.finRange m).map g) (by
      intro y h
      obtain ⟨j,rfl⟩ := (all y).mp h.1
      exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have eq := balance represented body mind extra
  exact ⟨by omega,by rwa [show m - b = t by omega]⟩

variable {B₀ B₁ M₀ M₁ : X → Prop} {b₀ b₁ m₀ m₁ t₀ t₁ : Nat}

/-- II.14 read comparatively. When bodily capacity increases, a net
loss among the other perceptions is harmless precisely below the size
of that increase. The identities of the remaining extras may change. -/
theorem strictIff (r₀ : ∀ e, B₀ e → M₀ (i.idea e)) (r₁ : ∀ e, B₁ e → M₁ (i.idea e))
    (body₀ : Capacity B₀ b₀) (body₁ : Capacity B₁ b₁)
    (mind₀ : Capacity M₀ m₀) (mind₁ : Capacity M₁ m₁)
    (other₀ : Capacity (Extra i B₀ M₀) t₀) (other₁ : Capacity (Extra i B₁ M₁) t₁)
    (gain : b₀ < b₁) : m₀ < m₁ ↔ t₀ - t₁ < b₁ - b₀ := by
  have eq₀ := balance r₀ body₀ mind₀ other₀
  have eq₁ := balance r₁ body₁ mind₁ other₁
  omega

/-- A gain measured on the physical scale is passed on to the
mental scale under the same exact condition on the raw counts. -/
theorem scaledIff (r₀ : ∀ e, B₀ e → M₀ (i.idea e)) (r₁ : ∀ e, B₁ e → M₁ (i.idea e))
    (body₀ : Capacity B₀ b₀) (body₁ : Capacity B₁ b₁)
    (mind₀ : Capacity M₀ m₀) (mind₁ : Capacity M₁ m₁)
    (other₀ : Capacity (Extra i B₀ M₀) t₀) (other₁ : Capacity (Extra i B₁ M₁) t₁)
    {physical mental : Nat → Nat}
    (ps : ∀ n k, n < k → physical n < physical k)
    (ms : ∀ n k, n < k → mental n < mental k)
    (gain : physical b₀ < physical b₁) :
    mental m₀ < mental m₁ ↔ t₀ - t₁ < b₁ - b₀ :=
  (scaleComparison ms _ _).trans (strictIff r₀ r₁ body₀ body₁ mind₀ mind₁ other₀ other₁
    ((scaleComparison ps _ _).mp gain))

/-- The three comparisons of III.11 with a common, possibly nonzero
number of other perceptions. Each scale can be calibrated separately. -/
theorem stableComparison (r₀ : ∀ e, B₀ e → M₀ (i.idea e)) (r₁ : ∀ e, B₁ e → M₁ (i.idea e))
    (body₀ : Capacity B₀ b₀) (body₁ : Capacity B₁ b₁)
    (mind₀ : Capacity M₀ m₀) (mind₁ : Capacity M₁ m₁)
    (other₀ : Capacity (Extra i B₀ M₀) t) (other₁ : Capacity (Extra i B₁ M₁) t)
    {physical mental : Nat → Nat}
    (ps : ∀ n k, n < k → physical n < physical k)
    (ms : ∀ n k, n < k → mental n < mental k) :
    (physical b₀ < physical b₁ ↔ mental m₀ < mental m₁) ∧
    (physical b₁ < physical b₀ ↔ mental m₁ < mental m₀) ∧
    (physical b₀ = physical b₁ ↔ mental m₀ = mental m₁) := by
  have eq₀ := balance r₀ body₀ mind₀ other₀
  have eq₁ := balance r₁ body₁ mind₁ other₁
  have up := scaleComparison ps b₀ b₁
  have down := scaleComparison ps b₁ b₀
  have more := scaleComparison ms m₀ m₁
  have less := scaleComparison ms m₁ m₀
  exact ⟨by omega,by omega,by omega⟩

open II II.BodilyDispositions

theorem moreWaysIff (before : Capacity B b) (after : Capacity M m) :
    moreWays B M ↔ b < m := by
  constructor
  · rintro ⟨k,yes,no⟩
    have small := after.2 k yes
    have large := mt (fitsIffCount before k).mpr no
    omega
  · exact fun gt => ⟨m,after.1,fun fit => Nat.not_le_of_gt gt (before.2 m fit)⟩

variable {V S T : Type} {o : Observer i V} {r : I.CausalAccount f}
  {d : Trials o S} {d' : Trials o T} {body : X} {n₀ n₁ : Nat}

/-- Two series of trials of one observer. II.14 gives two lower
bounds from external contacts. To compare all perceptions we count
the entire bodily repertoires and the perceptions outside each image.
No separate measure of mental capacity is assumed. -/
theorem trialComparison (h : I.Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body)
    (many : d.receives r body n₀) (many' : d'.receives r body n₁)
    (before : Capacity (repertoire d.event body) b₀)
    (after : Capacity (repertoire d'.event body) b₁)
    (other : Capacity (Extra i (repertoire d.event body) d.able) t₀)
    (other' : Capacity (Extra i (repertoire d'.event body) d'.able) t₁)
    (gain : moreWays (repertoire d.event body) (repertoire d'.event body)) :
    n₀ ≤ b₀ + t₀ ∧ n₁ ≤ b₁ + t₁ ∧
    Capacity d.able (b₀ + t₀) ∧ Capacity d'.able (b₁ + t₁) ∧
    (moreWays d.able d'.able ↔ t₀ - t₁ < b₁ - b₀) := by
  obtain ⟨fit,rep,_⟩ := II.byRegisteredTrials d h reg many
  obtain ⟨fit',rep',_⟩ := II.byRegisteredTrials d' h reg' many'
  have first := splitCount rep before other
  have last := splitCount rep' after other'
  exact ⟨first.2 _ fit,last.2 _ fit',first,last,(moreWaysIff first last).trans
    (strictIff rep rep' before after first last other other' ((moreWaysIff before after).mp gain))⟩

/-- Calibrating the two finite repertoires as in III.11. Equality of
extra counts suffices for agreement in both directions, without
requiring that all the mind's ideas report bodily changes. -/
theorem trialScales (h : I.Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body)
    (many : d.receives r body n₀) (many' : d'.receives r body n₁)
    (before : Capacity (repertoire d.event body) b₀)
    (after : Capacity (repertoire d'.event body) b₁)
    (other : Capacity (Extra i (repertoire d.event body) d.able) t)
    (other' : Capacity (Extra i (repertoire d'.event body) d'.able) t)
    {physical mental : Nat → Nat}
    (ps : ∀ n k, n < k → physical n < physical k)
    (ms : ∀ n k, n < k → mental n < mental k) :
    Capacity d.able (b₀ + t) ∧ Capacity d'.able (b₁ + t) ∧
    (physical b₀ < physical b₁ ↔ mental (b₀ + t) < mental (b₁ + t)) ∧
    (physical b₁ < physical b₀ ↔ mental (b₁ + t) < mental (b₀ + t)) ∧
    (physical b₀ = physical b₁ ↔ mental (b₀ + t) = mental (b₁ + t)) := by
  have rep := (II.byRegisteredTrials d h reg many).2.1
  have rep' := (II.byRegisteredTrials d' h reg' many').2.1
  have first := splitCount rep before other
  have last := splitCount rep' after other'
  exact ⟨first,last,stableComparison rep rep' before after first last other other' ps ms⟩

end Ethica.Proofs.III.PerceptualCounts
