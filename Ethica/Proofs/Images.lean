import Ethica.Proofs.Possibilities

namespace Ethica.Proofs.II

open I BodilyDispositions

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body x y e : X}
  {marks : X → K → Prop} {excludes : X → X → Prop} {t now : Nat}

namespace Imagery

def veto (body : X) (excludes : X → X → Prop) (n : Nat) (x : X) :=
  ∃ z, d.event n body z ∧ excludes z x

def carries (body : X) (marks : X → K → Prop) (n : Nat) (k : K) :=
  ∃ z, d.event n body z ∧ marks z k

def covered (body : X) (marks : X → K → Prop) (e : X) (n : Nat) :=
  ∀ k, marks e k → ∃ z, d.event n body z ∧ marks z k

/-- An interpretation of imagining x as present, indexed by the
original affection. Its content is traced to x. Every characteristic
mark must now occur in a perceived affection. An idea of a contrary
affection defeats the presentation. No current existence of x follows. -/
def presents (body : X) (marks : X → K → Prop) (excludes : X → X → Prop)
    (t : Nat) (e : X) (n : Nat) (x : X) :=
  t ≤ n ∧ d.event t body e ∧ (d.during t).sees (i.idea e) ∧
  f.holds (d.date t) x ∧ IncludesNature f e x ∧ IdeaOrder f i (i.idea x) (i.idea e) ∧
  (∃ k, marks e k) ∧
  (∀ k, marks e k → ∃ z, d.event n body z ∧ (d.during n).sees (i.idea z) ∧ marks z k) ∧
  ¬ ∃ z, d.event n body z ∧ (d.during n).sees (i.idea z) ∧ excludes z x

theorem defeated (h : Ground f) (reg : d.Registered r body)
    (stop : veto d body excludes now x) :
    ¬ presents d body marks excludes t e now x := by
  obtain ⟨z,ev,against⟩ := stop
  rintro ⟨_,_,_,_,_,_,_,_,clear⟩
  exact clear ⟨z,ev,d.represented h reg _ _ ev,against⟩

end Imagery

open Imagery

/-- II.17, for an affection produced jointly. Distinguish the
conditional "quamdiu ... sic affectum" from the duration of the
bodily configuration. The latter is measured independently. -/
theorem p17 (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body y e) (who : x = body ∨ x = y)
    (marked : ∃ k, marks e k) (later : t ≤ now) (clear : ¬ veto d body excludes now x) :
    presents d body marks excludes t e now x ↔ covered d body marks e now := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,all,_⟩ k key
    obtain ⟨z,ev,_,mark⟩ := all k key
    exact ⟨z,ev,mark⟩
  intro same
  have old := actual d.event r d.date hit
  have inc := p16 h.cognition (physical d.event r d.date t) hit
  have source : f.holds (d.date t) x ∧ IncludesNature f e x ∧
      IdeaOrder f i (i.idea x) (i.idea e) := by
    rcases who with rfl|rfl
    · exact ⟨old.1,inc.1,(inc.2.2 i).1⟩
    · exact ⟨old.2.1,inc.2.1,(inc.2.2 i).2⟩
  refine ⟨later,hit.1,d.represented h reg _ _ hit.1,source.1,source.2.1,source.2.2,
    marked,?_,?_⟩
  · intro k key
    obtain ⟨z,ev,mark⟩ := same k key
    exact ⟨z,ev,d.represented h reg _ _ ev,mark⟩
  · rintro ⟨z,ev,_,against⟩
    exact clear ⟨z,ev,against⟩

namespace Imagery

/-- Each carrier can be replaced. The local law compares the
population of a mark after loss and replenishment. -/
structure Balance (body : X) (marks : X → K → Prop) where
  count : Nat → K → Nat
  incoming : Nat → K → Nat
  outgoing : Nat → K → Nat
  book : ∀ n k, count (n+1) k + outgoing n k = count n k + incoming n k
  visible : ∀ n k, carries d body marks n k ↔ 0 < count n k

theorem untilExcluded (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (marked : ∃ k, marks e k)
    (b : Balance d body marks) (length : Nat)
    (replace : ∀ n, t ≤ n → n < t + length → ¬ veto d body excludes (n+1) x →
      ∀ k, marks e k → b.outgoing n k ≤ b.incoming n k)
    (clear : ∀ n, t ≤ n → n ≤ t + length → ¬ veto d body excludes n x) :
    ∀ n, t ≤ n → n ≤ t + length → presents d body marks excludes t e n x := by
  intro n le last
  apply (p17 d h reg hit (.inr rfl) marked le (clear n le last)).mpr
  intro k key
  apply (b.visible n k).mpr
  induction le with
  | refl => exact (b.visible t k).mp ⟨e,hit.1,key⟩
  | @step n step ih =>
    have bal := b.book n k
    have gain := replace n step last (clear (n+1) (Nat.le.step step) last) k key
    have pos := ih (by omega)
    exact Nat.lt_of_lt_of_le pos (Nat.le_of_add_le_add_right (bal.symm ▸ Nat.add_le_add_left gain _))

end Imagery
end Ethica.Proofs.II
