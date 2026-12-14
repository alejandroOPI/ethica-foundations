import Ethica.Proofs.Images
import Ethica.Proofs.Coactivation

namespace Ethica.Proofs.II

open I BodilyDispositions Imagery Coactivation

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body cue e : X}
  {marks : X → X → K → Prop} {excludes : X → X → Prop} {t now : Nat}

/-- The encoding can distinguish the contributions of two sources
to one affection. It concerns the original occasion alone. -/
def Imagery.recorded (r : CausalAccount f) (body : X) (a : Archive X K)
    (marks : X → X → K → Prop) (t : Nat) :=
  ∀ x, a.met t x → ∃ z, contact d.event r d.date t body x z ∧
    ∀ k, marks x z k ↔ a.code x k

/-- At a probe, a complete physical cue pattern excites the output
marks of responding traces. This coupling concerns bodily events only.
It does not require the responses to share the original event token. -/
def Imagery.coupled (body : X) (a : Archive X K) (marks : X → X → K → Prop)
    (now : Nat) (cue : X) :=
  (∀ k, a.code cue k → carries d body (marks cue) now k) →
    ∀ x k, a.code x k → a.active now cue k → carries d body (marks x) now k

/-- II.18. All the companions from a single encounter are imagined
on the very occasion of the cue. The proof queries the archive with
the cue alone. No choice of a past encounter is supplied to it. -/
theorem p18 (h : Ground f) (reg : d.Registered r body) (a : Archive X K)
    (past : t < now) (met : a.met t cue) (input : recorded d r body a marks t)
    (original : ∀ k, marks cue e k ↔ a.code cue k)
    (cut : ∀ k, a.pattern t k → a.depth k ≤ a.impacts t k)
    (keep : ∀ k, a.pattern t k → ∀ u, t < u → u ≤ now → ¬ a.erased t u k)
    (link : coupled d body a marks now cue)
    (trigger : presents d body (marks cue) excludes t e now cue) :
    ∀ x, a.met t x → ¬ veto d body excludes now x →
      ∃ z, contact d.event r d.date t body x z ∧ presents d body (marks x) excludes t z now x := by
  have probe : ∀ k, a.code cue k → carries d body (marks cue) now k := by
    intro k key
    obtain ⟨_,_,_,_,_,_,_,current,_⟩ := trigger
    obtain ⟨z,hit,_,matchKey⟩ := current k ((original k).mpr key)
    exact ⟨z,hit,matchKey⟩
  have response := replay a past met cut keep
  intro x thenMet clear
  obtain ⟨z,hit,code⟩ := input x thenMet
  obtain ⟨k,key⟩ := a.nonempty x
  refine ⟨z,hit,(p17 d h reg hit (.inr rfl)
    ⟨k,(code k).mpr key⟩ (Nat.le_of_lt past) clear).mpr ?_⟩
  intro j mark
  have encoded := (code j).mp mark
  exact link probe x j encoded (response x thenMet j encoded)

end Ethica.Proofs.II
