import Ethica.Proofs.Images
import Ethica.Proofs.Impressions

namespace Ethica.Proofs.II.ReturningImage

open I Impressions Imagery BodilyDispositions

/-- Record zero is the state resulting from the last driven tick.
Record n is taken after n complete circuits. Presence at each
record concerns the source of the incoming impulse. -/
def instant (threshold width height n : Nat) :=
  threshold + n * period width height

def sample {X : Type} (x : X) (threshold width height n : Nat) :=
  withSource (visitor x threshold) threshold width height (instant threshold width height n)

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} (d : Trials o Nat) {r : CausalAccount f}
  {body x e : X} {marks : X → K → Prop} {excludes : X → X → Prop}
  {threshold width height : Nat}

/-- A readout has to identify the marks in the bodily record on each
sample. It may discard some physical information. No claim that
equal marks suffice to identify their external origin is required. -/
structure Recording (body x : X) (marks : X → K → Prop) (read : Scene → K → Prop)
    (threshold width height : Nat) : Prop where
  source : ∀ n, f.holds (d.date n) x ↔
    visitor x threshold (instant threshold width height n - 1) = some x
  marksAt : ∀ n k, carries d body marks n k ↔ read (sample x threshold width height n) k

variable {read : Scene → K → Prop}

/-- A repeated reading is separated from the last driven impression
by a tick at a different position. No impulse from x accompanies
any return. -/
theorem returns (x : X) (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height)
    (n : Nat) (later : 0 < n) :
    let t := instant threshold width height n
    visitor x threshold (t-1) = none ∧
    (withSource (visitor x threshold) threshold width height (t-1)).fluid =
      ⟨(-1,0),east⟩ ∧
    sample x threshold width height n = sample x threshold width height 0 := by
  cases n with
  | zero => omega
  | succ k =>
    intro t
    obtain ⟨_,gone,after,same,_⟩ := afterDeparture x threshold width height positive hw hh k
    have periodPositive : 0 < (k+1)*period width height :=
      Nat.mul_pos (Nat.succ_pos k) (by unfold period; omega)
    have time : t = threshold + (k+1)*period width height := rfl
    refine ⟨gone _ (by omega),?_,?_⟩
    · rw [visit,time,show threshold + (k+1)*period width height - 1 =
        threshold + ((k+1)*period width height - 1) by omega]
      exact (reactivated threshold width height positive hw hh k).2.1
    · simpa only [sample,instant,Nat.zero_mul,Nat.add_zero] using same

/-- Transfer the physical recurrence to the marks of the original
event, allowing a different carrier at every return. -/
theorem renewed (record : Recording d body x marks read threshold width height)
    (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height)
    (original : d.event 0 body e) (n : Nat) (later : 0 < n) :
    ¬ f.holds (d.date n) x ∧ covered d body marks e n := by
  obtain ⟨away,_,same⟩ := returns x positive hw hh n later
  refine ⟨fun present => ?_,?_⟩
  · have here := (record.source n).mp present
    rw [away] at here
    contradiction
  · intro k mark
    apply (record.marksAt n k).mpr
    rw [same]
    exact (record.marksAt 0 k).mp ⟨e,original,mark⟩

/-- II.17 corollary. Perceiving the new affections with the original
marks revives the presentation, subject to current exclusions. The
old causal rule need not fire again after the agent's departure. -/
theorem reappear (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date 0 body x e) (marked : ∃ k, marks e k)
    (record : Recording d body x marks read threshold width height)
    (positive : 0 < threshold) (hw : 0 < width) (hh : 0 < height)
    (n : Nat) (later : 0 < n) :
    ¬ f.holds (d.date n) x ∧
    (presents d body marks excludes 0 e n x ↔ ¬ veto d body excludes n x) := by
  obtain ⟨gone,all⟩ := renewed d record positive hw hh hit.1 n later
  exact ⟨gone,fun visible stop => defeated d h reg stop visible,
    fun clear => (p17 d h reg hit (Or.inr rfl) marked (Nat.zero_le _) clear).mpr all⟩

end Ethica.Proofs.II.ReturningImage
