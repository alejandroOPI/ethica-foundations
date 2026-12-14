import Ethica.Proofs.ResponseProfiles

namespace Ethica.Proofs.II.PresenceProfile

open I Profiles ExternalPresence BodilyDispositions Imagery

variable {X A W V K C M O D R : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} (d : Trials o Nat) {r : CausalAccount f}
  {body x e : X} {n t : Nat} (a : Panel r x body C M)
  {context : W → D} {signal : X → W → O}

/-- At each contact identify the particular response of x that
was tested, an independent variation of a different response, and
the dependence of this sensation on the tested response. -/
def Conditions (n : Nat) (context : W → D) (signal : X → W → O) :=
  ∀ e, contact d.event r d.date n body x e →
    ∃ c, a.profile (d.date n) c = e ∧ Variation a context (d.date n) c ∧
      a.localizes context (signal e) (d.date n) c

theorem incomplete (h : Ground f) (reg : d.Registered r body)
    (conditions : Conditions d a n context signal)
    (e : X) (hit : contact d.event r d.date n body x e) :
    ¬ Settled (signal e) a.profile (d.date n) := by
  obtain ⟨_,tested,change,locality⟩ := conditions e hit
  exact (p25 d h reg hit a tested change locality).2.incomplete

/-- II.26 corollary for a current image. An affection that mediates
knowledge of the source's existence leaves a question about how
that source would act in another setting unresolved. The limitation
is on that single sensation, not the whole constitutive view. -/
theorem corollary (h : Ground f) (reg : d.Registered r body) (ne : body ≠ x)
    (test : Test d r body n x) (conditions : Conditions d a n context signal)
    (known : knows d n x) :
    ∃ e c, Origin d r body n x e ∧ Partial a i (signal e) (d.date n) c e := by
  obtain ⟨e,here,gap⟩ := ExternalPresence.corollary d h reg ne test signal a.profile
    (incomplete d a h reg conditions) known
  obtain ⟨c,tested,change,locality⟩ := conditions e here.hit
  have part := (p25 d h reg here.hit a tested change locality).2
  exact ⟨e,c,here,{ part with incomplete := gap }⟩

/-- In a later image the original impression can be carried by a
different token. Ask about the source's profile at the time of
contact. A readout limited to the original sensation still cannot
distinguish the alternative. No assumption that x exists now. -/
theorem image (h : Ground f) (reg : d.Registered r body)
    (conditions : Conditions d a t context signal)
    (hit : contact d.event r d.date t body x e)
    {marks : X → K → Prop} {excludes : X → X → Prop}
    (presented : presents d body marks excludes t e n x)
    (read : W → R) (limited : ∀ v, signal e (d.date t) = signal e v → read (d.date t) = read v) :
    f.holds (d.date t) x ∧ (d.during t).sees (i.idea e) ∧
    (∃ z, d.event n body z ∧ (d.during n).sees (i.idea z)) ∧
    ¬ Settled read a.profile (d.date t) :=
  imageCorollary d hit presented signal a.profile read limited (incomplete d a h reg conditions)

variable {w : W} {c : C} {report : W → O}

/-- If one tested response is recoverable from a report, and fixes
all the other movements, the report suffices for this entire panel.
The observed response and the other responses can still differ. -/
theorem coupled
    (read : ∀ v, report w = report v → a.motion w c = a.motion v c)
    (linked : ∀ v, a.motion w c = a.motion v c → ∀ k, a.motion w k = a.motion v k) :
    Settled report a.profile w :=
  ((coupling a w c).mpr linked).refine
    (fun v eq => congrArg (a.output c) (read v eq))

/-- Even without a readable sensation, the proposed intervention at
an untested setting is impossible if the tested movement constrains
every other movement. -/
theorem obstruction
    (linked : ∀ v, a.motion w c = a.motion v c → ∀ k, a.motion w k = a.motion v k) :
    ¬ Variation a context w c := by
  intro change
  obtain ⟨k,ne,⟨m,diff⟩,vary⟩ := change.free
  obtain ⟨v,_,_,_,_,new,kept⟩ := vary m
  exact diff (new.symm.trans (linked v (kept c (Ne.symm ne)) k).symm)

end Ethica.Proofs.II.PresenceProfile
