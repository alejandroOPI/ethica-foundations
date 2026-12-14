import Ethica.Proofs.BodilyKnowledge
import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.II

open I PartII BodilyDispositions IdeaEvents Imagery

variable {X A W K V O U L D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} (d : Trials o Nat) {r : CausalAccount f}
  {body x e : X} {n t : Nat}

namespace ExternalPresence

/-- Factive knowledge at the first idea. A presentation of a body
as present can outlast the body and is treated separately below. -/
def knows (n : Nat) (x : X) :=
  Knows (fun s v => o.view (i.idea o.subject) s = o.view (i.idea o.subject) v)
    (fun v => f.holds v x) (d.date n)

/-- What this observer receives from a current encounter. The
source and body contribute to one exercised rule. The immediate
image takes this very affection as its mark. -/
structure Origin (r : CausalAccount f) (body : X) (n : Nat) (x e : X) : Prop where
  hit : contact d.event r d.date n body x e
  seen : (d.during n).sees (i.idea e)
  source : contributes i (d.date n) x e
  included : IncludesNature f e x
  image : presents d body Eq (fun _ _ => False) n e n x

/-- Only the currently tested bodily responses can supply a signal.
The observer need not distinguish all differences of signal.
For the test, remove x. Do not introduce a new response and keep
each already exercised rule for a tested response that omits x.
Rules depending on x can fail. Other events are unconstrained. -/
structure Test (r : CausalAccount f) (body : X) (n : Nat) (x : X) where
  gate : X → Prop
  received : ∀ e, gate e → input r (d.date n) body e → d.event n body e
  localView : ∀ v, (∀ e, gate e → (input r (d.date n) body e ↔ input r v body e)) →
    o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v
  remove : ∃ v, ¬ f.holds v x ∧
    (∀ e, gate e → input r v body e → input r (d.date n) body e) ∧
    ∀ e, gate e → ∀ req, r.rule e req → req body → ¬ req x →
      (∀ z, req z → r.exerts (d.date n) z e) → ∀ z, req z → r.exerts v z e

/-- II.12, II.16 and II.17 supply the ideas. II.7 carries the
source's causal contribution into their conceptual order. -/
theorem origin (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date n body x e) : Origin d r body n x e := by
  have live := actual d.event r d.date hit
  have cause := physical d.event r d.date n _ _ _ hit x (.inr rfl)
  refine ⟨hit,d.represented h reg n e hit.1,
    ⟨live.2.1,live.2.2,p7Forward h.cognition i (.edge cause)⟩,
    (p16 h.cognition (physical d.event r d.date n) hit).2.1,?_⟩
  apply (p17 d h reg hit (.inr rfl) ⟨e,rfl⟩ (Nat.le_refl n) ?_).mpr
  · exact fun _ key => ⟨e,hit.1,key⟩
  · exact fun ⟨_,_,bad⟩ => bad

/-- One need not assume that every possible cause of an occurrence
is present. Registration preserves the exercised source in this rule. -/
theorem byContact (reg : d.Registered r body) (member : o.object body)
    (hit : contact d.event r d.date n body x e) : knows d n x := by
  obtain ⟨event,_,_,_,_,part,acts⟩ := hit
  exact fun v same => r.present v x e
    ((reg.laws n).stable body e member event x (acts _ part) v same)

/-- On the reverse route, find a particular signal lost in the
test. Every currently exercised rule with the body as input for
that signal must also use the external source. -/
theorem indispensable (test : Test d r body n x) (known : knows d n x) :
    ∃ e, test.gate e ∧ input r (d.date n) body e ∧
      ∀ req, r.rule e req → req body →
        (∀ z, req z → r.exerts (d.date n) z e) → req x := by
  obtain ⟨v,away,old,keep⟩ := test.remove
  have lost : ∃ e, test.gate e ∧ input r (d.date n) body e ∧ ¬ input r v body e := by
    apply Classical.byContradiction
    intro none
    apply away
    apply known v
    apply test.localView
    exact fun e key => ⟨fun yes => Classical.byContradiction
      (fun no => none ⟨e,key,yes,no⟩),old e key⟩
  obtain ⟨e,key,hit,no⟩ := lost
  refine ⟨e,key,hit,fun req law part acts => ?_⟩
  exact Classical.byContradiction fun missing =>
    no ⟨req,law,part,keep e key req law part missing acts⟩

theorem fromKnowledge (ne : body ≠ x) (test : Test d r body n x) (known : knows d n x) :
    ∃ e, contact d.event r d.date n body x e := by
  obtain ⟨e,key,hit,all⟩ := indispensable d test known
  have here := test.received e key hit
  obtain ⟨req,law,member,acts⟩ := hit
  exact ⟨e,here,ne,req,law,member,all req law member acts,acts⟩

/-- Exact cost of the converse under registration. Where x never
acts jointly, failure to distinguish its absence at this view is
enough. The stronger physical test above constructs such a world. -/
theorem converseIff (reg : d.Registered r body) (member : o.object body) :
    (knows d n x → ∃ e, contact d.event r d.date n body x e) ↔
    ((∀ e, ¬ contact d.event r d.date n body x e) ↔
      ∃ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v ∧
        ¬ f.holds v x) := by
  constructor
  · intro implication
    constructor
    · intro none
      apply Classical.byContradiction
      intro missing
      obtain ⟨e,hit⟩ := implication (fun v same =>
        Classical.byContradiction (fun absent => missing ⟨v,same,absent⟩))
      exact none e hit
    · rintro ⟨v,same,away⟩ e hit
      exact away (byContact d reg member hit v same)
  · intro law known
    apply Classical.byContradiction
    intro none
    obtain ⟨v,same,away⟩ := law.mp (fun e hit => none ⟨e,hit⟩)
    exact away (known v same)

/-- II.26 corollary at the encounter. This concerns the signal of
one affection taken alone. It places no bound on what the mind can
learn by comparing several reports. -/
theorem corollary (h : Ground f) (reg : d.Registered r body) (ne : body ≠ x)
    (test : Test d r body n x) (signal : X → W → O) (profile : W → U)
    (gap : ∀ e, contact d.event r d.date n body x e →
      ¬ Profiles.Settled (signal e) profile (d.date n)) (known : knows d n x) :
    ∃ e, Origin d r body n x e ∧ ¬ Profiles.Settled (signal e) profile (d.date n) := by
  obtain ⟨e,hit⟩ := fromKnowledge d ne test known
  exact ⟨e,origin d h reg hit,gap e hit⟩

/-- At a later image ask what could be recovered about the original
source from that sensation. A reading of the old signal cannot add
a distinction it lacked. The current carriers are perceived, but
the original external source need not exist at the later date. -/
theorem imageCorollary {marks : X → L → Prop} {excludes : X → X → Prop}
    (hit : contact d.event r d.date t body x e)
    (image : presents d body marks excludes t e n x)
    (signal : X → W → O) (profile : W → U) (read : W → D)
    (limited : ∀ v, signal e (d.date t) = signal e v → read (d.date t) = read v)
    (gap : ∀ z, contact d.event r d.date t body x z →
      ¬ Profiles.Settled (signal z) profile (d.date t)) :
    f.holds (d.date t) x ∧ (d.during t).sees (i.idea e) ∧
    (∃ z, d.event n body z ∧ (d.during n).sees (i.idea z)) ∧
    ¬ Profiles.Settled read profile (d.date t) := by
  obtain ⟨_,_,seen,was,_,_,⟨k,key⟩,now,_⟩ := image
  obtain ⟨z,hitNow,seenNow,_⟩ := now k key
  exact ⟨was,seen,⟨z,hitNow,seenNow⟩,
    fun clear => gap e hit (Profiles.Settled.refine clear limited)⟩

end ExternalPresence

open ExternalPresence

/-- II.26. The II.13 identification fixes the subject. At a given
trial, under source removal and local access, the first view
establishes the existence of an external body just when an idea
of a current joint affection mediates it. -/
theorem p26 (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (ne : body ≠ x) (test : Test d r body n x) :
    o.subject = body ∧ (knows d n x ↔ ∃ e, Origin d r body n x e) ∧
    (knows d n x ↔ ∃ e, contact d.event r d.date n body x e) := by
  obtain ⟨only,eq,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have member := (only _).mpr rfl
  have iff : knows d n x ↔ ∃ e, contact d.event r d.date n body x e :=
    ⟨fromKnowledge d ne test,fun ⟨_,hit⟩ => byContact d reg member hit⟩
  exact ⟨eq,⟨fun known => by
    obtain ⟨e,hit⟩ := iff.mp known
    exact ⟨e,origin d h reg hit⟩,fun ⟨e,org⟩ => iff.mpr ⟨e,org.hit⟩⟩,iff⟩

end Ethica.Proofs.II
