import Ethica.Proofs.SharedKnowledge
import Ethica.Proofs.ConstitutiveAnswer

namespace Ethica.Proofs.II

open I CommonFeatures ConstitutiveAnswer EncounterJudgment
variable {X A W O Act L D V K : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {e : X} {key : L} {target : W → V}

namespace ConsequentIdeas

/-- II.40 scholium 2. Start from the property perceived at a bodily
encounter (II.38 or II.39). Further operations keep the same observer
and occasion, though the encounters need not all be the same. -/
inductive Reason (o : Observer i O) : {F : Type} → (W → F) → Prop where
  | internal {F : Type} {n : Nat} {body x z : X} {r : CausalAccount f}
      {feature : W → X → F} (d : Trials o Nat) (atNow : d.date n = o.now)
      (read : Perceived d r body n x z feature) : Reason o (fun v => feature v body)
  | external {F : Type} {n : Nat} {body x z : X} {r : CausalAccount f}
      {feature : W → X → F} (d : Trials o Nat) (atNow : d.date n = o.now)
      (read : Perceived d r body n x z feature) : Reason o (fun v => feature v x)
  | infer {R D E : Type} (facts : R → W → D) (combine : (R → D) → E)
      (premises : ∀ r, Reason o (facts r)) :
      Reason o (fun s => combine (fun r => facts r s))

theorem Reason.settled (route : Reason o target) :
    Profiles.Settled (o.view (i.idea o.subject)) target o.now := by
  induction route with
  | internal _ atNow read => exact atNow ▸ read.internal
  | external _ atNow read => exact atNow ▸ read.external
  | infer _ combine _ ih =>
    exact fun v same => congrArg combine (funext fun j => ih j v same)

/-- Common notions can disclose some of the tests at the first
idea. Require an encoding of the actual tests by the properties,
without assuming that the observer can read their answers. -/
theorem Reason.access (h : Ground f) (op : Operation p t l) {visible : L → Prop}
    (realized : ∀ k, visible k → ∃ value : W → D, Reason o value ∧
      ∀ v a, t.acts v (i.idea o.subject) a → l.test a k = value v) :
    readable o t l visible := by
  intro z first v same k showKey answer
  obtain ⟨_,_,unique,eq,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  have atFirst := (unique z first).trans eq
  subst z
  obtain ⟨value,route,reads⟩ := realized k showKey
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  have read (w) : Readout t l w (i.idea o.subject) k answer ↔ value w = answer := by
    obtain ⟨a,act,_⟩ := (all w (i.idea o.subject)).2
    exact ⟨fun ⟨b,hb,e⟩ => (reads _ _ hb).symm.trans e,
      fun e => ⟨a,act.1,(reads _ _ act.1).trans e⟩⟩
  rw [read,read,route.settled v same]

/-- Every unbounded explanatory path of this test passes through
one of the premise tests at a strictly earlier step. Finite branches
can end at a test with a fixed answer, regardless of the observer.
A mere path from one premise would allow other sources. -/
def follows (i : Ideas f) (l : Mechanism f Act L D)
    (premise : X → L → Prop) (e : X) (key : L) :=
  ∀ path : Nat → X × L, path 0 = (i.idea e,key) →
    (∀ n, l.uses (path (n+1)) (path n)) →
    ∃ n x k, path (n+1) = (i.idea x,k) ∧ premise x k

theorem throughPremises {visible : L → Prop} {premise : X → L → Prop}
    (fromThese : follows i l premise e key)
    (adequate : ∀ x k, premise x k → covered o l visible (i.idea x) k) :
    covered o l visible (i.idea e) key := by
  intro path start steps
  obtain ⟨n,x,k,hit,take⟩ := fromThese path start steps
  obtain ⟨m,atMind,seen⟩ := adequate x k take (fun j => path (n+1+j)) hit
    (fun j => steps (n+1+j))
  exact ⟨n+1+m,atMind,seen⟩

end ConsequentIdeas
open ConsequentIdeas

/-- Answer correctness under the infinite-path reading of II.40. Retain the sense of 'through this mind' of II.34,
at both premises and conclusion. The test paths need not have
bounded length. Answer correctness is separate from adequacy. -/
theorem answerFromPremises (o : Observer i O) (h : Ground f) (op : Operation p t l)
    {visible : L → Prop} {premise : X → L → Prop}
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible)
    (adequate : ∀ x k, premise x k → covered o l visible (i.idea x) k)
    (fromThese : follows i l premise e key) :
    covered o l visible (i.idea e) key ∧
    First o.toActivity (i.idea o.subject) ∧
    Profiles.Settled (o.view (i.idea o.subject)) target o.now ∧
    ∀ {K : Type} (b : EvidenceBook i W K) (can : (K → Prop) → Prop),
      FullAccount.Fit b can o.now → ∀ stock, can stock →
      (∀ v, b.agrees o.now v stock →
        o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) →
      ∀ answer, ¬ b.excluded can (fun v => target v = answer) o.now →
        decisive b can o.now target ∧ answer = target o.now := by
  have cover := throughPremises fromThese adequate
  obtain ⟨first,known⟩ := throughFirst o h op meaning access cover
  exact ⟨cover,first,known,fun b can fit _ use lift _ accepted =>
    (byAvailableAnswers o h op b can fit use lift meaning access cover accepted).2.2⟩

namespace ConsequentIdeas

/-- II.40 scholium 1. Count distinguishable bodily images in a
simultaneous presentation. A new name assigned from the image
cannot restore distinctions that were lost when it was formed. -/
theorem overload {n : Nat} (image : Fin (n+1) → Fin n) (name : Fin n → V) :
    ∃ a b, a ≠ b ∧ image a = image b ∧ name (image a) = name (image b) := by
  suffices lost : ¬ Function.Injective image by
    apply Classical.byContradiction
    intro no
    exact lost (fun {a b} eq => Classical.byContradiction fun diff =>
      no ⟨a,b,diff,eq,congrArg name eq⟩)
  clear name
  induction n with
  | zero => exact fun _ => Fin.elim0 (image 0)
  | succ n ih =>
    intro distinct
    let skip := (image 0).val
    have ne (a : Fin (n+1)) : (image a.succ).val ≠ skip := by
      intro eq
      exact Fin.succ_ne_zero a (distinct (Fin.ext eq))
    let smaller (a : Fin (n+1)) : Fin n :=
      ⟨if (image a.succ).val < skip then (image a.succ).val else (image a.succ).val - 1,
        by have := ne a; have h : skip < n+1 := (image 0).isLt; split <;> omega⟩
    apply ih smaller
    intro a b eq
    apply Fin.succ_inj.mp
    apply distinct
    apply Fin.ext
    have same := congrArg Fin.val eq
    dsimp only [smaller] at same
    have ha := ne a
    have hb := ne b
    split at same <;> split at same <;> omega

/-- If a universal is all the observer has retained, which
questions survive the confusion? Precisely those constant on the
class bearing this name, irrespective of its number of members. -/
theorem survives {B : Type} (image : W → B) (name : B → V) (question : W → D)
    (same : ∀ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v ↔
      name (image o.now) = name (image v)) :
    Profiles.Settled (o.view (i.idea o.subject)) question o.now ↔
      ∀ v, name (image o.now) = name (image v) → question o.now = question v :=
  ⟨fun known v eq => known v ((same v).mpr eq),fun known v eq => known v ((same v).mp eq)⟩

end ConsequentIdeas
end Ethica.Proofs.II
