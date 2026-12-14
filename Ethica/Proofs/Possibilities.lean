import Ethica.Proofs.ObjectPerception
import Ethica.Proofs.BodilyDispositions
import Ethica.Proofs.Capacity

namespace Ethica.Proofs.II

open I III BodilyDispositions

variable {S T X V A W : Type} {f : Frame X A W} {i : Ideas f}

/-- Keep the same individual's constitutive acts, order, objects and
information function. Only the occasion and actual events vary. -/
structure Trials (o : Observer i V) (S : Type) where
  date : S → W
  actual : ∀ s y, o.act y → f.holds (date s) y
  fidelity : ∀ s x, f.holds (date s) (i.idea x) → f.holds (date s) x
  event : S → X → X → Prop

variable {o : Observer i V} (d : Trials o S) {r : CausalAccount f}

def Trials.during (s : S) : Observer i V := { o with
  now := d.date s
  actual := d.actual s
  fidelity := d.fidelity s }

/-- Contrast all perceptions with perceptions of bodily events.
The latter require an event and its perception in the *same* trial. -/
def Trials.able (y : X) := ∃ s, (d.during s).sees y

def Trials.bodily (body y : X) :=
  ∃ s e, d.event s body e ∧ (d.during s).sees y ∧ i.idea e = y

/-- II.A4 is used just once. The observer has the same objects
throughout the trials, even if particular sensations change. -/
structure Trials.Registered (r : CausalAccount f) (body : X) : Prop where
  laws : ∀ s, Registration (d.during s) r (d.event s)
  felt : ∃ s e, d.event s body e ∧ (d.during s).sees (i.idea e)
  vary : ¬ o.object body → ∀ s e, d.event s body e →
    ∃ v, o.view (i.idea o.subject) (d.date s) = o.view (i.idea o.subject) v ∧
      ¬ f.holds v (i.idea e)

variable {body : X}

theorem Trials.represented (h : Ground f) (reg : d.Registered r body) :
    ∀ s e, d.event s body e → (d.during s).sees (i.idea e) := by
  obtain ⟨t,e,hit,felt⟩ := reg.felt
  have member := feltBody (event := d.event t) (d.during t)
    ⟨e,hit,felt⟩ (fun absent => reg.vary absent t)
  exact fun s => p12 (d.during s) h (reg.laws s) body member

/-- A repertoire records possibilities, without counting the same
event twice if it recurs. -/
theorem Trials.imageIff (h : Ground f) (reg : d.Registered r body) (y : X) :
    d.bodily body y ↔ ∃ e, repertoire d.event body e ∧ i.idea e = y := by
  constructor
  · rintro ⟨s,e,hit,_,eq⟩
    exact ⟨e,⟨s,hit⟩,eq⟩
  · rintro ⟨e,⟨s,hit⟩,rfl⟩
    exact ⟨s,e,hit,d.represented h reg s e hit,rfl⟩

theorem Trials.threshold (h : Ground f) (reg : d.Registered r body) (k : Nat) :
    Fits (repertoire d.event body) k ↔ Fits (d.bodily body) k := by
  constructor
  · rintro ⟨es,hit,inj⟩
    refine ⟨fun j => i.idea (es j),fun j => (d.imageIff h reg _).mpr ⟨_,hit j,rfl⟩,?_⟩
    intro j l eq
    exact inj (by simpa only [i.faithful] using congrArg i.object eq)
  · rintro ⟨ys,seen,inj⟩
    have decode (j) : repertoire d.event body (i.object (ys j)) ∧
        i.idea (i.object (ys j)) = ys j := by
      obtain ⟨e,hit,eq⟩ := (d.imageIff h reg _).mp (seen j)
      rw [← eq,i.faithful]
      exact ⟨hit,rfl⟩
    refine ⟨fun j => i.object (ys j),fun j => (decode j).1,?_⟩
    intro j l eq
    exact inj ((decode j).2.symm.trans ((congrArg i.idea eq).trans (decode l).2))

/-- Postulate III at a chosen threshold. Distinguish what happens
in the body from what happens in something acted on by it. -/
def Trials.receives (r : CausalAccount f) (body : X) (n : Nat) :=
  Fits (repertoire (received d.event r d.date) body) n

/-- II.14. The threshold n is supplied by the bodily postulate.
The comparative clause is exact for perceptions of these bodily
events. For the unrestricted mind the conclusion is a lower bound. -/
theorem byRegisteredTrials (h : Ground f) (reg : d.Registered r body) {n : Nat}
    (many : d.receives r body n) :
    Fits d.able n ∧
    (∀ e, repertoire d.event body e → d.able (i.idea e)) ∧
    (∀ k, Fits (repertoire d.event body) k ↔ Fits (d.bodily body) k) := by
  have all := d.threshold h reg
  refine ⟨?_,?_,all⟩
  · obtain ⟨es,hit,inj⟩ := many
    have family : Fits (repertoire d.event body) n := by
      refine ⟨es,?_,inj⟩
      intro j
      obtain ⟨s,_,contact⟩ := hit j
      exact ⟨s,contact.1⟩
    obtain ⟨ys,seen,distinct⟩ := (all n).mp family
    refine ⟨ys,?_,distinct⟩
    intro j
    obtain ⟨s,_,_,present,_⟩ := seen j
    exact ⟨s,present⟩
  · rintro e ⟨s,hit⟩
    exact ⟨s,d.represented h reg s e hit⟩

/-- Postulate VI supplies a bound when a received disposition
controls the complete response to fixed external tests. -/
theorem Trials.byResponse (h : Ground f) (reg : d.Registered r body)
    {n : Nat} (trials : Fin n → S) (response : X → X → X → Prop)
    (law : ResponseLaw (received d.event r d.date) body
      (outward d.event body r d.date) response)
    (distinct : Distinguishes (outward d.event body r d.date) trials) :
    d.receives r body n ∧ Fits d.able n := by
  obtain ⟨es,inj,hit⟩ := lowerBound _ _ _ _ _ law distinct
  have many : d.receives r body n := ⟨es,hit,inj⟩
  exact ⟨many,(byRegisteredTrials d h reg many).1⟩

/-- A strict comparison by finite tests. This formulation also
applies when one side admits arbitrarily large finite families. -/
def moreWays (before after : X → Prop) :=
  ∃ k, Fits after k ∧ ¬ Fits before k

theorem Trials.moreIff (d' : Trials o T) (h : Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body) :
    moreWays (repertoire d.event body) (repertoire d'.event body) ↔
      moreWays (d.bodily body) (d'.bodily body) := by
  unfold moreWays
  simp only [d.threshold h reg,d'.threshold h reg']

end Ethica.Proofs.II
