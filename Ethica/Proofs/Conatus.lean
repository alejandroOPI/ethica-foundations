import Ethica.Proofs.Destruction
import Ethica.Proofs.Capacity
import Ethica.PartIII.Reciprocity

namespace Ethica.Proofs.III

open PartIII

variable {S O V X A W Act : Type}

def Active (j : II.Judgment S O V) := ∃ law : O → V, ∀ s, law (j.signal s) = j.reality s
def Passive (j : II.Judgment S O V) :=
  ∃ s t, j.signal s = j.signal t ∧ j.reality s ≠ j.reality t

theorem fromReport (j : II.Judgment S O V) :
    (II.Adequate j → Active j) ∧ (¬ II.Adequate j → Passive j) := by
  refine ⟨fun clear => ⟨j.interpret, II.supportedTruth j clear⟩, ?_⟩
  intro inadequate
  obtain ⟨s, error⟩ := (II.reportError j).mpr inadequate
  obtain ⟨t, same, fits⟩ := j.supported s
  exact ⟨s, t, same, fun eq => error (fits.trans eq.symm)⟩

section

variable {f : I.Frame X A W} {i : II.Ideas f} {C : Type}
  {expr : X → A → Prop} {d : II.Concepts f expr C}

def AspectCause (i : II.Ideas f) (e : II.Roles d) (x y : X) :=
  f.cause x y ∧ e.via (.inl (i.aspect x)) y

theorem viaAspect (m : II.Mind i) (h : I.Ground f) (e : II.Roles d)
    (pass : II.Passage d) (singular : ∀ x, ¬ I.Substance f (i.idea x))
    (express : ∀ x, ¬ I.Substance f x → expr x (i.aspect x)) :
    ¬ AspectCause i e m.body m.mind ∧ ¬ AspectCause i e m.mind m.body := by
  obtain ⟨x, _, same, _⟩ := II.embodiedIdea m h
  have mind : ¬ I.Substance f m.mind := same.symm ▸ singular x
  have body := (II.bodyReport m h).2.2.2
  have diff : i.aspect m.body ≠ i.aspect m.mind := by
    rw [m.extended, same, i.thinking]
    exact Ne.symm i.distinct
  exact ⟨fun cause => diff (Sum.inl.inj
      (II.roleExclusion h d pass e mind (express _ mind) _ cause.2)),
    fun cause => diff (Sum.inl.inj
      (II.roleExclusion h d pass e body (express _ body) _ cause.2)).symm⟩

/-- Forming a mode requires the basic concept of its own attribute. -/
def OwnConcept (i : II.Ideas f) (d : II.Concepts f expr C) :=
  ∀ x, ¬ I.Substance f x → II.Requires d x (II.key d (i.aspect x))

/-- Interpret conceptual dependence between modes by the inventories
sufficient to form them. This condition does not mention attributes. -/
def StockLaw (d : II.Concepts f expr C) :=
  ∀ x y, ¬ I.Substance f x → ¬ I.Substance f y → f.needs x y →
    ∀ u, d.form x u → d.form y u

def PassNeeds (d : II.Concepts f expr C) :=
  ∀ x y, ¬ I.Substance f x → ¬ I.Substance f y → f.needs x y →
    ∀ c, II.Requires d y c → II.Requires d x c

theorem stockSufficient (law : StockLaw d) : PassNeeds d :=
  fun x y mx my needs _ req u ok => req u (law x y mx my needs u ok)

/-- Audit the weaker bridge. With identified indispensable concepts,
inheritance of individual requirements already separates dependencies
by aspect. A4 is still needed to say anything about causation. -/
theorem dependencyCost (h : I.Ground f) (pass : II.Passage d) (own : OwnConcept i d)
    (express : ∀ x, ¬ I.Substance f x → expr x (i.aspect x)) :
    PassNeeds d ↔ ∀ x y, ¬ I.Substance f x → ¬ I.Substance f y →
      f.needs x y → i.aspect y = i.aspect x := by
  constructor
  · intro law x y mx my needs
    have eq := II.requiredKey h d pass mx (express x mx) (law x y mx my needs _ (own y my))
    exact pass.recognizes x _ mx (express x mx) _ (Sum.inl.inj eq)
  · intro same x y mx my needs c req
    rw [II.requiredKey h d pass my (express y my) req, same x y mx my needs]
    exact own x mx

/-- Turn the exclusion of rival roles into an exclusion of causal
edges. Use the largest set of roles allowed by conceptual necessity. -/
theorem inheritedKeys (m : II.Mind i) (h : I.Ground f) (pass : II.Passage d)
    (singular : ∀ x, ¬ I.Substance f (i.idea x))
    (express : ∀ x, ¬ I.Substance f x → expr x (i.aspect x))
    (own : OwnConcept i d) (law : PassNeeds d) :
    ¬ f.cause m.body m.mind ∧ ¬ f.cause m.mind m.body := by
  let roles : II.Roles d := {
    via := fun role x => II.Requires d x (II.resource d role)
    a4 := fun _ _ need => need }
  have through (x y) (mx : ¬ I.Substance f x) (my : ¬ I.Substance f y) (cause : f.cause x y) :
      AspectCause i roles x y :=
    ⟨cause,law y x my mx (h.cognition _ _ cause) _ (own x mx)⟩
  obtain ⟨forward,back⟩ := viaAspect m h roles pass singular express
  have body := (II.bodyReport m h).2.2.2
  have mind : ¬ I.Substance f m.mind := singular m.subject
  exact ⟨fun cause => forward (through _ _ body mind cause),
    fun cause => back (through _ _ mind body cause)⟩

end

theorem reportIff (j : II.Judgment S O V) :
    (Active j ↔ II.Adequate j) ∧ (Passive j ↔ ¬ II.Adequate j) := by
  refine ⟨⟨?_, (fromReport j).1⟩, ⟨?_, (fromReport j).2⟩⟩
  · rintro ⟨law, correct⟩ s t same
    exact (correct s).symm.trans ((congrArg law same).trans (correct t))
  · rintro ⟨s, t, same, different⟩ clear
    exact different (clear s t same)

structure Life (world : World X) (S Act : Type) where
  alive : X → S → Prop
  internal : X → Act → Prop
  step : S → Act → S
  preserves : ∀ x s a, alive x s → internal x a → alive x (step s a)
  source : X → Act → Prop
  inclusion : ∀ x y a, world.internalTo y x → source y a → internal x a
  destruction : ∀ y x, world.canDestroy y x →
    ∃ s a, alive x s ∧ source y a ∧ ¬ alive x (step s a)

variable {world : World X} (l : Life world S Act)

include l in
theorem fromPreservation : E3P4 world := by
  intro y x threat inside
  obtain ⟨s, a, before, cause, after⟩ := l.destruction y x threat
  exact after (l.preserves x s a before (l.inclusion x y a inside cause))

include l in
theorem fromLifting (lift : DestructionLifts world) : E3P5 world :=
  e3p5_of_lifting world (fromPreservation l) lift

def Safeguard (l : Life world S Act) (x : X) (a : Act) :=
  l.internal x a ∧ ∀ s, l.alive x s → l.alive x (l.step s a)

theorem resistance (lift : DestructionLifts world)
    (power : ∀ x, world.expressesPower x) (response : OppositionImpliesResistance world)
    (available : ∀ x, ∃ a, l.internal x a) :
    ActiveStriving world ∧ ∀ x, ∃ a, Safeguard l x a := by
  refine ⟨active_reading world (structural_reading world power (fromLifting l lift)) response, fun x => ?_⟩
  obtain ⟨a, own⟩ := available x
  exact ⟨a, own, fun s alive => l.preserves x s a alive own⟩

theorem internalPreservation (x : X) : Safeguard l x = l.internal x :=
  funext fun a => propext ⟨And.left, fun own => ⟨own, fun s h => l.preserves x s a h own⟩⟩

theorem persists (x : X) (path : Nat → S) (acts : Nat → Act)
    (start : l.alive x (path 0)) (moves : ∀ n, path (n+1) = l.step (path n) (acts n))
    (alone : ∀ n, l.internal x (acts n)) :
    ∀ n, l.alive x (path n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    have safe : Safeguard l x (acts n) := by rw [internalPreservation l]; exact alone n
    rw [moves]
    exact safe.2 _ ih

include l in
theorem destructiveIdea (lift : DestructionLifts world) {idea body mind : X}
    (embodied : world.internalTo body mind) (excludes : world.canDestroy idea body) :
    ¬ world.internalTo idea mind :=
  e3p10 world (fromLifting l lift) embodied excludes

variable (a : Appraisal X)

theorem pursueGain {x : X} (benefit : a.body a.neutral < a.body x) : a.effort x :=
  a.prefers _ _ a.baseline ((parallelScales a.toMeasures _ _).1.mp benefit)

theorem compensatedRelief {x relief : X} (loss : a.body x < a.body a.neutral)
    (compensated : a.body a.neutral - a.body x ≤ a.body relief - a.body a.neutral) :
    a.effort relief :=
  pursueGain a (by omega)

theorem pairedMemory {episode exclude : Nat → X → Prop} {x y : X} {t now : Nat} (earlier : t < now)
    (together : episode t x ∧ episode t y) :
    (II.Trace episode exclude now x → II.Recalled episode exclude now y) ∧
    (II.Trace episode exclude now y → II.Recalled episode exclude now x) :=
  ⟨II.memoryReport earlier together, II.memoryReport earlier together.symm⟩

end Ethica.Proofs.III
