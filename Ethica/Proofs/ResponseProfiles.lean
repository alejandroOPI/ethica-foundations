import Ethica.Proofs.LocalKnowledge
import Ethica.Proofs.ExternalPresence
import Ethica.Proofs.CompositeMind

namespace Ethica.Proofs.II

open I PartII IdeaEvents BodilyDispositions

variable {W X A C M D V O : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {x y body e : X} {w : W}

namespace Profiles

/-- A profile of dispositions, indexed by possible settings. The
act of one earlier contributor can have different consequences in
different settings. The output names a possible joint affection,
not a sensation that the observer has to register here and now. -/
structure Panel (r : CausalAccount f) (x y : X) (C M : Type) where
  source : X
  motion : W → C → M
  output : C → M → X
  test : W → C → W
  faithful : ∀ c, Function.Injective (output c)
  possible : ∀ v, f.holds v x → f.holds v y → ∀ c,
    ∃ req, r.rule (output c (motion v c)) req ∧ req x ∧ req y ∧
      ∀ z, req z → r.exerts (test v c) z (output c (motion v c))

variable (a : Panel r x y C M)

def Panel.profile (v : W) (c : C) := a.output c (a.motion v c)

/-- All other determinants of this report are collected in context.
Holding them and the response at this one setting fixed suffices to
hold the sensation fixed. The two bodies retain their roles. -/
def Panel.localizes (context : W → D) (signal : W → O) (w : W) (c : C) :=
  ∀ v, f.holds v x → f.holds v y → context w = context v →
    a.profile w c = a.profile v c → signal w = signal v

/-- A test of independence upstream of the response. The new motion
can be selected in one untested setting while all the others remain
as they were. No assertion about the observer occurs here. -/
structure Variation (context : W → D) (w : W) (c : C) : Prop where
  prior : input r w a.source x
  singular : ¬ Substance f a.source
  ordered : ¬ Involves f a.source x
  free : ∃ k, k ≠ c ∧ (∃ m, m ≠ a.motion w k) ∧
    ∀ m, ∃ v, f.holds v x ∧ f.holds v y ∧ context w = context v ∧
      input r v a.source x ∧ a.motion v k = m ∧ ∀ j, j ≠ k → a.motion w j = a.motion v j

variable {context : W → D} {signal : W → O} {c : C}

/-- The signal would need to recover all the distinct movements
that can affect the profile. -/
theorem profileIff :
    Settled signal a.profile w ↔ Settled signal a.motion w := by
  constructor
  · intro fixed v same
    exact funext fun k => a.faithful k (congrFun (fixed v same) k)
  · intro fixed v same
    exact funext fun k => congrArg (a.output k) (congrFun (fixed v same) k)

/-- If the response to just this setting is the report, sufficiency
amounts to the other movements being fixed by this one. -/
theorem coupling (w : W) (c : C) :
    Settled (fun v => a.profile v c) a.profile w ↔
      ∀ v, a.motion w c = a.motion v c → ∀ k, a.motion w k = a.motion v k := by
  rw [profileIff]
  exact ⟨fun fixed v eq => congrFun (fixed v (congrArg (a.output c) eq)),
    fun law v same => funext (law v (a.faithful c same))⟩

def Alternative (signal : W → O) (w : W) (c : C) :=
  ∃ v k, k ≠ c ∧ signal w = signal v ∧ a.profile w c = a.profile v c ∧
    a.profile w k ≠ a.profile v k ∧ a.motion w k ≠ a.motion v k ∧
    input r v a.source x ∧ input r (a.test w k) x (a.profile w k) ∧
    input r (a.test v k) x (a.profile v k)

theorem alternative (other : f.holds w y) (change : Variation a context w c)
    (locality : a.localizes context signal w c) : Alternative a signal w c := by
  obtain ⟨k,apart,⟨m,diff⟩,vary⟩ := change.free
  obtain ⟨v,left,right,same,prior,updated,keep⟩ := vary m
  have fixed : a.profile w c = a.profile v c :=
    congrArg (a.output c) (keep c (Ne.symm apart))
  have motion : a.motion w k ≠ a.motion v k := fun eq => diff (updated.symm.trans eq.symm)
  obtain ⟨req,rule,_,active⟩ := change.prior
  obtain ⟨s,law,key,_,acts⟩ := a.possible w (r.sufficient _ _ rule _ active) other k
  obtain ⟨t,law',key',_,acts'⟩ := a.possible v left right k
  exact ⟨v,k,apart,locality v left right same fixed,fixed,
    fun eq => motion (a.faithful k eq),motion,prior,⟨s,law,key,acts⟩,⟨t,law',key',acts'⟩⟩

/-- Trace a missing distinction to a prior singular contributor.
There is positive conceptual involvement even where the particular
sensation cannot distinguish all of the contributor's effects. -/
structure Partial (i : Ideas f) (signal : W → O) (w : W) (c : C) (e : X) : Prop where
  tested : a.profile w c = e
  included : IncludesNature f e x
  order : IdeaOrder f i (i.idea x) (i.idea e)
  earlier : IdeaParts.Strict i (i.idea a.source) (i.idea x)
  active : contributes i w a.source x
  sourceMode : ¬ Substance f a.source
  inherited : Path (IdeaOrder f i) (i.idea a.source) (i.idea e)
  variation : Alternative a signal w c
  hidden : ¬ Settled signal a.motion w
  incomplete : ¬ Settled signal a.profile w

theorem dependence (h : Ground f) (other : f.holds w y) (tested : a.profile w c = e)
    (incl : IncludesNature f e x) (link : IdeaOrder f i (i.idea x) (i.idea e))
    (change : Variation a context w c) (locality : a.localizes context signal w c) :
    Partial a i signal w c e := by
  obtain ⟨_,_,_,_,_,dep⟩ := exercised r i h change.prior
  have strict : IdeaParts.Strict i (i.idea a.source) (i.idea x) := by
    obtain ⟨_,law,key,_⟩ := change.prior
    exact (IdeaParts.strictIff h.cognition i (.edge (r.produces _ _ law _ key))).mpr change.ordered
  have alt := alternative a other change locality
  have hiddenWitness := alt
  obtain ⟨v,k,_,same,_,_,motion,_⟩ := hiddenWitness
  have hidden : ¬ Settled signal a.motion w := missing.mpr ⟨v,k,same,motion⟩
  exact ⟨tested,incl,link,strict,dep,change.singular,joinPath dep.2.2 (.edge link),alt,hidden,
    fun clear => hidden ((profileIff a).mp clear)⟩

end Profiles

open Profiles

variable {o : Observer i V} (d : Trials o Nat) {n : Nat} {signal : W → O}
  {context : W → D} {c : C}

/-- II.25. The actual affection includes the external contributor
in the specific respect in which it determines the recipient. -/
theorem p25 (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date n body x e)
    (a : Panel r x body C M) (tested : a.profile (d.date n) c = e)
    (change : Variation a context (d.date n) c)
    (locality : a.localizes context signal (d.date n) c) :
    (d.during n).sees (i.idea e) ∧ Partial a i signal (d.date n) c e := by
  have inc := p16 h.cognition (physical d.event r d.date n) hit
  exact ⟨d.represented h reg n e hit.1,dependence a h (actual d.event r d.date hit).1
    tested inc.2.1 (inc.2.2 i).2 change locality⟩

/-- II.27. Use the same argument for the recipient, whose responses
to other possible circumstances are at issue. No exchange of the two
participants is involved. -/
theorem p27 (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date n body x e)
    (a : Panel r body x C M) (tested : a.profile (d.date n) c = e)
    (change : Variation a context (d.date n) c)
    (locality : a.localizes context signal (d.date n) c) :
    (d.during n).sees (i.idea e) ∧ Partial a i signal (d.date n) c e := by
  have inc := p16 h.cognition (physical d.event r d.date n) hit
  exact ⟨d.represented h reg n e hit.1,dependence a h (actual d.event r d.date hit).2.1
    tested inc.1 (inc.2.2 i).1 change locality⟩

end Ethica.Proofs.II
