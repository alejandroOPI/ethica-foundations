import Ethica.Proofs.Loss
import Ethica.Proofs.Endeavour

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type} {d : Scene X}

/-- Parallelism for a specified operation. Choosing a different
operation in each possible future would change the intention. -/
def Means.pictures (r : Means d) (b : Bool) (u : d.a.Entity) :=
  r.serves b u ∧ PartII.Path (II.IdeaOrder d.a.frame d.a.ideas) d.viewer.mind (d.a.ideas.idea u)

theorem Means.pictureIff (r : Means d) (back : r.analyzed) (b : Bool) (u : d.a.Entity) :
    r.pictures b u ↔ r.begins b u := by
  have eq : d.viewer.mind = d.a.ideas.idea d.viewer.body := by
    rw [← (II.bodyReport d.viewer d.a.ground).1, II.Mind.mind, d.a.ideas.faithful]
  unfold pictures begins
  rw [eq]
  exact and_congr_right fun serves =>
    (II.byAnalysis d.a.ground.cognition d.a.ideas back _ _ ⟨b,serves⟩).symm

/-- The judgment concerns safety if a contemplated act goes ahead.
False is the feared injury. Each way of withholding the act has a
separate forecast on exactly the same alternatives. -/
structure Peril (d : Scene X) where
  World : Type
  Report : Type
  j : II.Judgment World Report Bool
  here : World
  cue : d.a.Entity
  date : Int
  record : Nat → d.a.Entity ⊕ (Int × Affect) → Prop
  now : Nat
  instead : d.a.Entity → World → X

namespace Peril

variable (p : Peril d) (r : Means d)

def possible (w : p.World) := p.j.signal w = p.j.signal p.here
def injury (_ : Peril d) := d.transition d.a.neutral (d.option true)
def safe (u : d.a.Entity) (w : p.World) :=
  d.a.body d.a.neutral ≤ d.a.body (p.instead u w)

def fear :=
  0 < p.date ∧ avoids p.injury ∧
    stirred p.record p.now (· = p.cue) (p.date,p.injury) ∧
    (∃ w, p.possible w ∧ p.j.reality w = false) ∧ ∃ w, p.possible w ∧ p.j.reality w = true

def learned := ∃ t, t < p.now ∧ p.record t (.inl p.cue) ∧ p.record t (.inr (p.date,p.injury))

theorem fearIff :
    p.fear ↔ 0 < p.date ∧ d.loss ∧ p.learned ∧ II.CanDoubt p.j p.here := by
  have retrieved : stirred p.record p.now (· = p.cue) (p.date,p.injury) ↔ p.learned := by
    rw [(featureHistory _ _ _ _).1]
    exact ⟨fun ⟨_,t,rfl,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨_,t,rfl,h⟩⟩
  unfold fear
  rw [retrieved,alternatives p.j p.here false]
  exact and_congr_right fun _ => and_congr_left fun _ => (d.transitionIff _ _).2

def escape := ∃ u, r.pictures false u ∧ ∀ w, p.possible w → p.safe u w

def expects (u : d.a.Entity) (v : d.a.Entity × p.World) :=
  v.1 = u ∧ p.possible v.2

def restraint := p.fear ∧ r.aims false p.expects (fun v => p.safe v.1 v.2)

/-- A belief in prevention must specify a single represented means
before the unresolved circumstances become known. -/
theorem restraintIff (back : r.analyzed) (relief : d.restores) :
    p.restraint r ↔ p.fear ∧ p.escape r := by
  constructor
  · rintro ⟨fear,_,u,begun,_,goal⟩
    exact ⟨fear,u,(r.pictureIff back _ _).mpr begun,
      fun w possible => goal (u,w) ⟨rfl,possible⟩⟩
  · rintro ⟨fear,u,route,safe⟩
    have motive : d.motive false := ⟨(p.fearIff.mp fear).2.1,relief⟩
    have effort := (representedMeans r back false motive ⟨u,route⟩).2.1
    exact ⟨fear,effort,u,(r.pictureIff back _ _).mp route,⟨(u,p.here),rfl,rfl⟩,
      fun v h => (congrArg (fun z => p.safe z v.2) h.1).mpr (safe v.2 h.2)⟩

theorem engagement (h : p.restraint r) : r.tries false := by
  obtain ⟨_,effort,u,start,_⟩ := h
  exact ⟨effort,u,start⟩

/-- Providing all candidates makes it possible to express the
difference between pointwise escape and a single effective plan. -/
def locallySafe := ∀ w, p.possible w → ∃ u, r.pictures false u ∧ p.safe u w

theorem information (observes : ∀ u w, r.pictures false u → p.possible w →
    (p.safe u w ↔ p.safe u p.here)) : p.escape r ↔ p.locallySafe r := by
  constructor
  · rintro ⟨u,route,ok⟩ w possible
    exact ⟨u,route,ok _ possible⟩
  · intro localPlan
    obtain ⟨u,route,ok⟩ := localPlan p.here rfl
    exact ⟨u,route,fun w viable => (observes u w route viable).mpr ok⟩

/-- When the subject acts, the two anticipated outcomes are
ordinary safety and the particular loss pictured in the alarm. -/
def proceed (w : p.World) := if p.j.reality w then d.a.neutral else d.option true

theorem prevention (back : r.analyzed) (relief : d.restores) (alarm : p.fear) :
    p.restraint r ↔ ∃ u, r.begins false u ∧
      (∀ w, p.possible w → d.a.mind d.a.neutral ≤ d.a.mind (p.instead u w)) ∧
      ∃ w, p.possible w ∧ d.a.mind (p.proceed w) < d.a.mind (p.instead u w) := by
  have safeIff (u w) : p.safe u w ↔ d.a.mind d.a.neutral ≤ d.a.mind (p.instead u w) := by
    have link := (parallelScales d.a.toMeasures (p.instead u w) d.a.neutral).1
    unfold safe
    omega
  rw [p.restraintIff r back relief,and_iff_right alarm]
  constructor
  · rintro ⟨u,path,ok⟩
    have secure (w) (possible : p.possible w) := (safeIff u w).mp (ok w possible)
    obtain ⟨w,possible,risk⟩ := alarm.2.2.2.1
    refine ⟨u,(r.pictureIff back _ _).mp path,secure,w,possible,?_⟩
    simp only [proceed,risk,Bool.false_eq_true,ite_false]
    exact Nat.lt_of_lt_of_le ((parallelScales d.a.toMeasures _ _).1.mp (p.fearIff.mp alarm).2.1)
      (secure w possible)
  · rintro ⟨u,start,all,_⟩
    exact ⟨u,(r.pictureIff back _ _).mpr start,fun w h => (safeIff u w).mpr (all w h)⟩

def preventable := d.restores ∧ p.fear ∧ p.escape r

theorem plan (h : p.preventable r) (back : r.analyzed) : p.restraint r :=
  (p.restraintIff r back h.1).mpr h.2

end Peril

end Ethica.Proofs.III
