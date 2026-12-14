import Ethica.Proofs.BodyContinuance
import Ethica.Proofs.DurationKnowledgeTests
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.II.BodyContinuanceTests

open I DurationKnowledge DurationKnowledgeTests

/-- Apply II.30 to every finite biography from the earlier tests.
Beyond the bound there are always two compatible lives whose ideas
of the successive sources disagree all the way up the regress. -/
theorem finiteLife (last : Nat) :
    let o := viewer (fun _ => 0) last
    ideas.object 15 = 4 ∧ First o.toActivity 15 ∧
    KnowsDuration clock (prior dates 4) 4 o.now ∧ ¬ KnowsDuration clock (o.view 15) 4 o.now ∧
    ∃ b, 0 < b ∧ ∀ n, b ≤ n → diverge dates (o.view 15) 4 o.now 0 n :=
  II.p30 _ ground powers (evidence (fun _ => 0) last) laws live dates 0
    (aligned _ (by decide)) (renew _ _ (by decide)) ⟨_,rfl,stop _ _ (by decide)⟩ (limited last)

open ExternalDurationTests (longClock longLaws longLive longDates)

def person := viewer (fun _ => 0) 0

/-- The actual life has no last date. A finite alternative has
exactly the same initial inventory. The body here is 4, distinct
from the external participant 5 studied on this same calendar. -/
theorem noActualEnd :
    (∀ t, longClock.present 4 person.now t) ∧
    ¬ exhaustion longClock 4 person.now ∧
    KnowsDuration longClock (prior longDates 4) 4 person.now ∧
    ¬ KnowsDuration longClock (person.view 15) 4 person.now ∧
    ∃ b, 0 < b ∧ ∀ n, b ≤ n → diverge longDates (person.view 15) 4 person.now 0 n := by
  have present (x t) : longClock.present x person.now t := Or.inr ⟨rfl,Or.inl rfl⟩
  have inventory (v) : snapshot longClock 0 v = snapshot clock 0 v := by
    funext z
    simp [snapshot,longClock,clock]
  have alignedNow (v) : longClock.present 4 v 0 ↔ frame.holds v 4 :=
    (congrFun (inventory v) 4).to_iff.trans (aligned 4 (by decide) v)
  have ending : canExpire longClock 4 person.now 0 := by
    refine ⟨(true,1),?_,2,?_⟩
    · funext x
      simp [snapshot,longClock,person,viewer]
    · intro n late y edge hit
      have eq : y = 5 := edge.2.2.1.2
      have ends : (1 : Nat) = 0 ∨ n ≤ 1 := (hit.resolve_left (by omega)).2
      omega
  obtain ⟨_,_,result⟩ := II.p30 person ground powers (evidence _ _) longLaws longLive longDates 0
    alignedNow (fun _ _ _ _ _ _ _ => ⟨_,rfl,present _ _⟩) ending
    (fun v eq => limited 0 v ((inventory _).symm.trans (eq.trans (inventory _))))
  refine ⟨present 4,?_,result⟩
  rintro ⟨k,ends⟩
  exact ends k (Nat.le_refl _) 5
    ⟨by decide,fun sub => (by decide : 5 ≠ 0) (Witness.only sub),⟨by decide,rfl⟩,
      Or.inr ⟨by decide,Or.inl rfl⟩⟩ (present 5 k)

/-- Allow infinitely many immediate sources of 1. For every positive
m, the pair 2m and 2m+1 support each other to date m plus a common
delay. Every pair supports 1. Each individual supplier is mortal. -/
def relayFrame : Frame Nat Nat (Bool × Nat) :=
  { frame with cause := fun y x => y = 0 ∨ x ≠ 0 }

def relay : Scope relayFrame Nat where
  present x w n := x = 0 ∨ w.1 = true ∧ (x = 1 ∨ n ≤ x/2 + w.2)
  direct _ _ := False
  via y x := x ≠ 0 ∧ 2 ≤ y ∧ (x = 1 ∨ y/2 = x/2)

private theorem relayGround : Ground relayFrame where
  classification := ground.classification
  cognition := fun _ _ h => h
  existing := ground.existing
  reasons := ⟨(sourceAccount relayFrame 0 (fun w _ => w.1 = true)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

private theorem relayLaws : DatedLaws relay where
  absolute _ _ _ _ bad := bad.elim
  transmits := by
    intro y x edge w n yes
    simp only [relay] at edge yes ⊢
    rcases yes with zero|⟨on,date⟩
    · omega
    exact Or.inr ⟨on,by omega⟩

private theorem relayLive (w : Bool × Nat) (n : Nat) : LiveAt relay w n := by
  intro x mode yes
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  obtain ⟨on,date⟩ := yes.resolve_left ne
  let y := if x = 1 then 2*(n+1) else if x%2 = 0 then x+1 else x-1
  have spec : y ≠ x ∧ 2 ≤ y ∧ (x = 1 ∨ y/2 = x/2) ∧ n ≤ y/2 + w.2 := by
    unfold y
    split <;> first | omega | split <;> omega
  exact Or.inr ⟨y,⟨spec.1,fun s => (by have := Witness.only s; omega),
    ⟨ne,spec.2.1,spec.2.2.1⟩,Or.inr ne⟩,Or.inr ⟨on,Or.inr spec.2.2.2⟩⟩

/-- The finite cover in finiteEnds cannot simply be dropped.
Renewal holds. Even across all compatible histories every supplier
eventually ends, yet the snapshot settles the duration of 1. -/
theorem endlessSupply :
    Ground relayFrame ∧ DatedLaws relay ∧ (∀ w n, LiveAt relay w n) ∧
    ModeWithGap relay 1 ∧ renewal relay 1 (true,0) 0 ∧
    (∀ w y, Link relay y 1 → ∃ k, ∀ n, k ≤ n → ¬ relay.present y w n) ∧
    ¬ canExpire relay 1 (true,0) 0 ∧
    KnowsDuration relay (snapshot relay 0) 1 (true,0) := by
  have on (v) (same : snapshot relay 0 (true,0) = snapshot relay 0 v) : v.1 = true :=
    ((Eq.mp (congrFun same 1) (Or.inr ⟨rfl,Or.inl rfl⟩)).resolve_left (by decide)).1
  refine ⟨relayGround,relayLaws,relayLive,
    ⟨fun s => (by decide : 1 ≠ 0) (Witness.only s),
      fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩,
    ?_,?_,?_,fun v eq _ => iff_of_true (Or.inr ⟨rfl,Or.inl rfl⟩) (Or.inr ⟨on v eq,Or.inl rfl⟩)⟩
  · intro y _ _ _ t _ _
    refine ⟨(true,t+1),?_,Or.inr ⟨rfl,Or.inr (by dsimp; omega)⟩⟩
    funext z
    simp [snapshot,relay]
  · intro w y link
    have size : 2 ≤ y := link.2.2.1.2.1
    exact ⟨y/2+w.2+1,fun n late yes => by simp only [relay] at yes; omega⟩
  · rintro ⟨v,eq,k,endAt⟩
    have present : relay.present 1 v k := Or.inr ⟨on v eq,Or.inl rfl⟩
    rcases relayLive v k 1 (fun s => (by decide : 1 ≠ 0) (Witness.only s)) present
      with ⟨_,bad⟩|⟨y,edge,hit⟩
    · exact bad
    · exact endAt k (Nat.le_refl _) y edge hit

end Ethica.Proofs.II.BodyContinuanceTests
