import Ethica.Proofs.Privation
import Ethica.Proofs.Destruction

namespace Ethica.Proofs.IV

open I II

variable {X A W K T N D : Type} {f : Frame X A W} {i : Ideas f}
  (b : EvidenceBook i W K) (h : Ground f) (law : b.Parallel)
  (q : Scope f T) (nature : X → W → N)
  (w : W) (now later : T) (image : K)

/-- A particular distinction suffices as a basis for attributing
the loss to an idea if a test of that distinction picks at least
one idea and each idea so picked accounts for the disappearance.
This does not require uniqueness of the sufficient cause. -/
def removalBy (feature : K → D) :=
  ∃ test : D → Prop, (∃ k, test (feature k)) ∧
    ∀ k, test (feature k) →
      III.AccountsFor q nature (b.idea w image) w now later (· = b.idea w k)

theorem removalIff (feature : K → D) :
    removalBy b q nature w now later image feature ↔
    ∃ k, ∀ j, feature j = feature k →
      III.AccountsFor q nature (b.idea w image) w now later (· = b.idea w j) := by
  constructor
  · rintro ⟨test,⟨k,yes⟩,all⟩
    exact ⟨k,fun j eq => all j (eq.symm ▸ yes)⟩
  · rintro ⟨k,all⟩
    exact ⟨fun d => d = feature k,⟨k,rfl⟩,all⟩

/-- III.4 supplies the contrast required for any proposed feature
that can single out a sufficient external cause. -/
theorem removalDistinguishes (here : q.present (b.idea w image) w now)
    (openEnd : OpenDuration q nature (b.idea w image) now later)
    (feature : K → D) (removed : removalBy b q nature w now later image feature) :
    ∃ k, feature k ≠ feature image ∧ b.idea w k ≠ b.idea w image ∧
      III.AccountsFor q nature (b.idea w image) w now later (· = b.idea w k) := by
  obtain ⟨k,all⟩ := (removalIff b q nature w now later image feature).mp removed
  have sufficient := all k rfl
  have lost : Loss q (b.idea w image) w now later :=
    ⟨here,sufficient w here rfl (fun _ _ => rfl)⟩
  obtain ⟨_,_,_,_,external⟩ := III.lossReport q nature lost openEnd
  have distinct (j) (eq : feature j = feature k) : b.idea w j ≠ b.idea w image := by
    obtain ⟨y,ident,diff,_⟩ := external _ (all j eq)
    exact (show y = b.idea w j from ident) ▸ diff
  exact ⟨k,fun eq => distinct image eq.symm rfl,distinct k rfl,sufficient⟩

include h law in
/-- IV.1. The positive image in a mistaken judgment is itself
true of its object. Truth as such cannot distinguish a remover
from the very thing it would have to remove. -/
theorem correctionStock (can : (K → Prop) → Prop) (prompt : X → Prop) (claim : W → Prop)
    (error : b.mistaken can prompt image claim w)
    (here : q.present (b.idea w image) w now)
    (openEnd : OpenDuration q nature (b.idea w image) now later) :
    b.correct w image ∧ b.missing can claim w ∧
      ¬ removalBy b q nature w now later image (b.correct w) := by
  obtain ⟨positive,privation,_⟩ := II.exclusionReport b h law can prompt image claim w
  refine ⟨positive image,(privation.mp error).2.2,fun attack => ?_⟩
  obtain ⟨k,distinguishes,_⟩ :=
    removalDistinguishes b q nature w now later image here openEnd _ attack
  exact distinguishes (propext ⟨fun _ => positive image,fun _ => positive k⟩)

include h in
/-- An intervening judgment can settle the question suggested by
an image without excluding the represented body from the sensory
record. The exclusion in II.17 concerns that record itself. -/
theorem stillAppears (m : Mind i) (record excluded : Nat → X → Prop)
    {x e : X} {start : Nat}
    (entry : record start e) (event : m.event m.body e)
    (joint : f.cause m.body e ∧ f.cause x e) (length : Nat)
    (retained : ∀ j, j ≤ length → ¬ excluded (start+j) x)
    (depiction : b.idea w image = i.idea e)
    (can more : (K → Prop) → Prop) (claim : W → Prop)
    (error : b.mistaken can (· = i.idea e) image claim w)
    (correction : b.excluded more claim w) :
    m.sees (b.idea w image) ∧
      (∀ j, j ≤ length → Appears m record excluded (start+j) x) ∧
      ¬ b.assents more (· = i.idea e) image claim w ∧
      ∃ stock, more stock ∧ ¬ can stock ∧ b.licenses w stock (fun t => ¬ claim t) := by
  have seen := (perceivedAffection m h event joint).1
  have remains := (II.appearanceReport m h entry event joint length retained).1
  have withdrawn : ¬ b.assents more (· = i.idea e) image claim w := fun yes => yes.2 correction
  exact ⟨depiction.symm ▸ seen,remains,withdrawn,
    (b.correction can _ image claim more error).mp (fun err => withdrawn err.1)⟩

end Ethica.Proofs.IV
