import Ethica.Proofs.IntellectualContent
import Ethica.Proofs.Reasons

namespace Ethica.Proofs.I.IntellectTests

open Witness Intellect

/-- Keep the Part I world and its many attributes. In a description
of the substance component k accounts for aspects 0 through k.
D4 holds of the substance, with no change to the modes. -/
def reaches (a k : Nat) := a ≤ k

def full (_ : Nat) := True

theorem d4 : ∀ s, Substance frame s → ∀ a,
    frame.has s a ↔ Appears reaches full a := by
  intro s hs a
  rw [only hs]
  exact ⟨fun _ => ⟨a,trivial,Nat.le_refl _⟩,fun _ => Or.inl rfl⟩

theorem positive (n : Nat) {field : Nat → Prop} (access : field n) :
    ¬ Account reaches field full (fun _ => False) := by
  intro empty
  obtain ⟨_,no,_⟩ := empty.2 n access ⟨n,trivial,Nat.le_refl _⟩
  exact no

/-- Every finite part of a single infinite presentation has an
irredundant explanation. The presentation as a whole has none:
after deleting any index, a strictly higher one still works. -/
theorem noMinimum :
    Ground frame ∧ Account reaches full full full ∧
    (∀ xs : List Nat, ∃ u, Account reaches (· ∈ xs) full u ∧ Minimal reaches (· ∈ xs) full u) ∧
    ¬ ∃ u, Account reaches full full u ∧ Minimal reaches full full u := by
  refine ⟨ground,⟨fun _ => id,fun _ _ => id⟩,?_,?_⟩
  · intro xs
    have given : Account reaches (· ∈ xs) full full := ⟨fun _ => id,fun _ _ => id⟩
    obtain ⟨u,_,hu,least,_⟩ := finiteField given ⟨xs,fun _ => id⟩
    exact ⟨u,hu,least⟩
  · rintro ⟨u,given,least⟩
    obtain ⟨k,part,_⟩ := given.2 0 trivial ⟨0,trivial,Nat.le_refl _⟩
    obtain ⟨a,_,_,_,alone⟩ := visible given least part
    obtain ⟨j,hj,high⟩ := given.2 (a+k+1) trivial ⟨_,trivial,Nat.le_refl _⟩
    unfold reaches at high
    have eq := alone j hj (show a ≤ j by omega)
    omega

/-- The actual I.30 reduction still works in the case above. Its
components need not be identifiable from the appearances. -/
theorem unbounded :
    ¬ ThroughAttribute frame literal ∧
    ∃ u, Account reaches full full u ∧ (∀ a, frame.has 0 a ∧ Appears reaches u a) ∧
      ¬ Expressed reaches full full full := by
  constructor
  · intro via
    obtain ⟨_,_,same⟩ := via 0 sub
    cases same
  have here : frame.holds true 0 := Or.inl rfl
  obtain ⟨g,r,_,scope⟩ := p30 ground (fun _ => full) reaches d4 full full here
    (fun _ => positive 0 trivial) (fun _ => ⟨fun _ => id,fun _ _ => id⟩)
  have eq := only r.1.1.1
  subst g
  rcases scope with ⟨_,⟨u,_,given,_,_,covers⟩,exactly⟩ | ⟨mode,_⟩
  · exact ⟨u,given,fun a => covers a trivial,fun exactClaim =>
      noMinimum.2.2.2 ⟨full,noMinimum.2.1,(exactly.mp exactClaim).1⟩⟩
  · exact (mode.2.1 rfl).elim

/-- An account containing only k is sufficient and irredundant for
aspect zero. Another such explanation can share nothing with it. -/
theorem one (k : Nat) :
    Account reaches (· = 0) full (· = k) ∧ Minimal reaches (· = 0) full (· = k) := by
  refine ⟨⟨fun _ _ => trivial,?_⟩,?_⟩
  · rintro _ rfl _
    exact ⟨k,rfl,Nat.zero_le _⟩
  · intro u sub given
    obtain ⟨j,hj,_⟩ := given.2 0 rfl ⟨0,trivial,Nat.le_refl _⟩
    rintro _ rfl
    exact sub j hj ▸ hj

theorem alternatives :
    Minimal reaches (· = 0) full (· = 0) ∧ ¬ Common reaches (· = 0) full ∧
      ¬ Expressed reaches (· = 0) full (· = 0) := by
  have fail : ¬ Common reaches (· = 0) full := by
    intro common
    obtain ⟨_,⟨rfl,eq⟩,_⟩ := (common _ _ (one 0).1 (one 1).1).2 0 rfl ⟨0,trivial,Nat.le_refl _⟩
    contradiction
  exact ⟨(one 0).2,fail,fun claim => fail ((commonIff (one 0).1 (one 0).2).mpr claim)⟩

/-- Retaining a redundant but true constituent defeats the stronger
claim that every mentioned constituent is seen. -/
theorem surplus :
    Account reaches (· = 1) full (fun k => k ≤ 1) ∧
    ¬ ∃ a, a = 1 ∧ reaches a 0 := by
  refine ⟨⟨fun _ _ => trivial,?_⟩,?_⟩
  · rintro _ rfl _
    exact ⟨1,Nat.le_refl _,Nat.le_refl _⟩
  · rintro ⟨_,rfl,impossible⟩
    exact Nat.not_succ_le_zero _ impossible

/-- D4 directly, with different labels for substance and every
attribute. Two acts concern that same bearer under different fields.
A third concerns a mode which is absent in the other state. -/
def object : Nat → Nat
  | 0 => 0
  | 1 => 0
  | _ => 1

def field (i a : Nat) := i = 1 ∨ (i = 0 ∧ a = 2)

theorem mixed :
    (∀ a, literal.thing 0 ≠ literal.aspect 0 a) ∧
    Expressed Eq (field 0) (frame.has 0) (field 0) ∧
    Expressed Eq (field 1) (frame.has 0) (field 1) ∧
    (∀ a, field 1 a) ∧ ¬ field 0 3 ∧
    ModeOf frame (object 2) 0 ∧ ¬ frame.holds false (object 2) := by
  have actual : ∀ i, True → ∃ w, frame.holds w (object i) :=
    fun _ _ => ⟨true,Or.inr rfl⟩
  have positiveField : ∀ i, True → Substance frame (object i) → ∃ a, field i a := by
    intro i _ s
    match i with
    | 0 => exact ⟨2,Or.inr ⟨rfl,rfl⟩⟩
    | 1 => exact ⟨0,Or.inl rfl⟩
    | _+2 => exact (Nat.one_ne_zero (only s)).elim
  obtain ⟨g,r,scope⟩ := directRange ground object field (fun _ => True) actual positiveField
  have eq := only r.1.1.1
  subst g
  have first := ((scope 0 trivial).2.resolve_right fun h => h.1.2.1 rfl)
  have second := ((scope 1 trivial).2.resolve_right fun h => h.1.2.1 rfl)
  have third := ((scope 2 trivial).2.resolve_left fun h => Nat.one_ne_zero h.1)
  exact ⟨fun _ same => (by cases same),first.2.2.2,second.2.2.2,fun _ => Or.inl rfl,
    by simp [field],third.1,fun h => h.elim Nat.one_ne_zero Bool.false_ne_true⟩

open ReasonTests in
theorem absent :
    (∀ w x, representedAt dormant w x) ∧ ¬ ∃ w, dormant.holds w 1 :=
  ⟨allNatures partialDomain,fun ⟨w,h⟩ => (unrealized.2.2.2.2.2.2.1 w).2 h⟩

end Ethica.Proofs.I.IntellectTests
