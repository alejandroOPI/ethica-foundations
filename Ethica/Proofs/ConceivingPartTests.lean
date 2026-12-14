import Ethica.Proofs.ConceivingParts
import Ethica.Proofs.AttributeTests

namespace Ethica.Proofs.I.ConceivingPartTests

open ConceivingParts Models AttributeTests

/-- A putative whole 0 and a family of proper substantial parts
1, 2, ... . Each has just its own attribute. No law of composition
is assumed. All are present at both states. -/
def parts (x : Nat) := x ≠ 0

theorem retain (x : Nat) (member : parts x) :
    Substance islands x ∧ x ≠ 0 := ⟨sub _ _ _,member⟩

theorem d4 : Perceives islands islands.has Eq :=
  directPerception islands.has (fun _ _ => Iff.rfl)

theorem used (b : Nat) : aid islands parts b ↔ b ≠ 0 := by
  constructor
  · rintro ⟨x,member,eq⟩
    exact Eq.subst (motive := parts) eq member
  · exact fun ne => ⟨b,ne,rfl⟩

def shown (form : Nat → (Nat → Prop) → Prop) :=
  presents islands.has Eq form 0 0

def separately (form : Nat → (Nat → Prop) → Prop) :=
  ∀ x, parts x → ∃ u, shown form u ∧ ∀ b, islands.has x b → ¬ u b

def together (form : Nat → (Nat → Prop) → Prop) :=
  ∃ u, shown form u ∧ ∀ b, aid islands parts b → ¬ u b

theorem each (form : Nat → (Nat → Prop) → Prop)
    (ex : Exchangeable islands id form) (dropAid : Omission islands id form) :
    separately form := by
  obtain ⟨_,disc,unity,fixed,_⟩ := withoutPairwise
  exact partByPart islands islands.has Eq form d4 disc unity fixed
    ex dropAid (sub _ _ 0) (a := 0) rfl parts retain
    (fun x _ => ⟨x,rfl,fun _ h => Eq.symm h⟩)

/-- Each conception requires one extra aid. Even a two-element
successful stock and an omission for each individual part do
not give joint omission without closure under intersection. -/
def extra (a : Nat) (u : Nat → Prop) := u a ∧ ∃ b, b ≠ a ∧ u b

theorem alternate :
    Exchangeable islands id extra ∧ Omission islands id extra ∧
    extra 0 (fun b => b ∈ [0,1]) ∧ separately extra ∧
    ¬ Combine (extra 0) ∧ ¬ together extra := by
  have ex : Exchangeable islands id extra := by
    rintro _ a _ _ _ perm inv key _ ⟨yes,b,ne,seen⟩
    change perm a = a at key
    exact ⟨by simpa only [key] using yes,perm b,fun eq =>
      ne ((inv b).symm.trans ((congrArg perm eq).trans key)),by simpa only [inv] using seen⟩
  have dropAid : Omission islands id extra := by
    intro _ a _ _
    exact ⟨fun b => b ≤ a+1,⟨by omega,a+1,by omega,by omega⟩,a+2,
      (by simp),by omega⟩
  have finite : extra 0 (fun b => b ∈ [0,1]) := ⟨by simp,1,Nat.one_ne_zero,by simp⟩
  have no : ¬ together extra := by
    rintro ⟨u,⟨_,_,b,ne,inU⟩,none⟩
    exact none b ((used b).mpr ne) inU
  refine ⟨ex,dropAid,finite,each extra ex dropAid,?_,no⟩
  obtain ⟨_,disc,unity,fixed,_⟩ := withoutPairwise
  exact fun combine => no (jointly islands islands.has Eq extra d4 disc unity fixed ex dropAid
    (sub _ _ 0) (a := 0) rfl parts retain combine ⟨_,finite,[0,1],fun _ h _ => h⟩)

/-- Reuse the cofinite inventories of I.10. An intersection can
discard every specified finite family. It cannot discard all parts. -/
theorem infinitelyMany :
    Exchangeable islands id cofinite ∧ Omission islands id cofinite ∧
    Combine (cofinite 0) ∧ separately cofinite ∧
    (∀ xs : List Nat, ∃ u, shown cofinite u ∧ ∀ x ∈ xs, parts x → ¬ u x) ∧
    ¬ together cofinite := by
  obtain ⟨exchange,omits,combine,mono,_,no⟩ := cofiniteTest
  have ex : Exchangeable islands id cofinite := fun _ a _ _ _ =>
    exchange 0 a Witness.sub (Or.inl rfl) (fun _ => involvesSelf _ Witness.sub)
  have dropAid : Omission islands id cofinite := fun _ a _ _ => omits 0 a Witness.sub (Or.inl rfl)
  refine ⟨ex,dropAid,combine _,each cofinite ex dropAid,?_,?_⟩
  · intro xs
    obtain ⟨_,disc,unity,fixed,_⟩ := withoutPairwise
    obtain ⟨u,ok,_⟩ := dropAid 0 0 (sub _ _ _) rfl
    have cover : ∀ b, u b → aid islands (fun x => x ∈ xs ∧ parts x) b → b ∈ xs := by
      rintro b _ ⟨x,⟨mem,_⟩,same⟩
      change x = b at same
      exact same ▸ mem
    obtain ⟨v,yes,none⟩ := jointly islands islands.has Eq cofinite d4 disc unity fixed
      ex dropAid (sub _ _ 0) (a := 0) rfl (fun x => x ∈ xs ∧ parts x)
      (fun x h => retain x h.2) (combine _) ⟨u,ok,xs,cover⟩
    exact ⟨v,yes,fun x mem part => none x ⟨x,⟨mem,part⟩,rfl⟩⟩
  · rintro ⟨u,⟨_,ok⟩,none⟩
    exact no 0 (mono 0 u _ (fun b h => Classical.byContradiction fun ne =>
      none b ((used b).mpr ne) h) ok)

/-- The concept of the attribute itself suffices. The whole can
then be conceived without any part, while it cannot exist at a
state lacking even one of these substances. -/
def alone (a : Nat) (u : Nat → Prop) := u a

theorem conceivedButPresent :
    together alone ∧ Necessary islands 0 ∧ (∀ x, parts x → Necessary islands x) ∧
    ¬ ∃ w, islands.holds w 0 ∧ ∀ x, parts x → ¬ islands.holds w x := by
  obtain ⟨laws,disc,unity,fixed,_⟩ := withoutPairwise
  let r : Reasons islands :=
    ⟨fun _ => True,fun _ _ _ => Or.inl trivial,fun _ ⟨_,no⟩ => (no trivial).elim⟩
  have always (x : Nat) := (p7 islands laws.2.1 r.substances (sub _ _ x) ⟨true,trivial⟩).2
  have ex : Exchangeable islands id alone := by
    intro _ a _ _ _ perm _ key u yes
    change perm a = a at key
    exact show u (perm a) from key.symm ▸ (show u a from yes)
  have dropAid : Omission islands id alone := fun _ a _ _ =>
    ⟨fun b => b = a,rfl,a+1,Nat.succ_ne_self _,fun h => Nat.succ_ne_self _ h⟩
  exact ⟨jointly islands islands.has Eq alone d4 disc unity fixed ex dropAid
    (sub _ _ 0) (a := 0) rfl parts retain (fun _ _ h k => ⟨h,k⟩)
    ⟨fun b => b = 0,rfl,[0],fun _ eq _ => List.mem_singleton.mpr eq⟩,
    always 0,fun x _ => always x,
    noAbsence islands laws.2.1 r 0 parts ⟨1,Nat.one_ne_zero,sub _ _ 1,true,trivial⟩⟩

end Ethica.Proofs.I.ConceivingPartTests
