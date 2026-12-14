import Ethica.Proofs.Coverage

namespace Ethica.Proofs.I

variable {X A W : Type} (f : Frame X A W)

def Determined := ∀ w x, f.holds w x ↔ ∃ y, f.holds w y ∧ f.cause y x

def SelfExplanation := ∀ x, f.cause x x → Necessary f x

theorem explainFromCauses (given : Determined f) (self : SelfExplanation f) :
    Explanation f := by
  intro x w v here absent
  obtain ⟨y, _, cause⟩ := (given w x).mp here
  refine ⟨y, cause, ?_⟩
  rintro rfl
  exact absent (self y cause v)

theorem essentialViaD1 (given : Determined f) (a4 : A4 f)
    (self : SelfExplanation f) {s : X} (sub : Substance f s)
    (possible : ∃ w, f.holds w s) :
    f.cause s s ∧ Necessary f s := by
  obtain ⟨w, here⟩ := possible
  obtain ⟨y, _, caused⟩ := (given w s).mp here
  have equal : y = s := Classical.byContradiction fun ne => p6 f a4 sub ne caused
  subst y
  exact ⟨caused, self s caused⟩

def NoSharing := ∀ x y, Substance f x → Substance f y → PartI.Shares f.has x y → x = y

def Embeds (U V : Type) := ∃ fn : U → V, Function.Injective fn

def Fewer (small large : A → Prop) :=
  Embeds (Subtype small) (Subtype large) ∧ ¬ Embeds (Subtype large) (Subtype small)

def DedekindFinite (U : Type) := ∀ fn : U → U, Function.Injective fn → Function.Surjective fn

theorem strictCount {small large : A → Prop} (gain : PartI.Reality.Enriches small large)
    (finite : DedekindFinite (Subtype small)) : Fewer small large := by
  obtain ⟨all, extra, here, absent⟩ := gain
  let inc : Subtype small → Subtype large := fun a => ⟨a.val, all _ a.property⟩
  have one : Function.Injective inc := by
    intro a b same
    have values := congrArg Subtype.val same
    exact Subtype.ext values
  refine ⟨⟨inc, one⟩, ?_⟩
  rintro ⟨back, reverse⟩
  have onto := finite (fun a => back (inc a)) (fun _ _ eq => one (reverse eq))
  obtain ⟨a, eq⟩ := onto (back ⟨extra, here⟩)
  have same : a.val = extra := congrArg Subtype.val (reverse eq)
  exact absent (same ▸ a.property)

theorem cardinalIncrease (content : X → A → Prop) (d4 : Expresses f content)
    {x y : X} (richer : PartI.Reality.Enriches (content x) (content y))
    (finite : DedekindFinite (Subtype (f.has x))) : Fewer (f.has x) (f.has y) :=
  strictCount (directComparison f content d4 richer) finite

/-- With endowment, I.5 itself supplies a distinguishing attribute
for each pair of distinct substances. No separation of modes follows. -/
theorem substanceSharingCost (endowed : Endowed f) :
    NoSharing f ↔ DiscernibleOn f (Substance f) ∧ AttributeUnity f ∧ FixedModes f := by
  constructor
  · intro identity
    refine ⟨?_,?_,?_⟩
    · intro x y sx sy ne
      obtain ⟨a,has⟩ := endowed x sx
      exact ⟨.feature a,has,fun also => ne (identity x y sx sy ⟨a,has,also⟩)⟩
    · intro x y sx sy share
      rw [identity _ _ sx sy share]
      exact fun _ => Iff.rfl
    · intro x y sx sy same
      obtain ⟨a, has⟩ := endowed x sx
      rw [identity _ _ sx sy ⟨a, has, (same a).mp has⟩]
      exact fun _ => Iff.rfl
  · exact fun ⟨disc,unity,fixed⟩ _ _ sx sy => p5 f disc unity fixed sx sy

theorem sharingEquivalence (endowed : Endowed f) (separate : Discernible f) :
    NoSharing f ↔ AttributeUnity f ∧ FixedModes f :=
  (substanceSharingCost f endowed).trans (and_iff_right separate.substances)

theorem singleSubstance (endowed : Endowed f) (anchor : A)
    (joint : Hub f anchor) (identity : NoSharing f) :
    ∃ g, Substance f g ∧ (∀ a, f.has g a) ∧ ∀ s, Substance f s → s = g := by
  obtain ⟨g, sub, has, _⟩ := joint anchor
  have all (a) : f.has g a := by
    obtain ⟨s, ss, link, attr⟩ := joint a
    exact identity _ _ ss sub ⟨anchor, link, has⟩ ▸ attr
  refine ⟨g, sub, all, fun s ss => ?_⟩
  obtain ⟨a, attr⟩ := endowed _ ss
  exact identity _ _ ss sub ⟨a, attr, all a⟩

theorem uniqueIff (endowed : Endowed f) (realizable : ∀ a, ∃ s, Substance f s ∧ f.has s a)
    (anchor : A) :
    (∃ g, Substance f g ∧ ∀ s, Substance f s → s = g) ↔
      NoSharing f ∧ Hub f anchor := by
  constructor
  · rintro ⟨g, sg, only⟩
    have all (a) : f.has g a := by
      obtain ⟨s, ss, has⟩ := realizable a
      exact only s ss ▸ has
    exact ⟨fun x y sx sy _ => (only x sx).trans (only y sy).symm,
      fun b => ⟨g, sg, all anchor, all b⟩⟩
  · rintro ⟨identity, hub⟩
    obtain ⟨g, sg, _, only⟩ := singleSubstance f endowed anchor hub identity
    exact ⟨g, sg, only⟩

namespace Models

def richer := bare (fun (x : Bool) (a : Nat) => x = true ∨ 0 < a) (fun _ _ => True)

theorem noCardinalIncrease :
    Expresses richer richer.has ∧
    PartI.Reality.Enriches (richer.has false) (richer.has true) ∧
    ¬ Fewer (richer.has false) (richer.has true) := by
  refine ⟨fun _ _ => Iff.rfl, ⟨fun _ _ => Or.inl rfl, 0, Or.inl rfl,
    fun h => h.elim Bool.false_ne_true (Nat.lt_irrefl _)⟩, ?_⟩
  intro fewer
  apply fewer.2
  refine ⟨fun a => ⟨a.val+1, Or.inr (Nat.succ_pos _)⟩, ?_⟩
  intro a b same
  exact Subtype.ext (Nat.succ.inj (congrArg Subtype.val same))

theorem withoutSelf :
    Determined changing ∧ A4 changing ∧ Possible changing ∧
    (∃ s, Substance changing s ∧ changing.cause s s ∧ ¬ Necessary changing s) := by
  refine ⟨fun _ x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩,
    fun _ _ same => Eq.symm same, fun _ => ⟨true, rfl⟩, () , sub _ _ _, rfl, ?_⟩
  exact fun all => Bool.noConfusion (all false)

def noGround : Frame Nat Nat Bool := { islands with common := fun _ _ => True }

theorem unrelatedProfiles :
    A1 noGround ∧ A4 noGround ∧ A5 noGround ∧ Determined noGround ∧
    SelfExplanation noGround ∧ Endowed noGround ∧
    ∃ x y, Substance noGround x ∧ Substance noGround y ∧
      ¬ PartI.Shares noGround.has x y ∧ noGround.common x y := by
  have each (x : Nat) : Substance noGround x := ⟨rfl, fun _ eq => Eq.symm eq⟩
  refine ⟨fun x => Or.inl (each x), fun _ _ same => Eq.symm same,
    fun _ _ ne => (ne trivial).elim, fun _ x => ⟨fun h => ⟨x, h, rfl⟩, fun _ => trivial⟩,
    fun _ _ _ => trivial, fun x _ => ⟨x, rfl⟩, 0, 1, each _, each _, ?_, trivial⟩
  rintro ⟨a, x, y⟩
  exact Nat.zero_ne_one (Eq.trans x (Eq.symm y))

def indiscernibles := bare (fun (_ : Bool) _ => True) (fun _ _ => True)

theorem withoutDiscernibility :
    Laws indiscernibles ∧ FixedModes indiscernibles ∧ AttributeUnity indiscernibles ∧
    Pairwise indiscernibles ∧ Explanation indiscernibles ∧
    ¬ PartI.Distinguishable indiscernibles.has (Modifications indiscernibles) ∧
    ¬ Discernible indiscernibles := by
  have failure : ¬ PartI.Distinguishable indiscernibles.has (Modifications indiscernibles) :=
    fun disc => disc false true Bool.false_ne_true ⟨fun _ => Iff.rfl,
      fixed _ _ _ _ (sub _ _ _) (sub _ _ _) (fun _ => Iff.rfl)⟩
  exact ⟨laws _ _ (fun _ => ⟨true, trivial⟩) (fun _ => ⟨0, trivial⟩),
    fixed _ _, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨false, sub _ _ _, trivial, trivial⟩,
    fun _ _ _ _ no => (no trivial).elim, failure, fun language => failure (allThings _ language)⟩

def coCause : Frame Bool Nat Bool := { inhabited with
  cause := fun x y => x = true ∨ x = y }

theorem withoutExclusivity :
    A1 coCause ∧ A4 coCause ∧ A5 coCause ∧ Determined coCause ∧
    (∀ x, coCause.cause x x ↔ Necessary coCause x) ∧
    ModeOf coCause false true ∧ coCause.cause true false ∧ Necessary coCause false := by
  have sg : Substance coCause true := ⟨Or.inl rfl, fun _ h => h.elim Eq.symm id⟩
  have mode : ModeOf coCause false true := ⟨sg, by decide, Or.inr rfl, Or.inr rfl⟩
  refine ⟨?_, ?_, fun _ _ h => (h trivial).elim, ?_,
    fun _ => ⟨fun _ _ => trivial, fun _ => Or.inr rfl⟩, mode, Or.inl rfl, fun _ => trivial⟩
  · intro x
    cases x
    · exact Or.inr ⟨true, mode⟩
    · exact Or.inl sg
  · exact fun _ _ h => h.elim Or.inr (fun eq => Or.inl eq.symm)
  · exact fun _ _ => ⟨fun _ => ⟨true, trivial, Or.inl rfl⟩, fun _ => trivial⟩

end Models
end Ethica.Proofs.I
