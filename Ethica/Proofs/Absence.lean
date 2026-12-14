import Ethica.Proofs.Reasons

namespace Ethica.Proofs.I

section
variable {X A W : Type} {f : Frame X A W}

/-- A3 plus the D1 reading of every reflexive edge makes present
contributors available wherever an occurrence varies. -/
theorem scheduleOfSelf (given : Determined f) (self : SelfExplanation f) :
    Nonempty (CausalAccount f) := by
  apply (accountIff f).mpr
  intro x w v here absent
  obtain ⟨y,live,cause⟩ := (given w x).mp here
  refine ⟨y,cause,?_,live⟩
  rintro rfl
  exact absent (self y cause v)

/-- Excluding mixed self and external causation makes the two
existence tests coincide. No causal schedule is assumed here. -/
theorem exclusiveCost (given : Determined f)
    (exclusive : ∀ x, f.cause x x → ∀ y, f.cause y x → y = x) :
    Nonempty (Reasons f) ↔ Nonempty (CausalAccount f) := by
  constructor
  · rintro ⟨r⟩
    apply (accountIff f).mpr
    intro x w v here absent
    obtain ⟨y,live,cause⟩ := (given w x).mp here
    refine ⟨y,cause,?_,live⟩
    rintro rfl
    obtain ⟨z,h,ne⟩ := (r.explain w y here).resolve_left (r.absence y ⟨v,absent⟩)
    exact ne (exclusive y cause z h)
  · exact fun ⟨r⟩ => ⟨r.reasons⟩

end

namespace ReasonTests
open Models

/-- In one and the same A3 model, neither the dilemma nor the modal
clause follows from the other. With both there would be no variation. -/
theorem separateClauses :
    Determined changing ∧ A4 changing ∧ Substance changing () ∧
    (A7 changing (fun _ => False) ∧ ¬ PositiveReason changing (fun _ => False)) ∧
    (PositiveReason changing (fun _ => True) ∧ ¬ A7 changing (fun _ => True)) ∧
    ¬ Nonempty (Reasons changing) := by
  have absent : ¬ changing.holds false () := Bool.false_ne_true
  have s : Substance changing () := sub _ _ _
  exact ⟨withoutSelf.1,withoutSelf.2.1,s,
    ⟨fun _ _ => id,fun h => intrinsicCause changing withoutSelf.2.1 h s ⟨true,rfl⟩⟩,
    ⟨fun _ _ _ => Or.inl trivial,fun h => h () ⟨false,absent⟩ trivial⟩,
    fun ⟨r⟩ => absent ((p7 changing withoutSelf.2.1 r.substances s ⟨true,rfl⟩).2 false)⟩

/-- Necessity alone leaves the interpretation of the mode open. -/
theorem twoReadings :
    Ground Witness.constantFrame ∧ Determined Witness.constantFrame ∧
    ∃ r q : Reasons Witness.constantFrame, r.inner 0 ∧ q.inner 0 ∧ r.inner 1 ∧ ¬ q.inner 1 := by
  have stable (p : Nat → Prop) : A7 Witness.constantFrame p :=
    fun _ ⟨_,no⟩ => (no trivial).elim
  refine ⟨Witness.constantGround,Witness.necessaryMode.2.1,
    ⟨fun _ => True,fun _ _ _ => Or.inl trivial,stable _⟩,
    ⟨fun x => x = 0,?_,stable _⟩,trivial,rfl,trivial,Nat.one_ne_zero⟩
  intro _ x _
  by_cases zero : x = 0
  · exact Or.inl zero
  · exact Or.inr ⟨0,Or.inl rfl,Ne.symm zero⟩

/-- At state w, precisely 0 through w occur. Each positive index
can be caused by itself or by the next index. That next index
exists in some state, but is absent at the boundary. -/
def initialSegments : Frame Nat Nat Nat where
  inside := Witness.frame.inside
  needs := Witness.frame.needs
  cause y x := y = x ∨ (x ≠ 0 ∧ y = x+1)
  common _ _ := True
  holds w x := x ≤ w
  has := Witness.frame.has
  limitedBy _ _ := False

theorem boundary :
    Ground initialSegments ∧ Possible initialSegments ∧ Determined initialSegments ∧
    PositiveReason initialSegments (FromItself initialSegments) ∧
    A7 initialSegments (FromItself initialSegments) ∧
    ¬ Nonempty (CausalAccount initialSegments) ∧ ¬ Nonempty (Production initialSegments) := by
  have given : Determined initialSegments := by
    intro w x
    refine ⟨fun h => ⟨x,h,Or.inl rfl⟩,?_⟩
    rintro ⟨y,live,rfl | ⟨_,rfl⟩⟩
    · exact live
    · exact Nat.le_trans (Nat.le_succ x) live
  have proper : PositiveReason initialSegments (FromItself initialSegments) := by
    intro _ x _
    by_cases zero : x = 0
    · subst x
      exact Or.inl ((intrinsicIff 0).mpr ⟨fun _ => Nat.zero_le _,Witness.sub.2⟩)
    · exact Or.inr ⟨x+1,Or.inr ⟨zero,rfl⟩,Nat.succ_ne_self _⟩
  have absence : A7 initialSegments (FromItself initialSegments) :=
    fun _ ⟨w,no⟩ own => no (((intrinsicIff w).mp own).1 w)
  have h : Ground initialSegments := by
    have old := Witness.ground
    refine ⟨old.classification,?_,⟨0,0,Nat.le_refl _,fun _ m =>
      (m.2.1 (Witness.only m.1).symm).elim⟩,⟨(Reasons.mk (f := initialSegments) (FromItself _) proper absence).substances⟩,
      ?_,old.unity,old.fixed,old.abundant,old.joint,old.endowed⟩
    · rintro y x (rfl | ⟨ne,_⟩)
      · exact Classical.or_iff_not_imp_left.mpr id
      · exact Or.inr ne
    · exact Discernible.substances (Witness.labelTests rfl)
  have gap : ¬ Nonempty (CausalAccount initialSegments) := by
    intro account
    obtain ⟨y,cause,diff,live⟩ := (accountIff _).mp account 1 1 0
      (Nat.le_refl _) (Nat.not_succ_le_self 0)
    obtain ⟨_,rfl⟩ := cause.resolve_left diff
    exact Nat.not_succ_le_self 1 live
  exact ⟨h,fun x => ⟨x,Nat.le_refl _⟩,given,proper,absence,gap,
    fun ⟨prod⟩ => gap (withProduction _ prod h)⟩

end ReasonTests

namespace Absence
variable {X A W : Type} (f : Frame X A W)

/-- In I.11's second proof the description may have no bearer, even
among the candidates. Do not assume one by quantifying over it in X. -/
def Matches (p : A → Prop) (s : X) := ∀ a, f.has s a ↔ p a

def InstanceAt (p : A → Prop) (w : W) :=
  ∃ s, Substance f s ∧ f.holds w s ∧ Matches f p s

/-- One test for internal contradiction. The prohibited combinations
are given independently of the extension of the description. -/
def Conflict (ban : A → A → Prop) (p : A → Prop) := ∃ a b, p a ∧ p b ∧ ban a b

def Sound (ban : A → A → Prop) :=
  ∀ s, Substance f s → ¬ Conflict ban (f.has s)

def Explained (ban : A → A → Prop) (blocks : X → (A → Prop) → Prop) (p : A → Prop) :=
  ∀ w, ¬ InstanceAt f p w → Conflict ban p ∨
    ∃ s, Substance f s ∧ f.holds w s ∧ blocks s p

/-- Adjoin the description as a formal subject for comparing concepts.
It is absent by construction. No existence law is lifted to this frame. -/
def lift (r : X → X → Prop) : Option X → Option X → Prop
  | some x, some y => r x y
  | none, none => True
  | _, _ => False

def compareWith (p : A → Prop) : Frame (Option X) A W where
  inside := lift f.inside
  needs := lift f.needs
  cause := lift f.cause
  common := lift f.common
  holds w x := x.elim False (f.holds w)
  has x := x.elim p f.has
  limitedBy := lift f.limitedBy

def Contact (blocks : X → (A → Prop) → Prop) (p : A → Prop) :=
  ∀ s, Substance f s → blocks s p → Overlap (compareWith f p) (some s) none

/-- This compares a bearer to an uninstantiated description. AttributeUnity
alone only compares two bearers in the original domain. -/
def ExtendsUnity (p : A → Prop) :=
  ∀ s, Substance f s → (∃ a, f.has s a ∧ p a) → Matches f p s

theorem apart (p : A → Prop) {s : X} (sub : Substance f s)
    (disjoint : ¬ ∃ a, f.has s a ∧ p a) :
    ¬ Overlap (compareWith f p) (some s) none := by
  refine p2 (compareWith f p) (x := some s) (y := none) ?_ ?_ (by simp) disjoint
  · refine ⟨sub.1,?_⟩
    rintro (_ | y) h
    · exact h.elim
    · exact congrArg some (sub.2 y h)
  · refine ⟨trivial,?_⟩
    rintro (_ | _) h
    · rfl
    · exact h.elim

theorem atEveryState {ban : A → A → Prop} {blocks : X → (A → Prop) → Prop}
    {p : A → Prop} (reason : Explained f ban blocks p) (consistent : ¬ Conflict ban p)
    (touch : Contact f blocks p) (unity : ExtendsUnity f p) :
    ∀ w, InstanceAt f p w := by
  intro w
  apply Classical.byContradiction
  intro absent
  obtain ⟨s,sub,here,prevents⟩ := (reason w absent).resolve_left consistent
  have apartProfiles : ¬ ∃ a, f.has s a ∧ p a :=
    fun h => absent ⟨s,sub,here,unity s sub h⟩
  exact apart f p sub apartProfiles (touch s sub prevents)

theorem realizedUnity (unity : AttributeUnity f) {p : A → Prop} {w : W}
    (actual : InstanceAt f p w) : ExtendsUnity f p := by
  obtain ⟨x,sx,_,matchX⟩ := actual
  rintro s sub ⟨a,has,member⟩ b
  exact (unity _ _ sub sx ⟨a,has,(matchX a).mpr member⟩ b).trans (matchX b)

theorem universalCost (endowed : Endowed f) :
    ExtendsUnity f (fun _ => True) ↔ ∀ s, Substance f s → ∀ a, f.has s a := by
  constructor
  · intro h s sub a
    obtain ⟨b,has⟩ := endowed s sub
    exact (h s sub ⟨b,has,trivial⟩ a).mpr trivial
  · exact fun h s sub _ a => ⟨fun _ => trivial,fun _ => h s sub a⟩

/-- For a universal description even the requirement of contact is free
under endowment. The step about agreement does the work. -/
theorem contactAll (endowed : Endowed f) (blocks : X → (A → Prop) → Prop) :
    Contact f blocks (fun _ => True) := by
  intro s sub _
  obtain ⟨a,has⟩ := endowed s sub
  exact ⟨.inr a,⟨some s,.self _,has⟩,⟨none,.self _,trivial⟩⟩

theorem coherent (ban : A → A → Prop) (sound : Sound f ban) (joint : Pairwise f) :
    ¬ Conflict ban (fun _ => True) := by
  rintro ⟨a,b,_,_,bad⟩
  obtain ⟨s,sub,ha,hb⟩ := joint a b
  exact sound s sub ⟨a,b,ha,hb,bad⟩

/-- If every existing substance would already match, the remaining
negative principle says exactly that no state is empty of substances. -/
theorem negativeCost {ban : A → A → Prop} {blocks : X → (A → Prop) → Prop}
    (endowed : Endowed f) (unity : ExtendsUnity f (fun _ => True))
    (consistent : ¬ Conflict ban (fun _ => True)) :
    Explained f ban blocks (fun _ => True) ↔ ∀ w, ∃ s, Substance f s ∧ f.holds w s := by
  constructor
  · intro reason w
    obtain ⟨s,sub,here,_⟩ := atEveryState f reason consistent (contactAll f endowed _) unity w
    exact ⟨s,sub,here⟩
  · intro inhabited w absent
    obtain ⟨s,sub,here⟩ := inhabited w
    obtain ⟨a,has⟩ := endowed s sub
    exact (absent ⟨s,sub,here,unity _ sub ⟨a,has,trivial⟩⟩).elim

/-- The second proof gives a witness in each state. I.5 identifies the
witnesses across states. Choose a state, without assuming a thing in it. -/
theorem oneBearer (w₀ : W) (many : Abundant A) (identity : NoSharing f)
    (each : ∀ w, InstanceAt f (fun _ => True) w) : ∃ g, Divine f g ∧ Necessary f g := by
  obtain ⟨g,sub,_,profile⟩ := each w₀
  have all (a) := (profile a).mpr trivial
  obtain ⟨series,inj⟩ := many
  refine ⟨g,⟨sub,all,⟨series,inj,fun _ => all _⟩,?_⟩,?_⟩
  · rintro ⟨s,ss,ne,share,_⟩
    exact ne (identity s g ss sub share)
  · intro w
    obtain ⟨s,ss,here,every⟩ := each w
    exact identity _ _ ss sub ⟨series 0,(every _).mpr trivial,all _⟩ ▸ here

/-- Any shared attribute puts both substances in contact with the complete
description. Agreement with that description gives agreement with each other. -/
theorem unityOfExtended (extended : ExtendsUnity f (fun _ => True)) : AttributeUnity f := by
  rintro x y sx sy ⟨a,hx,hy⟩ b
  exact (extended x sx ⟨a,hx,trivial⟩ b).trans (extended y sy ⟨a,hy,trivial⟩ b).symm

theorem secondProof (w₀ : W) (many : Abundant A) (endowed : Endowed f)
    (separate : DiscernibleOn f (Substance f)) (fix : FixedModes f)
    {ban : A → A → Prop} {blocks : X → (A → Prop) → Prop}
    (reason : Explained f ban blocks (fun _ => True))
    (consistent : ¬ Conflict ban (fun _ => True))
    (extended : ExtendsUnity f (fun _ => True)) :
    ∃ g, Divine f g ∧ Necessary f g :=
  oneBearer f w₀ many (fun _ _ => p5 f separate (unityOfExtended f extended) fix)
    (atEveryState f reason consistent (contactAll f endowed _) extended)

/-- Carry the second proof directly through I.14 and I.15. Neither A4 nor
any positive explanation of existence is needed for this direction. -/
theorem viaAbsence (w₀ : W) (a1 : A1 f) (many : Abundant A) (endowed : Endowed f)
    (separate : DiscernibleOn f (Substance f)) (fix : FixedModes f)
    {ban : A → A → Prop} {blocks : X → (A → Prop) → Prop}
    (reason : Explained f ban blocks (fun _ => True))
    (consistent : ¬ Conflict ban (fun _ => True))
    (extended : ExtendsUnity f (fun _ => True)) :
    ∃ g, Root f g ∧ Necessary f g := by
  obtain ⟨g,god,always⟩ := secondProof f w₀ many endowed separate fix reason consistent extended
  have only (s) (ss : Substance f s) : s = g := by
    obtain ⟨a,has⟩ := endowed s ss
    exact p5 f separate (unityOfExtended f extended) fix ss god.1 ⟨a,has,god.2.1 a⟩
  obtain ⟨s,rooted⟩ := (inherenceCost f a1).mpr
    ⟨⟨g,god,only⟩,fun w _ => ⟨g,god.1,always w⟩⟩
  exact ⟨s,rooted,(only s rooted.1.1.1).symm ▸ always⟩

/-- Reconstruct the four missing fields directly. A4 enters here as a field
of Ground. Discernibility is still restricted to substances. -/
theorem fromAbsence (w₀ : W) (a1 : A1 f) (a4 : A4 f)
    (many : Abundant A) (endowed : Endowed f) (separate : DiscernibleOn f (Substance f))
    (fix : FixedModes f) {ban : A → A → Prop} {blocks : X → (A → Prop) → Prop}
    (reason : Explained f ban blocks (fun _ => True))
    (consistent : ¬ Conflict ban (fun _ => True))
    (extended : ExtendsUnity f (fun _ => True)) : Ground f := by
  obtain ⟨g,⟨⟨god,only⟩,_⟩,always⟩ :=
    viaAbsence f w₀ a1 many endowed separate fix reason consistent extended
  have stable (s) (sub : Substance f s) : Necessary f s := (only s sub).symm ▸ always
  exact ⟨a1,a4,⟨w₀,g,always w₀,fun s mode => stable s mode.1 w₀⟩,
    ⟨Necessary f,fun s sub _ _ => .inl (stable s sub),fun _ _ ⟨w,no⟩ live => no (live w)⟩,
    separate,unityOfExtended f extended,fix,many,
    fun a b => ⟨g,god.1,god.2.1 a,god.2.1 b⟩,endowed⟩

/-- The negative route replaces four fields of Ground together. In particular,
the return to the shared foundation does not use the later production law. -/
theorem replaceFields (w₀ : W) (a1 : A1 f) (a4 : A4 f)
    (many : Abundant A) (endowed : Endowed f) (separate : DiscernibleOn f (Substance f))
    (fix : FixedModes f) {ban : A → A → Prop} (blocks : X → (A → Prop) → Prop)
    (consistent : ¬ Conflict ban (fun _ => True)) :
    Ground f ↔ Explained f ban blocks (fun _ => True) ∧ ExtendsUnity f (fun _ => True) := by
  constructor
  · intro h
    obtain ⟨_,_,_,g,one,always⟩ := (groundCost f).mp h
    have witness (w) : InstanceAt f (fun _ => True) w :=
      ⟨g,one.1.1,always w,fun a => ⟨fun _ => trivial,fun _ => one.1.2.1 a⟩⟩
    exact ⟨fun w absent => (absent (witness w)).elim,realizedUnity f h.unity (witness w₀)⟩
  · exact fun ⟨reason,extended⟩ =>
      fromAbsence f w₀ a1 a4 many endowed separate fix reason consistent extended

end Absence

variable {X A W : Type} {f : Frame X A W}

/-- I.24 supplies an interpretation of the positive alternative in
I.7. A7 alone does not settle whether a necessary mode counts. -/
theorem intrinsicReasons (h : Ground f) (p : Production f) :
    PositiveReason f (FromItself f) ∧ A7 f (FromItself f) := by
  obtain ⟨g,_,_,law⟩ := productsIff h p
  constructor
  · intro _ x _
    by_cases own : FromItself f x
    · exact Or.inl own
    · exact Or.inr ⟨g,(law x).mpr own⟩
  · rintro x ⟨w,no⟩ own
    exact no (((intrinsicIff w).mp own).1 w)

/-- Once external conceptual requirements are excluded, every
admissible interpretation agrees with I.24, including on absent modes. -/
theorem intrinsicChoice (w : W) (a4 : A4 f) (r : Reasons f) :
    (∀ x, r.inner x → ∀ y, f.needs x y → y = x) ↔ r.inner = FromItself f := by
  constructor
  · intro independent
    funext x
    apply propext
    constructor
    · intro own
      exact (intrinsicIff w).mpr ⟨fun v => Classical.byContradiction fun no =>
        r.absence x ⟨v,no⟩ own,independent x own⟩
    · intro own
      have intrinsic := (intrinsicIff w).mp own
      rcases r.explain w x (intrinsic.1 w) with yes | ⟨y,cause,ne⟩
      · exact yes
      · exact (ne (intrinsic.2 _ (a4 y x cause))).elim
  · intro eq x own
    rw [eq] at own
    exact ((intrinsicIff w).mp own).2

end Ethica.Proofs.I
