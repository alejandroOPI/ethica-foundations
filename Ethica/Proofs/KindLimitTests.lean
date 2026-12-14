import Ethica.Proofs.KindLimits
import Ethica.Proofs.LimitTests

namespace Ethica.Proofs.I.KindLimitTests

open KindLimits

/-- Keep the direct mode and the chain of LimitTests. Record only
the divine cause and the successive mediators as requirements.
In particular, the direct mode does not require the second mode. -/
def model (edge : Nat → Nat → Prop) : Frame Nat Nat Bool :=
  { LimitTests.model false with
    cause := fun y x => y = 0 ∨ (2 ≤ x ∧ y = x+1)
    needs := fun x y => y = 0 ∨ (2 ≤ x ∧ y = x+1)
    limitedBy := edge }

private theorem only {edge x} (s : Substance (model edge) x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

private theorem sub {edge} : Substance (model edge) 0 :=
  ⟨Or.inl rfl,fun _ h => h.resolve_right fun bad => (by decide : ¬ 2 ≤ 0) bad.1⟩

theorem foundation (edge : Nat → Nat → Prop) : Ground (model edge) where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ sub)
    · exact Or.inr ⟨0,sub,eq,Or.inr rfl,Or.inl rfl⟩
  cognition _ _ cause := cause
  existing := ⟨true,2,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨(sourceAccount _ 0 (fun w x => x = 1 ∨ w = true)
    (fun _ => Or.inl rfl) (fun w x => by cases w <;> simp [model,LimitTests.model] <;> omega)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint _ _ := ⟨0,sub,Or.inl rfl,Or.inl rfl⟩
  endowed _ s := ⟨0,Or.inl (only s)⟩

def boundary (x y : Nat) := (x = 0 ∨ x = 2) ∧ y = 1

def world := model boundary

def production : Production world where
  express := LimitTests.product.express
  articulate x _ _ _ := ⟨0,by change x = 0 ∨ 0 < x ∧ 0 = 0; omega⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

def scope : Scope world Bool where
  present := (LimitTests.track false).present
  direct := (LimitTests.track false).direct
  via := (LimitTests.track false).via

/-- Even rule-based separation under I.21 allows both boundaries.
The direct mode can be the sole member of an admissible set. -/
theorem separates : SeparatesLimits scope production.express := by
  rintro a x y _ _ _ ⟨either,rfl⟩
  refine ⟨(· = 1),⟨fun _ raw => raw.2,?_⟩,rfl,?_⟩
  · intro u v link eq
    have next : u = v+1 := link.2.2.1.2
    have big : 2 ≤ v := link.2.2.1.1
    omega
  · omega

/-- I.8 holds. Even insisting on the limiter's necessary existence
does not suffice. The limiter is itself a direct consequence in I.21. -/
theorem counterexample :
    Ground world ∧ Substance world 0 ∧ Necessary world 0 ∧ InfiniteInKind world 0 ∧
    (∀ a, ¬ Limited world (substantial world) a 0) ∧
    Limited world production.express 0 0 ∧
    ModeOf world 1 0 ∧ Necessary world 1 ∧ world.limitedBy 0 1 ∧
    production.express 0 0 ∧ production.express 1 0 ∧
    DatedLaws scope ∧ Consequence scope 0 1 ∧ SeparatesLimits scope production.express ∧
    ¬ FromAttribute scope 0 0 := by
  have h : Ground world := foundation _
  obtain ⟨r⟩ := h.reasons
  obtain ⟨always,inf,_⟩ := p8 world h.cognition r h.distinction h.unity h.fixed sub (h.realized sub)
  have mode : ModeOf world 1 0 := ⟨sub,by decide,Or.inr rfl,Or.inl rfl⟩
  have edge : world.limitedBy 0 1 := ⟨Or.inl rfl,rfl⟩
  have expr : production.express 1 0 := Or.inr ⟨by decide,rfl⟩
  have limited : Limited world production.express 0 0 :=
    (expressionIff h production sub).mpr ⟨Or.inl rfl,1,mode,expr,edge⟩
  have laws : DatedLaws scope := by
    constructor
    · exact fun _ _ _ _ raw _ _ _ _ => Or.inl (Nat.le_of_eq raw.2)
    · exact (LimitTests.date false).transmits
  exact ⟨h,sub,always,inf,(substantialIff sub).mp inf,limited,mode,
    fun _ => Or.inl (Nat.le_refl _),edge,Or.inl rfl,expr,laws,p21 h scope ⟨rfl,rfl⟩,
    separates,fun alone => excludesLimit alone _ separates limited⟩

/-- Closing under conceptual requirements removes only the first
of the two boundaries. The same mode 1 still limits mode 2. -/
theorem repair :
    Ground (restricted world) ∧ InfiniteInKind (restricted world) 0 ∧
    ¬ Limited (restricted world) production.express 0 0 ∧
    Limited (restricted world) production.express 0 2 ∧
    ModeOf world 2 0 ∧ ModeOf world 1 0 ∧ (restricted world).limitedBy 2 1 := by
  obtain ⟨h,sub,_,inf,_,_,one,_⟩ := counterexample
  have apart : separable world 1 2 := by
    refine ⟨(· ≤ 1),?_,by decide,by decide⟩
    rintro u v (rfl | ⟨big,_⟩) small <;> omega
  have edge : (restricted world).limitedBy 2 1 := ⟨⟨Or.inr rfl,rfl⟩,apart⟩
  exact ⟨foundation (restricted world).limitedBy,preserves.mpr inf,
    excludes h.cognition production sub (Or.inl rfl),
    ⟨1,by decide,Or.inr ⟨by decide,rfl⟩,Or.inr ⟨by decide,rfl⟩,edge⟩,
    ⟨sub,by decide,Or.inr rfl,Or.inl rfl⟩,one,edge⟩

end Ethica.Proofs.I.KindLimitTests
