import Ethica.Proofs.Witness
import Ethica.Proofs.Principles

namespace Ethica.Proofs.I

variable {X A W : Type} {f : Frame X A W}

theorem recoveryLaw (p : Production f) (source : A → Prop) (x : X)
    (closed : ∀ a, source a → ∀ y, p.express y a → f.cause x y) :
    Effects p.express source = Power f x ↔
    (∀ y, f.cause x y → ∃ a, source a ∧ p.express y a) := by
  constructor
  · intro same y cause
    exact Eq.mpr (congrFun same y) cause
  · intro all
    funext y
    apply propext
    exact ⟨fun ⟨a, has, expression⟩ => closed a has y expression, all y⟩

theorem effectAdequacy (h : Ground f) (p : Production f) (g : X) (god : Divine f g) :
    Effects p.express (PowersOf p g) = Power f g := by
  apply (recoveryLaw p _ g (fun _ has => has)).mpr
  obtain ⟨s, r, law, _⟩ := p17 h p.express p.articulate
  rw [r.1.2 g god.1 |>.symm] at law
  intro y cause
  obtain ⟨a, has, expressed⟩ := law y cause
  exact ⟨a, fun z => p.efficacy g z a god.1 has, expressed⟩

def profiles (f : Frame X A W) : Constitution f (A → Prop) where
  components := id
  essence := f.has
  existence := EternalAspect f
  d4 _ _ := rfl
  d8 _ _ := rfl

theorem identityInProfiles (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ PowersOf p g = f.has g ∧ f.has g = EternalAspect f g := by
  obtain ⟨g,r,same⟩ := p20 h (profiles f) (fun _ _ eq => eq)
  obtain ⟨s,rs,all⟩ := p18 h p
  rw [r.1.2 s rs.1.1.1] at all
  exact ⟨g,r,funext fun a => propext ⟨fun _ => r.1.1.2.1 a,
    fun _ x _ => (all x).1⟩,same⟩

inductive AspectRole where
  | essence
  | existence
  | power

def tagged (f : Frame X A W) : Constitution f (AspectRole × (A → Prop)) where
  components := Prod.snd
  essence x := (.essence, f.has x)
  existence x := (.existence, EternalAspect f x)
  d4 _ _ := rfl
  d8 _ _ := rfl

def taggedPower (p : Production f) (g : X) := (AspectRole.power, PowersOf p g)

theorem roleSeparation (h : Ground f) (p : Production f) :
    let c := tagged f
    (∀ g, Divine f g → Effects p.express (c.components (taggedPower p g)) = Power f g) ∧
    ∃ g, Root f g ∧
      c.components (taggedPower p g) = c.components (c.essence g) ∧
      c.components (c.essence g) = c.components (c.existence g) ∧
      taggedPower p g ≠ c.essence g ∧ c.essence g ≠ c.existence g ∧
      taggedPower p g ≠ c.existence g := by
  obtain ⟨g, r, same, eternal⟩ := identityInProfiles h p
  refine ⟨effectAdequacy h p, g, r, same, eternal, ?_, ?_, ?_⟩ <;>
    intro eq <;> cases congrArg Prod.fst eq

theorem redundantAttributes :
    ∃ express : Nat → Bool → Prop, (∀ a, ∃ x, express x a) ∧
      (∀ x, ∃ a, express x a) ∧ ¬ Function.Injective (Effects express) := by
  let expr := fun (x : Nat) (a : Bool) => x = 0 ∨ a = true
  refine ⟨expr, fun _ => ⟨0, Or.inl rfl⟩, fun _ => ⟨true, Or.inr rfl⟩, ?_⟩
  intro recovers
  obtain ⟨x, _, privateTo⟩ := (recoverProfile expr).mp recovers false
  exact Bool.false_ne_true (privateTo true (Or.inr rfl))

theorem directObjects {Content : Type} (h : Ground f) (d : Presentation X A Content)
    (distinct : Function.Injective d.thing) :
    ThroughAttribute f d ↔ ∃ g, Root f g ∧ ∀ y, InNature f d y → About f d g y := by
  constructor
  · intro via
    obtain ⟨g, r, exactRange⟩ := literalRange h d via
    exact ⟨g, r, fun y h => realAbout d ((exactRange (InNature f d)).mp (fun _ known => known) y h)⟩
  · rintro ⟨g, r, all⟩ s sub
    have eq := r.1.2 _ sub
    subst s
    obtain ⟨w, real⟩ := h.realized sub
    rcases all (d.thing g) ⟨g, w, real, Or.inl rfl⟩ with attr | ⟨x, mode, same⟩
    · exact attr
    · exact (mode.2.1 (distinct same).symm).elim

namespace Witness

def literal : Presentation Nat Nat (Nat ⊕ Nat) where
  thing := Sum.inl
  aspect _ := Sum.inr

theorem bareReference :
    Ground frame ∧ InNature frame literal (.inl 0) ∧ ¬ About frame literal 0 (.inl 0) := by
  refine ⟨ground, ⟨0, true, Or.inl rfl, Or.inl rfl⟩, ?_⟩
  rintro (⟨a, _, eq⟩ | ⟨x, mode, eq⟩)
  · cases eq
  · exact mode.2.1 (Sum.inl.inj eq).symm

def restricted : Presentation Nat Nat (Nat ⊕ Nat) where
  thing x := if x = 0 then .inr 0 else .inl x
  aspect _ := Sum.inr

theorem limitedIntellect :
    Ground frame ∧ ThroughAttribute frame restricted ∧
    (∀ y, y = restricted.thing 1 → InNature frame restricted y) ∧
    ¬ (∃ a, frame.has 0 a ∧ restricted.aspect 0 a = restricted.thing 1) := by
  refine ⟨ground, ?_, ?_, ?_⟩
  · intro s sg
    rw [only sg]
    exact ⟨0, Or.inl rfl, rfl⟩
  · rintro _ rfl
    exact ⟨1, true, Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨_, _, eq⟩
    cases eq

def constantFrame : Frame Nat Nat Bool := { frame with holds := fun _ _ => True }

theorem constantGround : Ground constantFrame where
  classification := ground.classification
  cognition := ground.cognition
  existing := ⟨true,0,trivial,fun _ _ => trivial⟩
  reasons := ⟨(sourceAccount constantFrame 0 (fun _ _ => True) (fun _ => Or.inl rfl)
    (fun _ _ => ⟨fun _ => Or.inr trivial,fun _ => trivial⟩)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

def constantProduction : Production constantFrame where
  express := production.express
  articulate := production.articulate
  efficacy := production.efficacy

theorem necessaryMode :
    Ground constantFrame ∧ Determined constantFrame ∧
    (∃ g, Root constantFrame g ∧ FromItself constantFrame g ∧
      ModeOf constantFrame 1 g ∧ constantFrame.cause g 1 ∧
      Necessary constantFrame 1 ∧ ¬ FromItself constantFrame 1) := by
  obtain ⟨g, r, alone, products⟩ := productsIff constantGround constantProduction
  have zero : g = 0 := only r.1.1.1
  subst g
  have caused : constantFrame.cause 0 1 := Or.inl rfl
  have proper : (0 : Nat) ≠ 1 := Nat.zero_ne_one
  exact ⟨constantGround, fun _ _ => ⟨fun _ => ⟨0, trivial, Or.inl rfl⟩, fun _ => trivial⟩,
    0, r, alone, ⟨sub, Ne.symm proper, Or.inr rfl, Or.inl rfl⟩,
    caused, fun _ => trivial, (products 1).mp ⟨caused, proper⟩⟩

end Witness
end Ethica.Proofs.I
