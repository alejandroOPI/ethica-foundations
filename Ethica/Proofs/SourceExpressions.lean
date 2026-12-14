import Ethica.Proofs.AttributeCuts
import Ethica.Proofs.MutualA4
import Ethica.Proofs.EssenceProduction

namespace Ethica.Proofs.I
open EssenceProduction PartII
variable {X A W N : Type} {f : Frame X A W} {g : X} {p : Production f}

namespace SourceExpressions

/-- The converse of A4 supplies the missing causal edge for every
mode. At the root one still needs a self-requirement. -/
theorem efficacyIff (rt : Root f g) (law : II.MutualA4 f)
    {e : X → A → Prop} (art : Articulate f e) :
    Efficacy f e ↔ f.needs g g := by
  constructor
  · intro eff
    obtain ⟨a,hit⟩ := art g g rt.1.1.1 rt.1.1.1.1
    exact (law g g).mp (eff g g a rt.1.1.1 (rt.1.1.2.1 a) hit)
  · intro self s x _ sub _ _
    rw [rt.1.2 _ sub]
    exact (law _ _).mpr ((rt.2 x).2.1.elim (fun eq => eq.symm ▸ self) id)

/-- Follow the essential contributor at each rule application.
The attribute stays fixed even if the tree has infinitely many
branches. No assumption that every possession is expressed. -/
theorem trace (rt : Root f g) {rules : Rules X A} {makes : X → X → Prop}
    (actual : Solution p rules p.express) (law : Productive p rules makes)
    {x a} (tree : Generated p rules x a) :
    p.express g a ∧ (x = g ∨ Path makes g x) := by
  induction tree with
  | source sub hit => exact ⟨rt.1.2 _ sub ▸ hit,.inl (rt.1.2 _ sub)⟩
  | apply mode rule inputs ih =>
    obtain ⟨y,used,edge⟩ := law _ _ _ mode rule (fun z hz => contained actual (inputs z hz))
    obtain ⟨hit,eq|path⟩ := ih y used
    · exact ⟨hit,.inr (.edge (eq ▸ edge))⟩
    exact ⟨hit,.inr (II.joinPath path (.edge edge))⟩

theorem shared (h : Ground f) (rt : Root f g) (d : Account p N) (x : X) :
    ∃ a, p.express x a ∧ p.express g a ∧ (x = g ∨ Path d.makes g x) := by
  obtain ⟨a,tree⟩ := (EssenceProduction.coverageIff h).mp d.coverage x
  exact ⟨a,contained d.actual tree,trace rt d.actual d.productive tree⟩

/-- Representation in the other direction. When every modal
expression occurs at the source, use singleton supplies. This
constructs an account. It makes no claim that the text forces
essential causation to be ordinary causal ancestry. -/
def direct (p : Production f) (rt : Root f g)
    (lift : ∀ x a, p.express x a → p.express g a) : Account p (A → Prop) where
  constitution := profiles f
  unique _ _ eq := eq
  makes := Path f.cause
  transfer _ _ _ cause := .edge cause
  compose _ _ _ := II.joinPath
  rules a x req := p.express x a ∧ req = (· = g)
  actual := by
    refine ⟨fun _ _ _ => Iff.rfl,fun x _ a => ⟨fun hit => ?_,fun ⟨_,rule,_⟩ => rule.1⟩⟩
    exact ⟨_,⟨hit,rfl⟩,fun y eq => eq.symm ▸ lift x a hit⟩
  productive := by
    rintro a x _ _ ⟨hit,rfl⟩ _
    exact ⟨g,rfl,.edge (p.efficacy g x a rt.1.1.1 (rt.1.1.2.1 a) hit)⟩
  coverage := by
    intro e sol x s sub inside
    obtain ⟨a,hit⟩ := p.articulate x s sub inside
    refine ⟨a,?_⟩
    by_cases sx : Substance f x
    · exact (sol.1 x sx a).mpr hit
    exact (sol.2 x sx a).mpr ⟨_,⟨hit,rfl⟩,fun y eq => eq.symm ▸
      (sol.1 g rt.1.1.1 a).mpr (lift _ _ hit)⟩

/-- With a single attribute per mode the obstruction is exact. -/
theorem accountIff (h : Ground f) (rt : Root f g)
    (single : ∀ x, ¬ Substance f x → ∀ a b, p.express x a → p.express x b → a = b) :
    Nonempty (Account p (A → Prop)) ↔ ∀ x a, p.express x a → p.express g a := by
  refine ⟨?_,fun lift => ⟨direct p rt lift⟩⟩
  rintro ⟨d⟩ x a hit
  by_cases sub : Substance f x
  · exact rt.1.2 x sub ▸ hit
  obtain ⟨b,other,source,_⟩ := shared h rt d x
  exact single x sub b a other hit ▸ source

end SourceExpressions
end Ethica.Proofs.I
