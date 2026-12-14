import Ethica.Proofs.Growth
import Ethica.Proofs.DatedOrderTests

namespace Ethica.Proofs.I.CausalPowerTests

open Witness CausalPower GrowthTests

def missing (a : Nat) := a ≠ 0

theorem different : missing ≠ (profiles frame).essence 0 :=
  fun same => (Eq.mpr (congrFun same 0) (divine.2.1 0)) rfl

/-- One model, one proposed nature. All the formal effects survive
the omission, but no finite causal account can reach the source. -/
theorem omission :
    Ground frame ∧ FiniteGrowth shared ∧ ¬ Distinctive shared ∧
    Effects shared missing = Power frame 0 ∧
    CausalPower.Universal (profiles frame) ((profiles frame).essence 0) ∧
    ¬ Trace (profiles frame) missing 0 ∧ ¬ CausalPower.Universal (profiles frame) missing := by
  have no := fun priv => overlap.2.2.2.2 ((recoverProfile _).mpr priv)
  have all : Effects shared missing = Power frame 0 := funext fun x =>
    propext ⟨fun _ => .inl rfl,fun _ => ⟨x+1,Nat.succ_ne_zero _,above _ _ (by omega)⟩⟩
  obtain ⟨g,r,_,_,idn⟩ := p34 ground sharedProduction
  rw [only r.1.1.1] at idn
  have identity := idn (profiles frame) (fun _ _ eq => eq)
  refine ⟨ground,sharedGrowth,no,all,(identity _).mpr rfl,?_,fun h => different ((identity _).mp h)⟩
  intro path
  have eq := origin ground.cognition path sub
  exact (Eq.mpr (congrFun eq 0) (show EternalAspect frame 0 0 from
    fun _ => ⟨.inl rfl,.inl rfl⟩)) rfl

/-- No bearer in this frame has the proposed actuality. In particular,
the claims at modes in the next example have no finite justification. -/
theorem noTrace (x) : ¬ Trace (profiles frame) missing x := by
  intro path
  induction path with
  | relay _ _ ih => exact ih
  | start direct =>
    obtain ⟨y,eq,_⟩ := direct
    have one : EternalAspect frame y 1 :=
      Eq.mpr (congrFun eq 1) (show missing 1 from Nat.succ_ne_zero 0)
    have zero := (one false).1.resolve_right Bool.false_ne_true
    subst y
    exact (Eq.mp (congrFun eq 0) (show EternalAspect frame 0 0 from
      fun _ => ⟨.inl rfl,.inl rfl⟩)) rfl

/-- Let the proposed power pass around the modes. With the
switch on, also let it pass through the self-cause at the source. -/
def circular (on : Bool) (n : Nat → Prop) (x : Nat) :=
  Trace (profiles frame) n x ∨ (n = missing ∧ (on = true ∨ x ≠ 0))

theorem solves (on : Bool) : Solution (profiles frame) (circular on) := by
  intro n x
  constructor
  · rintro (path | ⟨rfl,enabled⟩)
    · rcases (least _ _ _).mp path with hit | ⟨y,prev,edge⟩
      · exact .inl hit
      · exact .inr ⟨y,.inl prev,edge⟩
    · rcases enabled with yes | mode
      · exact .inr ⟨0,.inr ⟨rfl,.inl yes⟩,.inl rfl⟩
      · exact .inr ⟨x+1,.inr ⟨rfl,.inr (Nat.succ_ne_zero _)⟩,.inr ⟨mode,.inl rfl⟩⟩
  · rintro (hit | ⟨y,prev | ⟨eq,yes | mode⟩,edge⟩)
    · exact .inl (.start hit)
    · exact .inl (.relay prev edge)
    · exact .inr ⟨eq,.inl yes⟩
    · exact .inr ⟨eq,.inr (fun zero => mode (sub.2 y (ground.cognition _ _ (zero ▸ edge))))⟩

theorem explained : Explained (profiles frame) (circular false) := by
  intro n x proof
  rcases proof with path | ⟨eq,enabled⟩
  · rcases traced _ n x path with hit | ⟨y,ne,prev,edge⟩
    · exact .inl hit
    · exact .inr ⟨y,ne,.inl prev,edge⟩
  · exact .inr ⟨x+1,Nat.succ_ne_self _,.inr ⟨eq,.inr (Nat.succ_ne_zero _)⟩,
      .inr ⟨enabled.resolve_left Bool.false_ne_true,.inl rfl⟩⟩

theorem switch :
    Solution (profiles frame) (circular false) ∧ Solution (profiles frame) (circular true) ∧
    (∀ n x, x ≠ 0 → (circular false n x ↔ circular true n x)) ∧
    (∀ x, x ≠ 0 → circular false missing x) ∧ ¬ circular false missing 0 ∧
    (∀ x, circular true missing x) ∧ ¬ Explained (profiles frame) (circular true) := by
  have all (x) : circular true missing x := .inr ⟨rfl,.inl rfl⟩
  have no : ¬ CausalPower.Universal (profiles frame) missing := fun univ =>
    noTrace 0 ((traceIff.mp univ) 0)
  exact ⟨solves _,solves _,fun n x mode => by simp [circular,mode],
    fun _ mode => .inr ⟨rfl,.inr mode⟩,
    fun h => h.elim (noTrace 0) (fun extra => extra.2.elim Bool.false_ne_true (fun ne => ne rfl)),
    all,fun why => no ((single ground.cognition sub (fun _ => .inl rfl) (solves _) why _).mp all)⟩

/-- I.20 still matters even when there are private effects. -/
theorem tags :
    Distinctive production.express ∧ CausalPower.Universal (tagged frame) ((tagged frame).existence 0) ∧
    ¬ CausalPower.Universal (tagged frame) ((tagged frame).essence 0) := by
  have eq := actual ground.cognition sub (fun _ => .inl rfl) (tagged frame)
  exact ⟨privateEffects,(eq _).mpr rfl,fun h => by cases congrArg Prod.fst ((eq _).mp h)⟩

open DatedOrderTests.Line Determination in
theorem twoActions :
    CausalPower.Universal account.constitution (account.constitution.essence 0) ∧
    line.acts (false,()) 2 False ∧ line.acts (true,()) 2 True ∧
    DatedOrder.ProductionOrder line false ≠ DatedOrder.ProductionOrder line true := by
  obtain ⟨h,_,left,right,ne⟩ := prescribed
  obtain ⟨g,r,link⟩ := CausalPower.exercise h products account exercise.law exercise.supply
  rw [only r.1.1.1] at link
  obtain ⟨univ,l⟩ := (link _ _ _ _).mpr ⟨rfl,left⟩
  exact ⟨univ,l,((link _ _ _ _).mpr ⟨rfl,right⟩).2,ne⟩

end Ethica.Proofs.I.CausalPowerTests
