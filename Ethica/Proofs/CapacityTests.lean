import Ethica.Proofs.MindTests

namespace Ethica.Proofs.III.CapacityTests

open I I.Witness V II.Tests

theorem empty {X : Type} {items : X → Prop} (none : ∀ x, ¬ items x) : Capacity items 0 := by
  refine ⟨⟨Fin.elim0, fun j => Fin.elim0 j, fun ⦃j⦄ => Fin.elim0 j⟩, ?_⟩
  rintro k ⟨family, inside, _⟩
  by_cases pos : 0 < k
  · exact (none _ (inside ⟨0, pos⟩)).elim
  · omega

theorem single {X : Type} {items : X → Prop} (item : X) (here : items item)
    (only : ∀ x, items x → x = item) : Capacity items 1 := by
  refine ⟨⟨fun _ => item, fun _ => here, fun ⦃i j⦄ _ => Subsingleton.elim i j⟩, ?_⟩
  rintro k ⟨family, inside, distinct⟩
  by_cases large : 1 < k
  · let first : Fin k := ⟨0, by omega⟩
    let second : Fin k := ⟨1, large⟩
    have eq := distinct ((only _ (inside first)).trans (only _ (inside second)).symm)
    exact (Nat.zero_ne_one (congrArg Fin.val eq)).elim
  · omega

theorem quiet : Capacity (silent.event silent.body) 0 ∧ Capacity silent.sees 0 :=
  ⟨empty (fun _ e => e.1 rfl), empty (fun _ => id)⟩

theorem stimulated :
    Capacity (observer.event observer.body) 1 ∧ Capacity observer.sees 1 :=
  ⟨single 2 rfl (fun _ h => h), single 9 rfl (fun _ h => h)⟩

def scales : Measures Bool where
  Entity := Nat
  Attribute := Nat
  State := Bool
  frame := frame
  ground := ground
  ideas := presentation
  observer b := if b then observer else silent
  reports := by
    intro b y seen
    cases b with
    | false => exact (show False from seen).elim
    | true =>
      change y = 9 at seen
      subst y
      exact ⟨rfl, rfl⟩
  events b := if b then 1 else 0
  thoughts b := if b then 1 else 0
  countBody b := by cases b; exact quiet.1; exact stimulated.1
  countMind b := by cases b; exact quiet.2; exact stimulated.2
  physical n := 2*n
  mental n := n+4
  bodyScale := by intros; omega
  mindScale := by intros; omega

theorem differentUnits :
    scales.body false < scales.body true ∧ scales.mind false < scales.mind true ∧
    scales.body true - scales.body false ≠ scales.mind true - scales.mind false := by
  have increase : scales.body false < scales.body true := by change 0 < 2; decide
  exact ⟨increase, (parallelScales scales false true).1.mp increase, by change 2 ≠ 1; decide⟩

/-- The subject sees the idea of its body, even though it is reporting
no current event in that body. This additional idea is canonical. -/
def additional : II.Mind presentation := { silent with
  sees := fun y => y = presentation.idea 1
  localize := fun _ event _ => (event.1 rfl).elim
  discriminate := fun x other => ⟨x, ⟨other, rfl⟩, fun seen => other (by
    change x = 1
    simpa only [presentation.faithful] using congrArg presentation.object seen)⟩ }

theorem unreported :
    Ground frame ∧ ¬ ReportsOnly additional ∧
    Capacity (additional.event additional.body) 0 ∧ Capacity additional.sees 1 ∧
    Capacity (observer.event observer.body) 1 ∧ Capacity observer.sees 1 ∧
    (∀ k, Fits (additional.event additional.body) k → Fits additional.sees k) ∧
    (∀ k, Fits (observer.event observer.body) k → Fits observer.sees k) := by
  exact ⟨ground, fun reports => (reports _ (show additional.sees (presentation.idea 1) from rfl)).1.1 rfl,
    quiet.1, single 6 rfl (fun _ h => h), stimulated.1, stimulated.2,
    forwardCapacity ground additional, forwardCapacity ground observer⟩

end Ethica.Proofs.III.CapacityTests
