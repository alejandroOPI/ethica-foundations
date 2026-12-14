import Ethica.Proofs.Kinds
import Ethica.Proofs.PrivationTests
import Ethica.Proofs.StrivingTests

namespace Ethica.Proofs.II.Merchants

open I Tests PrivationTests

/-- Given positive a and an integral fourth proportional, the merchant's
recipe gives the unique answer. Do not round a fractional answer down. -/
def recipe (a b c : Nat) := b*c/a

theorem proportion {a b c : Nat} (pos : 0 < a) (exactDivision : a ∣ b*c) (v : Nat) :
    a*v = b*c ↔ v = recipe a b c := by
  have solves : a * recipe a b c = b*c := Nat.mul_div_cancel' exactDivision
  exact ⟨fun eq => Nat.eq_of_mul_eq_mul_left pos (eq.trans solves.symm),
    fun eq => eq.symm ▸ solves⟩

/-- Use the family a : a*r = 3 : v for positive a and r. Each
multiplier occurs at every positive value of the first term. -/
abbrev Case := Nat × Nat
def first (s : Case) := s.1+1
def factor (s : Case) := s.2+1
def terms (s : Case) : Option Bool → Nat
  | none => 3
  | some false => first s
  | some true => first s * factor s

abbrev sheet := book terms
def fourth (s : Case) := factor s * 3
def groups (r : Bool × Nat) (s : Case) := terms s (some r.1) = r.2
def allTerms (_ : Option Bool) := True
def readThird (k : Option Bool) := k = none
def alone (ks : Option Bool → Prop) := ∀ k, ks k → k = none
def together (_ : Option Bool → Prop) := True
abbrev exampleCase : Case := (0,1)
abbrev other : Case := (0,2)

def calculate (x : Option Bool → Nat) := recipe (x (some false)) (x (some true)) (x none)

theorem solves (s : Case) : fourth s = calculate (terms s) := by
  have equation : first s * fourth s = (first s * factor s) * 3 :=
    (Nat.mul_assoc _ _ _).symm
  exact (proportion (Nat.succ_pos _) ⟨_,equation.symm⟩ _).mp equation

def lesson (token day x : Nat) := x = 3 ∨ (day = 0 ∧ x = token)
def absent (_ _ : Nat) := False

theorem taught {U : Type} (domains : U → Case → Prop) :
    Recalled (lesson 11) absent 1 11 ∧ Provenance sheet allTerms domains .imagination fourth := by
  have pair : lesson 11 0 3 ∧ lesson 11 0 11 := ⟨Or.inl rfl,Or.inr ⟨rfl,rfl⟩⟩
  have again : Trace (lesson 11) absent 1 3 := .contact (Or.inl rfl)
  exact ⟨memoryReport (by decide : 0 < 1) pair again,
    .sign _ none trivial (lesson 11) absent 1 11 (fun _ => ⟨again,Or.inr pair⟩)⟩

/-- Reason reads a common third term and the entries shared
by exercises with the same entry in the relevant column. Use II.40
to combine them by the rule proved from proportionality above. -/
theorem demonstration : Provenance sheet allTerms groups .reason fourth := by
  have facts (k : Option Bool) : Provenance sheet allTerms groups .reason (fun s => terms s k) := by
    cases k with
    | none => exact .common _ fun _ _ => rfl
    | some col =>
      refine .relative _ (fun value => (col,value)) (fun s => ⟨terms s (some col),rfl⟩)
        (fun _ _ _ left right => left.trans right.symm) ?_
      exact fun _ _ _ left same => (congrFun same ⟨some col,trivial⟩).symm.trans left
  rw [show fourth = (fun s => calculate (terms s)) from funext solves]
  exact .infer (fun k s => terms s k) calculate facts

/-- A whole scaling map is the nature in this example. Its action
on a unit suffices to identify it even without testing it on three. -/
noncomputable def order : Order (world higher) Unit Nat where
  initial := ()
  source _ := Private.ground
  divine _ := Private.atRoot.1.1
  law _ x := x
  acts _ x r := r = x
  enabled _ _ := True
  rule _ _ _ := ⟨fun eq => ⟨trivial,eq⟩,And.right⟩
  event _ r := r

def production : Production (world higher) where
  express x a := a = 0 ∨ x = a
  articulate _ _ _ _ := ⟨0,Or.inl rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (sole _ sub)

noncomputable def scales : III.Dynamics III.StrivingTests.living order (Nat → Nat) where
  essence x n := x*n
  response scale c := (scale 1,c.map scale)
  perform x c := (x,c.map (x*·))
  nature _ x _ := by funext c; simp [order]
  internal _ _ _ acted _ := acted

theorem glance : Provenance sheet allTerms groups .intuition fourth := by
  refine .intuit production scales Private.ground Private.atRoot factor 0
    (fun _ sub => Nat.succ_ne_zero _ (sole _ sub)) (fun _ => Or.inl rfl)
    (· = none) (fun row _ => (row ⟨some true,trivial⟩ / row ⟨some false,trivial⟩,none)) ?_ ?_ (fun scale => scale 3)
  · rintro s _ rfl
    exact congrArg (fun n => (n,none)) (Nat.mul_div_cancel_left (factor s) (Nat.succ_pos s.1))
  · intro s t same
    have units := congrArg Prod.fst (same none rfl)
    change factor s*1 = factor t*1 at units
    rw [Nat.mul_one,Nat.mul_one] at units
    exact congrArg scales.essence units

/-- An exact verdict for every proposal does not identify which
of the three ways the merchant reached it. -/
theorem threeWays :
    (∀ kind, Provenance sheet allTerms groups kind fourth) ∧
    sheet.distinguishes together fourth ∧
    (∀ s v, sheet.licenses s allTerms (fun t => fourth t = v) ↔
      calculate (terms s) = v) ∧
    fourth exampleCase = 6 := by
  have h := soundWorld higher
  have law := faithfulBook terms
  have known := (globalKinds h law demonstration (can := together) trivial).1 (by intro eq; cases eq)
  refine ⟨?_,(globalVerdicts h law glance (can := together) trivial).1 (by intro eq; cases eq),?_,rfl⟩
  · intro kind
    cases kind
    · exact (taught groups).2
    · exact demonstration
    · exact glance
  · intro s v
    rw [known,solves s]

/-- With only the third term and a remembered six, there is a
successful guess and an error. Changing the multiplier goes unseen. -/
theorem roteSix :
    Provenance sheet readThird groups .imagination fourth ∧
    sheet.assents alone (· = 12) none (fun t => fourth t = 6) exampleCase ∧ fourth exampleCase = 6 ∧
    sheet.mistaken alone (· = 12) none (fun t => fourth t = 6) other ∧
    ¬ sheet.distinguishes alone fourth ∧
    ¬ Provenance sheet readThird groups .reason fourth ∧
    ¬ Provenance sheet readThird groups .intuition fourth := by
  have h := soundWorld higher
  have law := faithfulBook terms
  have same (ks) (ok : alone ks) : sheet.agrees other exampleCase ks := by
    intro k use
    rw [ok k use]
    rfl
  have confused : sheet.confused alone fourth :=
    ⟨other,fun ks ok => ⟨exampleCase,same ks ok,by decide⟩⟩
  have fail := (sheet.failureIff h alone fourth law).mpr confused
  have no {kind} (high : kind ≠ PartII.Kind.imagination)
      (route : Provenance sheet readThird groups kind fourth) :=
    fail ((globalVerdicts h law route (can := alone) (fun _ eq => eq)).1 high)
  refine ⟨.sign _ none rfl (lesson 6) absent 1 6 (fun _ =>
    ⟨.contact (Or.inl rfl),Or.inr ⟨Or.inl rfl,Or.inr ⟨rfl,rfl⟩⟩⟩),
    sheet.correctAppearance h law _ _ _ _ rfl rfl,rfl,?_,fail,
    no (by intro eq; cases eq),no (by intro eq; cases eq)⟩
  exact (exclusionReport sheet h law alone (· = 12) none (fun t => fourth t = 6) other).2.1.mpr
    ⟨rfl,by decide,fun ks ok => ⟨exampleCase,same ks ok,rfl⟩⟩

/-- Keep the sheet and the procedure. Restrict the common properties
to domains classified by the first column. No chain of the permitted inferences can
now recover the answer, though all the proposals remain decidable. -/
def byFirst (n : Nat) (s : Case) := first s = n

theorem withoutProof :
    Provenance sheet allTerms byFirst .imagination fourth ∧
    ¬ Provenance sheet allTerms byFirst .reason fourth ∧
    sheet.distinguishes together fourth ∧
    ∀ s v, sheet.licenses s allTerms (fun t => fourth t = v) ↔
      calculate (terms s) = v := by
  have law := faithfulBook terms
  have h := soundWorld higher
  have fixes (s t : Case) (agree : sheet.agrees s t allTerms) : fourth s = fourth t :=
    (solves s).trans ((congrArg calculate (funext fun k => agree k trivial)).trans (solves t).symm)
  refine ⟨(taught byFirst).2,?_,(sheet.verdictIff h together fourth law).mpr
    (fun s => ⟨allTerms,trivial,fixes s⟩),?_⟩
  · intro rational
    exact (by decide : fourth exampleCase ≠ fourth other)
      (rational.limit rfl (s := exampleCase) (t := other) fun _ => Iff.rfl)
  · intro s v
    rw [← solves s]
    exact ⟨fun yes => sheet.justified h law yes,fun eq =>
      (sheet.licenseIff h law _ _ _).mpr fun t same => (fixes s t same).symm.trans eq⟩

/-- II.42 with a demand for an explanation. Even a perfectly
accurate recipe can fail this test. Six suffices to witness it. -/
theorem explainingSix :
    (∀ v, Provenance sheet allTerms groups .reason (fun s => fourth s = v)) ∧
    Provenance sheet allTerms groups .intuition (fun s v => fourth s = v) ∧
    sheet.distinguishes together fourth ∧
    ¬ Provenance sheet allTerms byFirst .reason (fun s => fourth s = 6) := by
  refine ⟨Provenance.rationalTests.mp demonstration,
    (Provenance.verdicts (by intro eq; cases eq)).mp glance,withoutProof.2.2.1,?_⟩
  intro account
  have same := account.limit rfl (s := exampleCase) (t := other) (fun _ => Iff.rfl)
  exact (by decide : fourth other ≠ 6) (Eq.mp same rfl)

/-- The unit test alone would fail if arbitrary functions counted
as the natures of the ratios. Both give 2 at 1 and disagree at 3. -/
theorem nonScaling :
    ∃ a b : Nat → Nat, scales.response a none = scales.response b none ∧ a 3 ≠ b 3 :=
  ⟨(2*·),(·+1),rfl,by decide⟩

end Ethica.Proofs.II.Merchants
