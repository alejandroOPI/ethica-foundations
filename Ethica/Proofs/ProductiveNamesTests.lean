import Ethica.Proofs.ProductiveNames
import Ethica.Proofs.ContributionTests

namespace Ethica.Proofs.II.ProductiveNamesTests

open I I.Witness EssenceProduction ProductiveNames

abbrev Description := Nat → (Nat → Prop) → Prop

/-- Conception of a thing can proceed through any one of its
expressions. The concept records the sufficient supplies for each product. -/
def vocabulary (p : Production frame) (r : Rules Nat Nat) :
    Concepts frame p.express Description where
  name := meaning p r
  conceive a u := u (.inl (meaning p r a))
  form x u := ∃ a, p.express x a ∧ u (.inl (meaning p r a))

theorem present (p : Production frame) (r : Rules Nat Nat) :
    Presentations (vocabulary p r) := by
  let d := vocabulary p r
  refine ⟨d.conceive,fun _ _ => id,?_,?_⟩
  · intro _ a _ _ _ perm _ fixed u h
    change u (perm (key d a))
    rw [fixed]
    exact h
  · intro _ a _ _
    exact ⟨fun j => j = key d a,rfl,.inr (.inr a),by simp [key],by simp [key]⟩

theorem inheritance (p : Production frame) (r : Rules Nat Nat) :
    Inherits (vocabulary p r) :=
  inheritsOfTransfer _ fun _ a _ hit _ yes => ⟨a,hit,yes⟩

namespace Distinct
open I.ContributionTests.Paired

def concept := vocabulary system rules

theorem family (r : Rules Nat Nat) (a : Nat) :
    Particulars (vocabulary system r) (fun x => pair x a) (meaning system r a) := by
  refine ⟨⟨_,.inl rfl⟩,?_⟩
  intro x member
  have pos : x ≠ 0 := by unfold pair at member; omega
  refine ⟨fun s => pos (only s),?_⟩
  rintro u ⟨b,hit,seen⟩
  have other : pair x b := hit.resolve_left pos
  have eq : b = a := by unfold pair at member other; omega
  subst b
  exact seen

theorem robust : ∀ e, Solution system rules e → FiniteGrowth e := by
  apply growthIff.mpr
  intro prior a new
  refine ⟨2*a+1,Contribution.restore (direct Nat.one_ne_zero (.inr (.inl rfl))),?_⟩
  intro b old yes
  have mode : ¬ Substance frame (2*a+1) := fun s => by have := only s; omega
  obtain ⟨_,⟨member,_⟩,_⟩ := (widest.2 _ mode b).mp yes
  have eq : b = a := by unfold pair at member; omega
  exact new (eq ▸ old)

/-- The two names are rule descriptions. Their inequality is a
conclusion from the different consequences of the paired rules. -/
theorem both :
    ∃ g a b, Root frame g ∧
      Common book concept (fun x => pair x 0) (concept.name 0) g a ∧
      Common book concept (fun x => pair x 1) (concept.name 1) g b ∧
      AttributeOf concept g (fun x => pair x 0) (concept.name 0) a ∧
      AttributeOf concept g (fun x => pair x 1) (concept.name 1) b ∧ a ≠ b := by
  have sep := separates (robust _ least)
  have fit : ∀ c, Coherent concept rules c := byMeaning rfl
  have ne : concept.name 0 ≠ concept.name 1 :=
    fun eq => Nat.zero_ne_one (identifies (fit _) sep eq rfl)
  exact p2 ground system book concept (present _ _) (inheritance _ _)
    (family rules 0) (family rules 1) (fit _) (fit _) sep ne

/-- Leaving the physical production and every I.25 law alone,
replace all the descriptions by one mark. Even a common attribute
then fails for the family containing modes 1 and 3. -/
def blank : Concepts frame system.express Unit where
  name _ := ()
  conceive _ u := u (.inl ())
  form _ u := u (.inl ())

theorem noCommon :
    Presentations blank ∧ Inherits blank ∧
    Particulars blank (fun x => x = 1 ∨ x = 3) () ∧
    Separated system rules ∧ ¬ Coherent blank rules () ∧
    ¬ ∃ g a, Common book blank (fun x => x = 1 ∨ x = 3) () g a := by
  have sep := separates (robust _ least)
  refine ⟨⟨blank.conceive,fun _ _ => id,?_,?_⟩,inheritsOfTransfer _ (fun _ _ _ _ _ => id),
    ⟨⟨1,.inl rfl⟩,?_⟩,sep,fun fit => Nat.zero_ne_one (identifies fit sep rfl rfl),?_⟩
  · intro _ a _ _ _ perm _ fixed u h
    change u (perm (key blank a))
    rw [fixed]
    exact h
  · intro _ a _ _
    exact ⟨fun j => j = key blank a,rfl,.inr (.inr a),by simp [key],by simp [key]⟩
  · intro x member
    exact ⟨fun s => by have := only s; omega,fun _ => id⟩
  rintro ⟨g,a,_,_,_,_,all⟩
  have first := (((all 1 (.inl rfl)).2.2.2 a).1.mpr rfl).resolve_left Nat.one_ne_zero
  have third := (((all 3 (.inr rfl)).2.2.2 a).1.mpr rfl).resolve_left (by decide)
  unfold pair at first third
  omega

/-- Each partner can now sustain the other under any attribute.
Derivations from the source still stay within the original pair. -/
def loose : Rules Nat Nat := fun a x req =>
  (pair x a ∧ req = (· = 0)) ∨
  ∃ b z, pair x b ∧ pair z b ∧ x ≠ z ∧ req = (· = z)

theorem full : Solution system loose (fun _ _ => True) := by
  refine ⟨fun s hs _ => iff_of_true trivial (.inl (only hs)),?_⟩
  intro x mode a
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  have fit : pair x ((x-1)/2) := by unfold pair; omega
  obtain ⟨z,other,ne⟩ : ∃ z, pair z ((x-1)/2) ∧ x ≠ z := by
    rcases fit with h|h
    · exact ⟨_,.inr rfl,by omega⟩
    exact ⟨_,.inl rfl,by omega⟩
  exact iff_of_true trivial ⟨_,.inr ⟨_,z,fit,other,ne,rfl⟩,fun _ _ => trivial⟩

theorem leastOnly : FiniteGrowth (Generated system loose) ∧
    ForcedCoverage system loose ∧ ¬ ∀ e, Solution system loose e → FiniteGrowth e := by
  have derive (x a) (fit : pair x a) : Generated system loose x a := by
    refine .apply (req := (· = 0)) ?_ (.inl ⟨fit,rfl⟩) ?_
    · intro s
      have := only s
      unfold pair at fit
      omega
    rintro _ rfl
    exact .source sub (.inl rfl)
  have stays {x a} (hit : Generated system loose x a) : x = 0 ∨ pair x a := by
    induction hit with
    | source sub _ => exact .inl (only sub)
    | apply _ law _ ih =>
      rcases law with ⟨fit,_⟩|⟨b,z,left,right,_,rfl⟩
      · exact .inr fit
      have partner := ih z rfl
      unfold pair at left right partner ⊢
      omega
  refine ⟨growthOfDistinctive ?_,(coverageIff ground).mpr ?_,?_⟩
  · intro a
    refine ⟨2*a+1,derive _ _ (.inl rfl),fun b hit => ?_⟩
    have := stays hit
    unfold pair at this
    omega
  · intro x
    by_cases eq : x = 0
    · subst x
      exact ⟨0,.source sub (.inl rfl)⟩
    exact ⟨(x-1)/2,derive _ _ (by unfold pair; omega)⟩
  intro all
  obtain ⟨_,_,no⟩ := (freshIff _).mp (all _ full) [0] 1 (by simp)
  exact no 0 (by simp) trivial

def otherBook : Account system (Nat → Prop) := {book with
  rules := loose
  actual := by
    refine ⟨fun _ _ _ => Iff.rfl,?_⟩
    intro x mode a
    constructor
    · intro hit
      refine ⟨_,.inl ⟨hit.resolve_left (fun eq => mode (eq.symm ▸ sub)),rfl⟩,?_⟩
      rintro _ rfl
      exact .inl rfl
    rintro ⟨_,⟨fit,rfl⟩|⟨_,z,left,right,_,rfl⟩,given⟩
    · exact .inr fit
    have hit : z = 0 ∨ pair z a := given z rfl
    unfold pair at left right hit
    exact .inr (by unfold pair; omega)
  productive := by
    rintro _ x _ mode (⟨_,rfl⟩|⟨_,z,_,_,_,rfl⟩) _
    · exact ⟨0,rfl,.inl rfl⟩
    exact ⟨z,rfl,.inr (fun eq => mode (eq.symm ▸ sub))⟩
  coverage := leastOnly.2.1 }

/-- Even with all the premises of II.1, exclusivity in the actual
solution need not be exclusivity in every solution. -/
theorem varies :
    ∃ g a, Root frame g ∧
      Common otherBook (vocabulary system loose) (fun x => pair x 0)
        (meaning system loose 0) g a ∧
      AttributeOf (vocabulary system loose) g (fun x => pair x 0) (meaning system loose 0) a ∧
      ∃ e, Solution system loose e ∧ e 1 0 ∧ e 1 1 := by
  obtain ⟨g,a,root,common,only⟩ := p1 ground system otherBook _ (present _ _) (inheritance _ _)
    (family loose 0) (byMeaning rfl _) (separates leastOnly.1)
  exact ⟨g,a,root,common,only,_,full,trivial,trivial⟩

end Distinct

namespace Regress

/-- Attributes 0 and 1 have identical rules. Modes 1 and 2 follow
under either. For each later triple the source supplies all three
under a fresh attribute. The extra rule under 0 and 1 lets a mode
use the corresponding member of the next triple. -/
def label (a : Nat) := if a ≤ 1 then 0 else a

def slot (x : Nat) := if x < 3 then 0 else x / 3 + 1

def system : Production frame where
  express x a := x = 0 ∨ slot x = label a ∨ (3 ≤ x ∧ a ≤ 1 ∧ x % 3 = a)
  articulate x _ _ _ := ⟨slot x,.inr (.inl (by unfold label slot; split <;> simp <;> omega))⟩
  efficacy _ _ _ s _ _ := .inl (only s)

def rules : Rules Nat Nat := fun a x req =>
  (slot x = label a ∧ req = (· = 0)) ∨ (3 ≤ x ∧ a ≤ 1 ∧ req = (· = x+3))

theorem groundSlot (x : Nat) : Generated system rules x (slot x) := by
  by_cases eq : x = 0
  · subst x
    exact .source sub (.inl rfl)
  refine .apply (fun s => eq (only s)) (req := (· = 0)) (.inl ⟨?_,rfl⟩) ?_
  · unfold label slot
    split <;> simp <;> omega
  rintro _ rfl
  exact .source sub (.inl rfl)

theorem actual : Solution system rules system.express := by
  refine ⟨fun _ _ _ => Iff.rfl,?_⟩
  intro x mode a
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  constructor
  · intro hit
    rcases hit.resolve_left pos with direct|⟨later,small,residue⟩
    · refine ⟨_,.inl ⟨direct,rfl⟩,?_⟩
      rintro _ rfl
      exact .inl rfl
    refine ⟨_,.inr ⟨later,small,rfl⟩,?_⟩
    rintro _ rfl
    exact .inr (.inr ⟨by omega,small,by omega⟩)
  rintro ⟨_,⟨direct,rfl⟩|⟨later,small,rfl⟩,given⟩
  · exact .inr (.inl direct)
  have hit := given (x+3) rfl
  change x+3 = 0 ∨ slot (x+3) = label a ∨ _ at hit
  unfold slot label at hit
  exact .inr (.inr ⟨later,small,by split at hit <;> omega⟩)

def book : Account system (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes y x := y = 0 ∨ x ≠ 0
  transfer y x _ edge := ground.cognition _ _ edge
  compose y z x left right := by
    rcases right with rfl|ne
    · exact .inl (left.resolve_right (fun no => no rfl))
    exact .inr ne
  rules := rules
  actual := actual
  productive := by
    rintro a x _ mode (⟨_,rfl⟩|⟨_,_,rfl⟩) _
    · exact ⟨0,rfl,.inl rfl⟩
    exact ⟨x+3,rfl,.inr (fun eq => mode (eq.symm ▸ sub))⟩
  coverage := (coverageIff ground).mpr fun x => ⟨_,groundSlot x⟩

def concept := vocabulary system rules

theorem equal : concept.name 0 = concept.name 1 := by
  change meaning system rules 0 = meaning system rules 1
  funext x u
  simp [meaning,system,rules,label,show Substance frame x ↔ x = 0 from
    ⟨only,fun eq => eq.symm ▸ sub⟩]
  by_cases zero : x = 0 <;> simp [zero]

theorem mental : Particulars concept (fun x => x = 1 ∨ x = 2) (concept.name 0) := by
  refine ⟨⟨1,.inl rfl⟩,?_⟩
  intro x member
  refine ⟨fun s => by have := only s; omega,?_⟩
  rintro u ⟨a,hit,seen⟩
  change x = 0 ∨ slot x = label a ∨ (3 ≤ x ∧ a ≤ 1 ∧ x % 3 = a) at hit
  have small : a = 0 ∨ a = 1 := by unfold slot label at hit; split at hit <;> split at hit <;> omega
  rcases small with rfl|rfl
  · exact seen
  rw [equal]
  exact seen

/-- For 0 or 1 take a later triple outside the finite list. For
every other attribute take the last member of its own triple. -/
theorem growth : FiniteGrowth system.express := by
  apply (freshIff _).mpr
  intro prior a new
  have bound (b : Nat) (mem : b ∈ prior) : b ≤ prior.sum := by
    clear new
    induction prior with
    | nil => simp at mem
    | cons h t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|later
      · exact Nat.le_add_right _ _
      exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  by_cases small : a ≤ 1
  · refine ⟨3*(prior.sum+1)+a,.inr (.inr ⟨by omega,small,by omega⟩),?_⟩
    intro b old hit
    have := bound b old
    have ne : b ≠ a := fun eq => new (eq ▸ old)
    simp only [system,slot,label] at hit
    split at hit <;> first | omega | split at hit <;> omega
  refine ⟨3*(a-1)+2,.inr (.inl ?_),?_⟩
  · unfold slot label
    split <;> omega
  intro b old hit
  have ne : b ≠ a := fun eq => new (eq ▸ old)
  simp only [system,slot,label] at hit
  split at hit <;> first | omega | split at hit <;> omega

theorem failure :
    FiniteGrowth system.express ∧ ForcedCoverage system rules ∧
    Dependent system rules 0 (fun x => system.express x 0 ∧ ¬ system.express x 1) ∧
    system.express 3 0 ∧ ¬ Generated system rules 3 0 ∧
    ¬ FiniteGrowth (Generated system rules) ∧
    (∃ g a, Root frame g ∧ Common book concept (fun x => x = 1 ∨ x = 2) (concept.name 0) g a) ∧
    ¬ ∃ g a, AttributeOf concept g (fun x => x = 1 ∨ x = 2) (concept.name 0) a := by
  have same : Copies system rules 0 1 := (meaningIff.mp equal).1
  have group := regress actual same growth Nat.zero_ne_one
  have three : system.express 3 0 := .inr (.inr ⟨by decide,by decide,rfl⟩)
  have missing : ¬ system.express 3 1 := by simp [system,slot,label]
  have fit : Coherent concept rules (concept.name 0) := byMeaning rfl _
  refine ⟨growth,book.coverage,group,three,(missingIff actual three).mpr
    ⟨_,⟨three,missing⟩,group⟩,fun rich => Nat.zero_ne_one
      (identifies fit (separates rich) rfl equal.symm),
    shared ground system book concept (present _ _) (inheritance _ _) mental fit,?_⟩
  rintro ⟨g,a,_,_,_,_,all⟩
  have both := (all 1 (.inl rfl)).2
  exact Nat.zero_ne_one (((both 0).mp (.inr (.inl rfl))).trans
    ((both 1).mp (.inr (.inl rfl))).symm)

end Regress
end Ethica.Proofs.II.ProductiveNamesTests
