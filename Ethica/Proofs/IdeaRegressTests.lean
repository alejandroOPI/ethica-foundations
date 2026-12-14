import Ethica.Proofs.IdeaRegress
import Ethica.Proofs.MindTests
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.II.RegressTests

open I I.Witness V PartII SecondOrder Tests

/-- Admit every causal edge between positive names. All those
names occur together at true and are absent together at false. -/
def common : Scope frame Unit where
  present x w _ := frame.holds w x
  direct _ _ := False
  via y x := y ≠ 0 ∧ frame.cause y x

theorem laws : DatedLaws common where
  absolute _ _ _ _ bad := bad.elim
  transmits _ _ edge _ _ here := .inr (here.resolve_left edge.1)

theorem live : LiveAt common true () := by
  intro x mode _
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  have cause : frame.cause (x+1) x := .inr ⟨pos,.inl rfl⟩
  exact .inr ⟨x+1,⟨Nat.succ_ne_self _,fun s => Nat.succ_ne_zero _ (only s),
    ⟨Nat.succ_ne_zero _,cause⟩,cause⟩,.inr rfl⟩

theorem rootDate (g) (s : Substance frame g) : common.present g false () :=
  .inl (only s)

def calendarOf (i : Ideas frame) (pos : ∀ z, i.idea z ≠ 0) : Dating i common where
  dated y w _ := frame.holds w (i.object y)
  sound _ _ _ := id
  complete z _ _ := by rw [i.faithful]; exact id
  realized := by
    intro z finite w t
    have nz : z ≠ 0 := fun eq => finite.1 (eq.symm ▸ sub)
    rw [i.faithful]
    simp [common,frame,nz,pos]

def usual := calendarOf presentation (by intro z; change 3*z+3 ≠ 0; omega)

/-- Both 10 and 12 are live inputs to 9. The first cannot start a
chain of ideas. For every relevant object z, z+1 supplies an idea
three places higher, a cause already allowed by the Part I frame. -/
theorem available : ActiveSources usual true () false () := by
  intro z _ _ _
  have cause : frame.cause (presentation.idea (z+1)) (presentation.idea z) :=
    .inr ⟨by change 3*z+3 ≠ 0; omega,.inr (.inr (by simp [presentation]; omega))⟩
  have nz : presentation.idea (z+1) ≠ 0 := by change 3*(z+1)+3 ≠ 0; omega
  refine ⟨presentation.idea (z+1),⟨?_,fun s => nz (only s),⟨nz,cause⟩,cause⟩,
    .inr rfl,by rw [presentation.faithful],?_⟩
  · simp [presentation]; omega
  · intro entry
    change frame.holds false (presentation.object (presentation.idea (z+1))) at entry
    rw [presentation.faithful] at entry
    exact (Nat.succ_ne_zero z (entry.resolve_right Bool.false_ne_true)).elim

theorem mixed :
    Link common 10 9 ∧ Link common 12 9 ∧ common.present 10 true () ∧
    common.present 12 true () ∧ presentation.idea (presentation.object 10) ≠ 10 ∧
    ¬ ThoughtSources presentation common ∧
    ∃ g s, Root frame g ∧ Chain usual explanation g true () 9 s ∧
      s 1 = 12 ∧ ∀ n, ¬ common.present (s n) false () ∧
        ¬ common.present (presentation.object (s n)) false () := by
  have ten : Link common 10 9 := by
    have cause : frame.cause 10 9 := .inr ⟨by decide,.inl rfl⟩
    exact ⟨by decide,fun s => (by decide : 10 ≠ 0) (only s),⟨by decide,cause⟩,cause⟩
  have twelve : Link common 12 9 := by
    have cause : frame.cause 12 9 := .inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩
    exact ⟨by decide,fun s => (by decide : 12 ≠ 0) (only s),⟨by decide,cause⟩,cause⟩
  have away : Apart common 2 := ⟨false,(),by simp [common,frame],rootDate⟩
  have bad : presentation.idea (presentation.object 10) ≠ 10 := by decide
  obtain ⟨g,s,rt,path,no⟩ := regressAt (p := products) (x := 2) ground laws usual
    explanation passage (fun z _ _ => presentation.thinking z) available live rootDate
    (by simp [common,frame]) (.inr rfl)
  refine ⟨ten,twelve,.inr rfl,.inr rfl,bad,
    fun all => bad (all 10 2 away.limited ten.2.2.1).2,g,s,rt,path,?_,no⟩
  have cause : frame.cause (s 1) 9 := (show s 0 = 9 from path.1) ▸ (path.2 0).2.2.2.1
  have eq := (path.2 1).1.2.2.1
  simp only [presentation,frame] at cause eq
  omega

/-- Exchange the objects of ideas 3 and 12 without changing which
names are ideas. The only idea available as an immediate source of
9 is now the idea of substance. Its entry at false is unrealized. -/
def exchange (x : Nat) := if x = 0 then 3 else if x = 3 then 0 else x

theorem twice (x) : exchange (exchange x) = x := by
  unfold exchange
  repeat' first | omega | split

def swapped : Ideas frame := { presentation with
  idea := fun x => presentation.idea (exchange x)
  object := fun y => exchange (presentation.object y)
  faithful := by intro x; rw [presentation.faithful,twice]
  thinking := fun x => presentation.thinking _ }

def switched := calendarOf swapped (by intro z; change 3*exchange z+3 ≠ 0; omega)

theorem missedEntry :
    (∀ y, (∃ z, swapped.idea z = y) ↔ ∃ z, presentation.idea z = y) ∧
    Link common 12 (swapped.idea 2) ∧ common.present 12 true () ∧
    swapped.idea (swapped.object 12) = 12 ∧ switched.dated 12 false () ∧
    ¬ common.present 12 false () ∧ ¬ ActiveSources switched true () false () := by
  have edge := mixed.2.1
  refine ⟨fun y => ⟨?_,?_⟩,edge,.inr rfl,rfl,.inl rfl,by simp [common,frame],?_⟩
  · rintro ⟨z,rfl⟩
    exact ⟨exchange z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨exchange z,congrArg presentation.idea (twice z)⟩
  · intro active
    obtain ⟨y,link,_,canon,real⟩ := active 2 (.inr rfl)
      (by simp [common,frame]) ⟨12,edge,.inr rfl⟩
    have cause : frame.cause y 9 := link.2.2.2
    change 3*exchange (swapped.object y)+3 = y at canon
    have eq : y = 12 := by simp only [frame] at cause; omega
    subst y
    exact (by decide : (12 : Nat) ≠ 0) ((real (.inl rfl)).resolve_right Bool.false_ne_true)

/-- Keep the frame, thought channel, dates and all the
causal links. Double the spacing between names of ideas. -/
def spaced : Ideas frame := { presentation with
  idea := fun z => 6*z+6
  object := fun y => y/6-1
  faithful := by intro z; omega
  thinking := by intro z; change channel (6*z+6) = 0; unfold channel; split <;> omega }

def wide := calendarOf spaced (by intro z; change 6*z+6 ≠ 0; omega)

theorem noEdge (y z : Nat) : ¬ frame.cause (spaced.idea y) (spaced.idea z) := by
  simp only [frame,spaced]
  omega

/-- Full II.7 for the objective order and causal paths between
the ideas as things still leave no possible first mental edge. -/
theorem onlyPaths :
    (∀ x y, Path frame.cause x y ↔ Path (IdeaOrder frame spaced) (spaced.idea x) (spaced.idea y)) ∧
    (∀ x y, Path frame.cause (spaced.idea x) (spaced.idea y)) ∧
    (∃ g s, Root frame g ∧ Mediated wide explanation g true () 2 s ∧
      ∀ n, Link common (spaced.object (s (n+1))) (spaced.object (s n))) ∧
    ¬ SourceChoice spaced common true () false () ∧
    ¬ ∃ g s, Root frame g ∧ Chain wide explanation g true () (spaced.idea 2) s := by
  have back := III.EndeavourTests.back
  have pos (z) : spaced.idea z ≠ 0 := by change 6*z+6 ≠ 0; omega
  have now : common.present 2 true () := .inr rfl
  have absent : ¬ common.present 2 false () := by simp [common,frame]
  have no : ¬ ∃ g s, Root frame g ∧ Chain wide explanation g true () (spaced.idea 2) s := by
    rintro ⟨_,s,_,start,steps⟩
    have edge : frame.cause (s 1) (s 0) := (steps 0).2.2.2.1
    rw [start,← (steps 1).1.2.2.1] at edge
    exact noEdge _ _ edge
  have mental (z) (_ : common.present z true ()) (_ : ¬ common.present z false ()) :
      products.express (spaced.idea z) spaced.thought := spaced.thinking z
  exact ⟨fun x y => byAnalysis ground.cognition spaced (back.onTargets (· = y)) x y rfl,
    fun x y => back _ _ (.inr (pos y)),
    throughObjects ground laws wide explanation passage mental (fun _ _ _ => back.onTargets _)
      (fun z _ _ _ => .inr (pos z)) live rootDate absent now,
    fun select => no ((selectionIff ground laws wide explanation passage mental live rootDate).mp
      select 2 now absent),no⟩

/-- Mixed causes still support the two chains for 9 and 30. -/
theorem mixedPair :
    ¬ ThoughtSources presentation common ∧
    ∃ g, Root frame g ∧ Paired usual explanation g true () 2 := by
  exact ⟨mixed.2.2.2.2.2.1,pairedAt (p := products) ground laws usual explanation passage
    (fun z _ _ => presentation.thinking z) available (III.EndeavourTests.back.onTargets _)
    live rootDate (by simp [common,frame]) (.inr rfl)⟩

end Ethica.Proofs.II.RegressTests
