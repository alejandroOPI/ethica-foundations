import Ethica.Proofs.CompositeMind
import Ethica.Proofs.IdeaPartTests

namespace Ethica.Proofs.II.CompositeMindTests

open I PartII IdeaParts IdeaPartTests OtherObjects
open OtherObjectTests (occurs candidates probe effect)

def observer : Observer ideas Bool where
  act y := y = ideas.idea 2
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 2+10 at eq; omega
  absent := ⟨false,fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 2)
  includes := rfl
  view _ w := w

theorem registered : Registration observer account (occurs true) where
  dated := by
    intro x e _ hit w
    have ne : e ≠ 0 := by rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega
    change e+10 = 0 ∨ w = true ↔ e = 0 ∨ w = true
    simp [ne]
  active := by
    intro x e _ hit
    refine ⟨fun z => world.cause z e ∧ z ≠ e,fun _ => Iff.rfl,
      ⟨Or.inl (Or.inr hit),?_⟩,fun _ _ => rfl⟩
    rcases hit with ⟨(eq|eq),yes⟩|⟨eq,_,yes⟩ <;> omega
  stable := fun _ _ _ _ _ _ _ same => Eq.symm same

theorem analyzed : FiniteAnalysis world (· = 2) :=
  analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)

/-- The component causes of 2 introduce no new effects *of* 2.
Its only outward effect remains 3. -/
theorem seen (e : Nat) : observer.sees (ideas.idea e) ↔ e = 3 := by
  constructor
  · rintro ⟨⟨x,member,_,_,path⟩,_⟩
    change x = 2 at member
    subst x
    rw [ideas.faithful] at path
    have chain : Path world.cause 2 e := by
      simpa only [ideas.faithful] using
        (map_path ideas.object (IdeaOrder world ideas) world.cause (fun _ _ edge => edge) path)
    have starts (y) (edge : world.cause 2 y) : y = 3 := by
      simp [world,extra,occurs,candidates] at edge
      exact edge
    have dead (y) : ¬ world.cause 3 y := by simp [world,extra,occurs,candidates]
    cases chain with
    | edge e => exact starts _ e
    | step edge tail =>
      rw [starts _ edge] at tail
      cases tail with
      | edge e | step e _ => exact (dead _ e).elim
  · rintro rfl
    exact II.p12 observer foundation registered 2 rfl 3 (Or.inl ⟨Or.inl rfl,rfl⟩)

def evidence : BodyEvidence observer production account 2 Unit where
  event := occurs true
  domain := candidates
  q := probe true
  reg := registered
  locality := fun u v e agree =>
    OtherObjectTests.localTest true u v e (fun x hit => agree x (Or.inl hit))
  readable := by
    intro g _ u v left right equal a _
    obtain ⟨z,rooted⟩ := root (OtherObjectTests.foundation true)
    exact OtherObjectTests.reads true z rooted u v left right equal a
      (fun x _ => Or.inl (OtherObjectTests.onlyRoot rooted.1.1.1))
  covered _ eq := Or.inl eq
  realized := by
    intro x e _ diff
    have hit := (effect true x e).mp diff
    refine ⟨hit,fun sub => ?_⟩
    have zero := onlyRoot sub
    rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega
  extended := rfl
  felt := ⟨3,Or.inl ⟨Or.inl rfl,rfl⟩,(seen _).mpr rfl⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ hit
    rw [(seen e).mp hit]
    exact Or.inl rfl
  add := OtherObjectTests.additive true
  channels := OtherObjectTests.channels true
  identify := by
    rintro x (rfl|rfl) _ included
    · rfl
    · rcases included 3 (Or.inr ⟨rfl,rfl,rfl⟩) with no | ⟨bad,_⟩
      · exact ((by decide : 3 ≠ 1) no).elim
      · exact ((by decide : 2 ≠ 4) bad).elim

/-- Each of 6 and 7 contributes a proper idea. Their shared
subcomponent 8 is a single idea. Neither constituent is an event
perceived by this observer under the reading of II.12. -/
theorem integrated :
    First observer.toActivity 12 ∧ Composite production ideas true 12 parts ∧
    (∀ j, Composite production ideas true (ideas.idea (parts j)) (children j)) ∧
    Strict ideas 18 12 ∧ (∀ j, ¬ observer.sees (ideas.idea (parts j))) ∧
    (∀ stock, stock 10 → (explains account ideas 12 stock ↔ stock 16 ∧ stock 17)) ∧
    ∀ z, Path (IdeaOrder world ideas) (ideas.idea z) 12 ↔
      accounts ideas 2 parts (fun _ => True) z := by
  have agree (j k : Bool) : IdeaEvents.agrees ideas (children j k) := by
    intro w
    change children j k + 10 = 0 ∨ w = true ↔ children j k = 0 ∨ w = true
    cases j <;> cases k <;> simp [children]
  obtain ⟨first,main,sub,stocks,paths⟩ :=
    II.p15Strict observer foundation production evidence assembly agreement childBuild agree (atWholeOfAnalysis analyzed)
  refine ⟨first,main,fun j => (sub j).1,(sub false).2 true,?_,?_,paths⟩
  · intro j
    rw [seen]
    cases j <;> decide
  · intro stock zero
    rw [show 12 = ideas.idea observer.subject from rfl,
      stocks stock (by rintro x rfl; exact zero)]
    exact ⟨fun all => ⟨all false,all true⟩,fun both j => by cases j; exact both.1; exact both.2⟩

end Ethica.Proofs.II.CompositeMindTests
