import Ethica.Proofs.ObjectPerception
import Ethica.Proofs.OtherObjectTests

namespace Ethica.Proofs.II.BodyIdentificationTests

open I OtherObjects OtherObjectTests IdeaEvents PartII

/-- Every nonzero event requires all of its distinct causes. In
particular both 2 and 4 must act to produce 3. Only 0 has an empty
rule. The active state makes every contribution available. -/
def account (split : Bool) : CausalAccount (world split) where
  rule e req := ∀ x, req x ↔ (world split).cause x e ∧ x ≠ e
  exerts w _ _ := w = true
  produces _ _ rule x yes := ((rule x).mp yes).1
  external _ _ rule x yes := ((rule x).mp yes).2
  present _ _ _ on := Or.inr on
  covers := by
    intro w e here
    refine ⟨fun x => (world split).cause x e ∧ x ≠ e,fun _ => Iff.rfl,?_⟩
    rintro x ⟨edge,ne⟩
    rcases here with rfl | yes
    · exact (ne ((source split).2 x edge)).elim
    · exact yes
  sufficient := by
    intro e req rule w active
    by_cases zero : e = 0
    · exact Or.inl zero
    · exact Or.inr (active 0 ((rule 0).mpr ⟨Or.inl rfl,Ne.symm zero⟩))

def watch (split : Bool) (x : Nat) (ok : candidates x)
    (obj : Nat → Prop) (member : obj x) : Observer (ideas split) Bool where
  act y := y = (ideas split).idea x
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := x
  a3 := by
    rintro y rfl bad
    exact (bad (by rw [(ideas split).faithful])).elim
  focus := by
    intro z eq
    change z+10 = x+10 at eq
    omega
  absent := by
    refine ⟨false,?_⟩
    rintro (zero|bad)
    · unfold candidates at ok
      omega
    · exact Bool.false_ne_true bad
  object := obj
  includes := member
  view _ w := w

theorem registered {split x ok obj member} :
    Registration (watch split x ok obj member) (account split) (occurs split) where
  dated := by
    intro y e _ hit w
    have positive : e ≠ 0 := by
      rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega
    change (e+10 = 0 ∨ w = true) ↔ (e = 0 ∨ w = true)
    simp [positive]
  active := by
    intro y e _ hit
    refine ⟨fun z => (world split).cause z e ∧ z ≠ e,fun _ => Iff.rfl,
      ⟨Or.inr hit,?_⟩,fun _ _ => rfl⟩
    rcases hit with ⟨(eq|eq),yes⟩|⟨eq,_,yes⟩ <;> omega
  stable := fun _ _ _ _ _ _ _ same => Eq.symm same

/-- The relevant paths are nonempty. The order of ideas in this
frame maps back to cause, and nothing follows from 3. -/
theorem onlyThree {split : Bool} {x e : Nat} (origin : x = 2 ∨ (x = 4 ∧ split = false))
    (hit : contributes (ideas split) true x e) : e = 3 := by
  have path : Path (world split).cause x e := by
    simpa only [(ideas split).faithful] using
      (map_path (ideas split).object _ (world split).cause (fun _ _ edge => edge) hit.2.2)
  have initial (y) (cause : (world split).cause x y) : y = 3 := by
    rcases cause with zero | ⟨_,eq⟩ | ⟨four,on,_⟩
    · rcases origin with eq | ⟨eq,_⟩ <;> omega
    · exact eq
    · rcases origin with two | ⟨_,off⟩
      · omega
      · exact (Bool.false_ne_true (off.symm.trans on)).elim
  have dead (y) (edge : (world split).cause 3 y) : False := by
    rcases edge with bad | ⟨(bad|bad),_⟩ | ⟨bad,_⟩ <;> omega
  cases path with
  | edge cause => exact initial _ cause
  | step first later =>
    rw [initial _ first] at later
    cases later with
    | edge edge | step edge _ => exact (dead _ edge).elim

theorem a5 {split x ok obj member}
    (allowed : ∀ y, obj y → y = 2 ∨ (y = 4 ∧ split = false)) :
    OtherObjects.A5 (ideas split) (watch split x ok obj member).sees := by
  rintro e _ ⟨⟨y,member,hit⟩,_⟩
  rw [(ideas split).faithful] at hit
  rw [onlyThree (allowed y member) hit]
  exact Or.inl rfl

def observing := watch true 2 (Or.inl rfl) (· = 2) rfl

/-- II.13 with the overlapping probe. 4 remains eligible and
contributes to 3, yet also has the distinctive output 5. -/
theorem identified :
    (∀ x, observing.object x ↔ x = 2) ∧ observing.subject = 2 ∧
    (ideas true).aspect 2 = (ideas true).extension ∧
    (world true).holds observing.now 2 ∧ ¬ Substance (world true) 2 ∧
    (∃ s, ModeOf (world true) 2 s) := by
  have felt : ∃ e, occurs true 2 e ∧ observing.sees ((ideas true).idea e) := by
    have hit : occurs true 2 3 := Or.inl ⟨Or.inl rfl,rfl⟩
    exact ⟨3,hit,II.p12 observing (foundation _) registered 2 rfl 3 hit⟩
  apply II.byResponseProfiles observing (foundation _) registered (production true)
    (localTest _) (reads _) (fun _ eq => Or.inl eq) (realized _ _) 2 rfl felt
    (fun no => (no rfl).elim) (a5 (fun _ eq => Or.inl eq)) (additive _) (channels _)
  rintro x (rfl|rfl) _ included
  · rfl
  · rcases included 3 (Or.inr ⟨rfl,rfl,rfl⟩) with no | ⟨bad,_⟩
    · exact ((by decide : 3 ≠ 1) no).elim
    · exact ((by decide : 2 ≠ 4) bad).elim

def correlated := watch false 4 (Or.inr rfl) (· = 4) rfl

/-- The observer of 4 feels the very same event 3 that occurs in
body 2. At fixed information there is no state removing the idea
of that affection, even though 2 is absent from the object set. -/
theorem feltWithoutMembership :
    Registration correlated (account false) (occurs false) ∧
    OtherObjects.A5 (ideas false) correlated.sees ∧
    ¬ correlated.object 2 ∧ occurs false 2 3 ∧
    correlated.sees ((ideas false).idea 3) ∧
    ¬ (¬ correlated.object 2 → ∀ e, occurs false 2 e →
      ∃ v, correlated.view ((ideas false).idea correlated.subject) correlated.now =
        correlated.view ((ideas false).idea correlated.subject) v ∧
          ¬ (world false).holds v ((ideas false).idea e)) := by
  have hit : occurs false 2 3 := Or.inl ⟨Or.inl rfl,rfl⟩
  have outside : ¬ correlated.object 2 := (by decide : 2 ≠ 4)
  have seen := II.p12 correlated (foundation _) registered 4 rfl 3 (Or.inl ⟨Or.inr rfl,rfl⟩)
  exact ⟨registered,a5 (fun _ eq => Or.inr ⟨eq,rfl⟩),outside,hit,seen,
    fun vary => outside (feltBody correlated ⟨3,hit,seen⟩ vary)⟩

def plural := watch false 2 (Or.inl rfl) candidates (Or.inl rfl)

/-- Hold the actual body fixed and admit both objects. Registration,
sensation, II.A5 and the variation conditional all hold. The failed
power comparison for these same candidates is in indistinguishable. -/
theorem bothAdmitted :
    Registration plural (account false) (occurs false) ∧
    OtherObjects.A5 (ideas false) plural.sees ∧
    Perceives (ideas false) plural.object (occurs false) plural.sees ∧
    (∃ e, occurs false 2 e ∧ plural.sees ((ideas false).idea e)) ∧
    (¬ plural.object 2 → ∀ e, occurs false 2 e →
      ∃ v, plural.view ((ideas false).idea plural.subject) plural.now =
        plural.view ((ideas false).idea plural.subject) v ∧
          ¬ (world false).holds v ((ideas false).idea e)) ∧
    plural.object 2 ∧ plural.object 4 ∧ ¬ (∀ x, plural.object x ↔ x = 2) := by
  have perceived := II.p12 plural (foundation _) registered
  have hit : occurs false 2 3 := Or.inl ⟨Or.inl rfl,rfl⟩
  have member : plural.object 2 := Or.inl rfl
  have other : plural.object 4 := Or.inr rfl
  exact ⟨registered,a5 (fun _ h => h.imp_right fun eq => ⟨eq,rfl⟩),perceived,
    ⟨3,hit,perceived 2 member 3 hit⟩,fun absent => (absent member).elim,
    member,other,fun unique => (by decide : 4 ≠ 2) ((unique 4).mp other)⟩

end Ethica.Proofs.II.BodyIdentificationTests
