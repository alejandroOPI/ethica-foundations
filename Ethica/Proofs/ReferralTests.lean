import Ethica.Proofs.Referral
import Ethica.Proofs.PrivationTests

namespace Ethica.Proofs.II.ReferralTests

open I PartII Referral Tests PrivationTests

def names (y x : Nat) := y = sight.idea x

theorem analysis : FiniteAnalysis (world higher) (fun _ => True) :=
  fullAnalysis.mpr (explains higher)

theorem accounts : Accounts sight names :=
  canonical (soundWorld higher) analysis sight

/-- First obstruction. Take the idea of 1 as a proposed account
of 2. Every cause of 2 is a cause of 1. But 2 precedes 1 without
preceding itself. This remains so with full II.7 and no twins. -/
theorem onlyForward :
    Ground (world higher) ∧ DistinctPasts (world higher) ∧
    (∀ x y, Path (world higher).cause x y ↔
      Path (IdeaOrder (world higher) sight) (sight.idea x) (sight.idea y)) ∧
    sight.aspect 6 = sight.thought ∧ Referral.Covers sight 6 2 ∧
    objective sight 6 2 ∧ ¬ formal (world higher) 2 2 ∧
    ¬ Agreement sight 6 2 ∧ ¬ Minimal sight 6 2 ∧ sight.object 6 ≠ 2 := by
  have order (x y) := byAnalysis (soundWorld higher).cognition sight analysis x y trivial
  have cover : Referral.Covers sight 6 2 := by
    intro z prior
    apply (order z 1).mp
    have source := past.mp prior
    apply past.mpr
    omega
  have extra : objective sight 6 2 :=
    (order 2 1).mp (past.mpr (Or.inr ⟨by decide,by decide⟩))
  have no : ¬ formal (world higher) 2 2 := fun p => by have := past.mp p; omega
  have gap : ¬ Agreement sight 6 2 :=
    fun eq => no ((agreementIff.mp eq 2).mp extra)
  exact ⟨soundWorld _,noTwins,order,sight.thinking 1,cover,extra,no,gap,
    fun least => gap ((minimalIff (soundWorld _) analysis trivial).mp ⟨cover,least⟩),
    by decide⟩

/-- A nonempty verdict respecting the literal direction of I.A6.
It withholds truth from the agreeing idea of 1. -/
def restricted (y x : Nat) := Agreement sight y x ∧ x = 0

theorem onlyNecessity :
    Accounts sight names ∧ A6 sight restricted ∧
    restricted 3 0 ∧ names 6 1 ∧ Agreement sight 6 1 ∧ sight.object 6 = 1 ∧
    ¬ restricted 6 1 ∧ ¬ Sufficient sight names restricted := by
  have fits (x) : Agreement sight (sight.idea x) x :=
    agreementIff.mpr (fun z => (byAnalysis (soundWorld higher).cognition sight analysis z x trivial).symm)
  have no : ¬ restricted 6 1 := fun hit => Nat.one_ne_zero hit.2
  exact ⟨accounts,fun _ _ hit => hit.1,⟨fits 0,rfl⟩,rfl,fits 1,rfl,no,
    fun all => no (all 6 1 rfl (fits 1))⟩

/-- A different choice of truth predicate, phrased in terms of
decoding. It agrees with the criterion in this particular model. -/
def correct (y x : Nat) := sight.object y = x

theorem criterion : A6 sight correct ∧ Sufficient sight names correct := by
  constructor
  · rintro y x (rfl : sight.object y = x)
    exact agreementIff.mpr (decodedPast sight (soundWorld higher) analysis y trivial)
  · exact fun y _ _ same => identifies (soundWorld higher) same
      ((explains higher).onTargets (· = sight.object y)) noTwins

/-- The positive mode is the very image in the mistaken distance
judgment. The image's own object is the affection 2. The idea of
the contributing body 4 also occurs in the full account of 2. -/
theorem retained :
    sun.mistaken unaided image false close false ∧
    sun.idea false false = 9 ∧ sun.about false false = 2 ∧
    Positive sight 9 2 ∧ Positive sight 15 2 ∧
    (∃ g, Root (world higher) g ∧ (world higher).inside 9 g ∧
      Agreement sight 9 2 ∧ correct 9 2 ∧ Exhibits sight 9 15) ∧
    ¬ ForcesError sight names correct 9 2 ∧ ¬ ForcesError sight names correct 15 2 := by
  have imageMode : Positive sight 9 2 :=
    ⟨sight.thinking 2,fun s => (by decide : 9 ≠ 0) (sole higher s),Or.inl rfl⟩
  have bodyMode : Positive sight 15 2 :=
    ⟨sight.thinking 4,fun s => (by decide : 15 ≠ 0) (sole higher s),
      Or.inr (past.mpr (Or.inr ⟨by decide,by decide⟩))⟩
  obtain ⟨g,rt,all⟩ := trueInGod (soundWorld higher) accounts criterion.2
  obtain ⟨inside,_,same,right⟩ := all 9 2 rfl
  have cannot := noPositiveError (soundWorld higher) accounts criterion.2
  exact ⟨error,rfl,rfl,imageMode,bodyMode,
    ⟨g,rt,inside,same,right,Referral.transfer (soundWorld _) accounts (show names 9 2 from rfl) same bodyMode⟩,
    fun forces => cannot ⟨9,2,imageMode,⟨9,rfl⟩,forces⟩,
    fun forces => cannot ⟨15,2,bodyMode,⟨9,rfl⟩,forces⟩⟩

/-- Mere existence as a thought in God does not make this mode
a feature of the full account of 2. Counting any thought would
allow a vacuous claim that the feature forces error. -/
theorem noTransfer :
    (∃ g, Root (world higher) g ∧ (world higher).inside 6 g ∧
      (world higher).needs 6 g) ∧
    sight.aspect 6 = sight.thought ∧ ¬ Substance (world higher) 6 ∧
    targets names 2 ∧ ¬ Exhibits sight 9 6 ∧ ForcesError sight names correct 6 2 := by
  have no : ¬ Exhibits sight 9 6 := by
    have extra := onlyForward.2.2.2.2.2.1
    have absent := onlyForward.2.2.2.2.2.2.1
    have reject : ¬ objective sight 9 2 :=
      fun p => absent ((byAnalysis (soundWorld higher).cognition sight analysis 2 2 trivial).mpr p)
    rintro (eq|path)
    · exact reject (Eq.mpr (congrFun eq 2) extra)
    · exact reject (joinPath extra path)
  obtain ⟨g,rooted⟩ := root (soundWorld higher)
  have mode : ¬ Substance (world higher) 6 := fun s => (by decide : 6 ≠ 0) (sole higher s)
  have need := (rooted.2 6).2.1.resolve_left (fun eq => mode (eq.symm ▸ rooted.1.1.1))
  refine ⟨⟨g,rooted,(rooted.2 6).1,need⟩,sight.thinking 1,mode,⟨9,rfl⟩,no,?_⟩
  rintro _ _ _ _ _ (rfl : _ = sight.idea 2) _ shown
  exact (no shown).elim

/-- Mode 8 is a thought with no canonical name of that form.
The true idea 6 still exhibits its objective content, even though
that content was absent from the account of 2 above. -/
theorem unnamed :
    (¬ ∃ x, sight.idea x = 8) ∧
    ∃ g, Root (world higher) g ∧ (world higher).inside 8 g ∧
      (world higher).needs 8 g ∧ Exhibits sight 6 8 ∧ correct 6 1 ∧
      ¬ ∀ x, ForcesError sight names correct 8 x := by
  refine ⟨?_,Referral.everyMode (soundWorld higher) sight analysis criterion.2 8 rfl
    (fun sub => (by decide : 8 ≠ 0) (sole higher sub))⟩
  rintro ⟨x,eq⟩
  change 3*x+3 = 8 at eq
  omega

end Ethica.Proofs.II.ReferralTests
