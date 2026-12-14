import Ethica.Proofs.CommonAptitude
import Ethica.Proofs.CommonFeaturesTests
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.II.CommonAptitudeTests

open III CommonFeatures CommonAptitude
open CommonFeaturesTests (orSeparates)

section Settings
open DispositionTests ImageTrials

def liveRange (w : Option Trial) := w ≠ none

def bit (k : Bool) (w : Option Trial) (_ : Nat) :=
  if k then (w.getD (false,false)).2 else (w.getD (false,false)).1

/-- Either setting can be asked about the same event. Obtain the
joint inputs from the physical response profile. -/
def sample (k : Bool) (n : Nat) : Occasion d account 3 Bool where
  n := n
  x := 1
  e := if n = 0 then 6 else 9
  hit := by
    have event := (eventIff n _).mpr rfl
    have pr := (profileIff (setting n) 3 _).mpr
      (event.resolve_left (fun bad => (by decide : (3 : Nat) ≠ 1) bad.1))
    exact ⟨event,by decide,pr.2.2⟩
  part := Eq
  group _ x := ideas.aspect x = ideas.extension
  feature := bit k
  common := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  membership _ _ := ⟨rfl,rfl⟩

/-- The low bit distinguishes the external setting. The next bit
distinguishes the stimulus. These are marks of the physical output. -/
theorem marked (k : Bool) (n : Nat) : (sample k n).marked := by
  let e := (sample k n).e
  have lo : 6 ≤ e := by simp [e,sample]; split <;> decide
  have hi : e ≤ 9 := by simp [e,sample]; split <;> decide
  let law : Response account 3 1 e Eq (bit k) Bool :=
    { left := 3
      right := 1
      first := .inl rfl
      second := .inl rfl
      mix := fun a b => a || b
      mark := fun z => if k then decide (z % 2 = 1) else decide (8 ≤ z)
      law := by
        rintro w ⟨req,rule,_,_,active⟩
        have live := account.sufficient e req rule w active
        obtain ⟨⟨b,c⟩,rfl,here⟩ := live.resolve_left (by omega)
        have small := Nat.mod_eq_of_lt (show e < 20 by omega)
        cases b <;> cases c <;> cases k <;>
          simp [bit,state,internal,output,small] at here ⊢ <;> omega }
  exact ⟨Bool,law,orSeparates⟩

abbrev stimulus := sample false 0
abbrev environment := sample true 0
abbrev again := sample false 1
abbrev base := (· = stimulus)
abbrev extra := fun c => c = stimulus ∨ c = environment
abbrev twice := fun c => c = stimulus ∨ c = again
abbrev replaced := fun c => c = environment ∨ c = sample true 1

theorem distinguish : stimulus.ask liveRange ≠ environment.ask liveRange := by
  intro eq
  have same : stimulus.ask liveRange (some (false,false)) (some (false,true)) :=
    ⟨by simp [liveRange],by simp [liveRange],rfl⟩
  rw [eq] at same
  exact Bool.false_ne_true same.2.2

theorem complete {pool : Occasion d account 3 Bool → Prop}
    (all : ∀ c, pool c → c.marked) : apt liveRange pool = shared liveRange pool := by
  apply atBody liveRange pool ground rfl rfl reg
  rintro _ ⟨c,here,rfl⟩
  exact ⟨c,here,rfl,all c here⟩

theorem initial : Capacity (apt liveRange base) 1 := by
  rw [complete (pool := base) (by rintro _ rfl; exact marked _ _)]
  apply CapacityTests.single (stimulus.ask liveRange) ⟨stimulus,rfl,rfl⟩
  rintro _ ⟨_,rfl,rfl⟩
  rfl

/-- One event admits two distinct adequate questions. -/
theorem additional : stimulus.e = environment.e ∧
    moreWays (apt liveRange base) (apt liveRange extra) := by
  refine ⟨rfl,gain liveRange initial ?_ ⟨environment.ask liveRange,
    ⟨environment,.inr rfl,rfl⟩,?_⟩ ?_⟩
  · rintro q ⟨c,here,eq,_⟩
    exact ⟨c,.inl here,eq⟩
  · rintro ⟨_,rfl,eq,_⟩
    exact distinguish eq
  · apply complete
    rintro _ (rfl|rfl) <;> exact marked _ _

/-- II.14 allows two distinct bodily ideas here, while both
exposures carry the same selected question. -/
theorem duplicated : Fits d.able 2 ∧ apt liveRange twice = apt liveRange base := by
  have inj : Function.Injective (fun j : Fin 2 => (sample false j.val).e) := by
    intro a b eq
    simp only [sample] at eq
    split at eq <;> split at eq <;> omega
  refine ⟨distinctEvents ground reg (fun j : Fin 2 => sample false j.val) inj,?_⟩
  rw [complete (pool := twice) (by rintro _ (rfl|rfl) <;> exact marked _ _),
    complete (pool := base) (by rintro _ rfl; exact marked _ _)]
  funext q
  apply propext
  constructor
  · rintro q'
    obtain ⟨_,rfl|rfl,eq⟩ := q' <;> exact ⟨stimulus,rfl,eq⟩
  · rintro ⟨c,here,eq⟩
    exact ⟨c,.inl here,eq⟩

/-- A fresh adequately accessible question and two exposures fail
to increase aptitude if they replace the previous opportunity. -/
theorem lost :
    (∃ q, apt liveRange replaced q ∧ ¬ apt liveRange base q) ∧
    (∃ q, apt liveRange base q ∧ ¬ apt liveRange replaced q) ∧
    ¬ moreWays (apt liveRange base) (apt liveRange replaced) := by
  have size : Capacity (apt liveRange replaced) 1 := by
    rw [complete (pool := replaced) (by rintro _ (rfl|rfl) <;> exact marked _ _)]
    apply CapacityTests.single (environment.ask liveRange) ⟨environment,.inl rfl,rfl⟩
    rintro _ ⟨_,rfl|rfl,rfl⟩ <;> rfl
  refine ⟨?_,?_,?_⟩
  · rw [complete (pool := replaced) (by rintro _ (rfl|rfl) <;> exact marked _ _)]
    refine ⟨_,⟨environment,.inl rfl,rfl⟩,?_⟩
    rintro ⟨_,rfl,eq,_⟩
    exact distinguish eq
  · rw [complete (pool := base) (by rintro _ rfl; exact marked _ _)]
    refine ⟨_,⟨stimulus,rfl,rfl⟩,?_⟩
    rintro ⟨_,rfl|rfl,eq,_⟩ <;> exact distinguish eq.symm
  · rintro ⟨k,yes,no⟩
    have := size.2 k yes
    cases k with
    | zero => exact no ⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩
    | succ k =>
      obtain rfl : k = 0 := by omega
      exact no initial.1

end Settings

section Coarse
open PartKnowledgeTests ResponseProfileTests
open CommonFeaturesTests (visible latent part imprint hiddenCommon allBodies)

def current : Occasion d account 2 Bool where
  n := 0
  x := 4
  e := 3
  hit := hit
  part := part
  group := allBodies
  feature := visible
  common := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  membership _ _ := ⟨rfl,rfl⟩

def concealed : Occasion d account 2 Bool :=
  { current with feature := latent, common := hiddenCommon.1 }

def histories (_ : W) := True

theorem registeredTransfer :
    apt histories (· = current) = shared histories (· = current) := by
  apply transfer histories _ ground production (evidence false) reg
  rintro _ ⟨_,rfl,rfl⟩
  exact ⟨current,rfl,rfl,Bool,imprint,orSeparates⟩

/-- Even with actual commonality and the same jointly produced
affection, a second question without a usable mark can be missed. -/
theorem noMark :
    shared histories (· = concealed) (concealed.ask histories) ∧
    ¬ apt histories (· = concealed) (concealed.ask histories) ∧
    ¬ coverage histories (· = concealed) := by
  have offered : shared histories (· = concealed) (concealed.ask histories) :=
    ⟨concealed,rfl,rfl⟩
  have missing : ¬ apt histories (· = concealed) (concealed.ask histories) := by
    rintro ⟨_,rfl,_,_,known⟩
    exact hiddenCommon.2.2.2.2 known
  exact ⟨offered,missing,fun enough => missing (by
    rw [transfer histories _ ground production (evidence false) reg enough]
    exact offered)⟩

def both (c : Occasion d account 2 Bool) := c = current ∨ c = concealed

/-- Keeping the old encounter and adding a distinct shared question
is insufficient in the absence of coverage. The new question
distinguishes two live worlds the observer still confuses. -/
theorem missedIncrease :
    moreWays (shared histories (· = current)) (shared histories both) ∧
    apt histories both = apt histories (· = current) := by
  have apart : current.ask histories ≠ concealed.ask histories := by
    intro eq
    have same : current.ask histories (true,true) (true,false) := ⟨trivial,trivial,rfl⟩
    rw [eq] at same
    exact Bool.false_ne_true same.2.2.symm
  have old : Capacity (shared histories (· = current)) 1 := by
    apply CapacityTests.single (current.ask histories) ⟨current,rfl,rfl⟩
    rintro _ ⟨_,rfl,rfl⟩
    rfl
  constructor
  · let family (j : Fin 2) := if j = 0 then current.ask histories else concealed.ask histories
    refine ⟨2,⟨family,?_,?_⟩,fun larger => (by decide : ¬ 2 ≤ 1) (old.2 2 larger)⟩
    · intro j
      unfold family
      split
      · exact ⟨current,.inl rfl,rfl⟩
      · exact ⟨concealed,.inr rfl,rfl⟩
    · intro a b eq
      unfold family at eq
      split at eq <;> split at eq
      · omega
      · exact (apart eq).elim
      · exact (apart eq.symm).elim
      · omega
  · funext q
    apply propext
    constructor
    · rintro ⟨c,left|rfl,eq,seen,clear⟩
      · exact ⟨c,left,eq,seen,clear⟩
      · exact (hiddenCommon.2.2.2.2 clear).elim
    · rintro ⟨c,here,eq,rest⟩
      exact ⟨c,.inl here,eq,rest⟩

end Coarse

end Ethica.Proofs.II.CommonAptitudeTests
