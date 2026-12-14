import Ethica.Proofs.CompositeMindTests

namespace Ethica.Proofs.II.Unaccounted

open I PartII IdeaParts IdeaPartTests

/-- Keep the entire physical example. Give the whole one further
conceptual requirement, 4, which is neither a cause of 2 nor a
requirement of anything that goes into 2. -/
def more : Frame Nat Nat Bool := { world with
  needs := fun y x => world.needs y x ∨ (y = 2 ∧ x = 4) }

def names : Ideas more :=
  ⟨ideas.thought,ideas.extension,ideas.distinct,ideas.idea,ideas.object,
    ideas.faithful,ideas.aspect,ideas.thinking⟩

def rules : CausalAccount more :=
  ⟨account.rule,account.exerts,account.produces,account.external,account.present,
    account.covers,account.sufficient⟩

def model : Assembly rules 2 parts where
  many := assembly.many
  distinct := assembly.distinct
  background := assembly.background
  separate := assembly.separate
  joint := assembly.joint
  needed := assembly.needed
  level := assembly.level
  ordered := by
    rintro x y (need|⟨rfl,rfl⟩)
    · exact assembly.ordered x y need
    · exact (by decide : level 4 ≤ level 2)
  lower := assembly.lower

theorem cognition : I.A4 more := fun _ _ edge => Or.inl edge

theorem lost :
    I.A4 more ∧ Agreement names 2 parts ∧
    (∀ j, Strict names (names.idea (parts j)) (names.idea 2)) ∧
    (∀ j, ¬ explains rules names (names.idea 2) (fun y => y ≠ names.idea (parts j))) ∧
    Path (IdeaOrder more names) (names.idea 4) (names.idea 2) ∧
    ¬ accounts names 2 parts (fun _ => True) 4 ∧
    ¬ atWhole more 2 := by
  have hidden : Path (IdeaOrder more names) (names.idea 4) (names.idea 2) :=
    .edge (Or.inr ⟨rfl,rfl⟩)
  have low (x) (h : x = 0 ∨ x = 6 ∨ x = 7) : ¬ supplies names x 4 := by
    rintro (eq|path)
    · omega
    have uses : Involves more x 4 := by
      simpa only [names.faithful] using ideaInvolves names path _ (.self _)
    have avoid {y z} (p : Involves more y z) :
        (y = 0 ∨ y = 6 ∨ y = 7 ∨ y = 1 ∨ y = 8 ∨ y = 9) → z ≠ 4 := by
      induction p with
      | self => omega
      | via need _ ih =>
        simp only [more,world,extra,OtherObjectTests.occurs] at need
        intro yes
        apply ih
        omega
    exact avoid uses (by omega) rfl
  have no : ¬ accounts names 2 parts (fun _ => True) 4 := by
    rintro (⟨x,⟨edge,_⟩,prior⟩|⟨j,_,prior⟩)
    · simp only [more,world,extra,OtherObjectTests.occurs] at edge
      exact low x (by omega) prior
    · exact low _ (by cases j <;> simp [parts]) prior
  exact ⟨cognition,⟨agreement.1,agreement.2⟩,model.strict cognition names,
    indispensable model.toFormation names,hidden,no,fun analysis =>
      no ((byFinalStep cognition names model analysis _).mp hidden)⟩

/-- Move that one unexplained requirement down to component 6.
It now belongs to the conceptual contribution of a component.
Reconstructing the whole works even though recovering all causal
paths in the ancestry of 2 fails. -/
def below : Frame Nat Nat Bool := { world with
  needs := fun y x => world.needs y x ∨ (y = 6 ∧ x = 4) }

def lowerIdeas : Ideas below :=
  ⟨ideas.thought,ideas.extension,ideas.distinct,ideas.idea,ideas.object,
    ideas.faithful,ideas.aspect,ideas.thinking⟩

def lowerRules : CausalAccount below :=
  ⟨account.rule,account.exerts,account.produces,account.external,account.present,
    account.covers,account.sufficient⟩

def lowerAssembly : Assembly lowerRules 2 parts where
  many := assembly.many
  distinct := assembly.distinct
  background := assembly.background
  separate := assembly.separate
  joint := assembly.joint
  needed := assembly.needed
  level := assembly.level
  ordered := by
    rintro x y (need|⟨rfl,rfl⟩)
    · exact assembly.ordered x y need
    · exact (by decide : level 4 ≤ level 6)
  lower := assembly.lower

theorem localEnough :
    atWhole below 2 ∧ ¬ FiniteAnalysis below (· = 2) ∧
    Path (IdeaOrder below lowerIdeas) (lowerIdeas.idea 4) (lowerIdeas.idea 2) ∧
    ∀ z, Path (IdeaOrder below lowerIdeas) (lowerIdeas.idea z) (lowerIdeas.idea 2) ↔
      accounts lowerIdeas 2 parts (fun _ => True) z := by
  have a4 : I.A4 below := fun _ _ edge => Or.inl edge
  have last : below.cause 6 2 := Or.inr (Or.inl ⟨Or.inl rfl,rfl⟩)
  have head : atWhole below 2 :=
    localCost.mpr (fun _ need => .edge (need.resolve_right fun h => (by decide : 2 ≠ 6) h.1))
  refine ⟨head,?_,.step (middle := lowerIdeas.idea 6) (Or.inr ⟨rfl,rfl⟩)
    (.edge (Or.inl last)),byFinalStep a4 lowerIdeas lowerAssembly head⟩
  intro all
  have link : Path below.cause 4 6 := analysisCost.mp all 2 rfl 6
    (.via (a4 _ _ last) (.self _)) 4 (Or.inr ⟨rfl,rfl⟩)
  have back : Path world.cause 4 2 := joinPath (R := world.cause) link (.edge last)
  exact unrelated.2.2.2.2.2.2 (II.p7Forward foundation.cognition ideas back)

end Ethica.Proofs.II.Unaccounted
