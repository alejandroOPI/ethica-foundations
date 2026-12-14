import Ethica.Proofs.IdeaParts
import Ethica.Proofs.OtherObjectTests

namespace Ethica.Proofs.II.IdeaPartTests

open I IdeaParts

/-- Add the formation of body 2 to the perception example. Each of
its internal contributors is itself composed. The two share input 8. -/
def extra (x y : Nat) :=
  ((x = 6 ∨ x = 7) ∧ y = 2) ∨ ((x = 1 ∨ x = 8) ∧ y = 6) ∨ ((x = 8 ∨ x = 9) ∧ y = 7)

def world : Frame Nat Nat Bool :=
  { OtherObjectTests.world true with
    cause := fun x y => (x = 0 ∨ OtherObjectTests.occurs true x y) ∨ extra x y
    needs := fun y x => (x = 0 ∨ OtherObjectTests.occurs true x y) ∨ extra x y }

theorem source : Substance world 0 := by
  refine ⟨Or.inl rfl,fun x need => ?_⟩
  simp [world,extra,OtherObjectTests.occurs] at need
  exact need

theorem onlyRoot {x} (s : Substance world x) : x = 0 :=
  (s.2 0 (Or.inl (Or.inl rfl))).symm

theorem foundation : Ground world where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ source)
    · exact Or.inr ⟨0,source,eq,Or.inr rfl,Or.inl (Or.inl rfl)⟩
  cognition := fun _ _ edge => edge
  existing := ⟨true,1,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨(sourceAccount _ 0 (fun w _ => w = true)
    (fun _ => Or.inl (Or.inl rfl)) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨0,source,Or.inl rfl,Or.inl rfl⟩
  endowed := fun _ sub => ⟨0,Or.inl (onlyRoot sub)⟩

def production : Production world where
  express := (OtherObjectTests.production true).express
  articulate := fun _ _ _ _ => ⟨1,Or.inl rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (Or.inl (onlyRoot sub))

def ideas : Ideas world where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+10
  object y := y-10
  faithful := by intro x; omega
  aspect := (OtherObjectTests.ideas true).aspect
  thinking := (OtherObjectTests.ideas true).thinking

def account : CausalAccount world where
  rule e req := ∀ x, req x ↔ world.cause x e ∧ x ≠ e
  exerts w _ _ := w = true
  produces _ _ rule _ member := ((rule _).mp member).1
  external _ _ rule _ member := ((rule _).mp member).2
  present _ _ _ on := Or.inr on
  covers := by
    intro w e here
    refine ⟨fun x => world.cause x e ∧ x ≠ e,fun _ => Iff.rfl,?_⟩
    intro x active
    rcases here with rfl | yes
    · exact (active.2 (source.2 x active.1)).elim
    · exact yes
  sufficient := by
    intro e req rule w active
    by_cases zero : e = 0
    · exact Or.inl zero
    · exact Or.inr (active 0 ((rule 0).mpr ⟨Or.inl (Or.inl rfl),Ne.symm zero⟩))

def parts (b : Bool) := if b then 7 else 6

theorem agreement : Agreement ideas 2 parts := by
  have same {x : Nat} (ne : x ≠ 0) : IdeaEvents.agrees ideas x := by
    intro w
    change x+10 = 0 ∨ w = true ↔ x = 0 ∨ w = true
    simp [ne]
  exact ⟨same (by decide),fun b => same (by cases b <;> decide)⟩

def level (x : Nat) :=
  if x = 3 then 4 else if x = 2 then 3 else if x = 6 ∨ x = 7 then 2
  else if x = 0 then 0 else 1

private theorem ordered (x y) (need : world.needs y x) : level x ≤ level y := by
  unfold level
  simp only [world,extra,OtherObjectTests.occurs,OtherObjectTests.candidates] at need
  repeat first | omega | split

private def make (b : Nat) (xs : Bool → Nat)
    (joint : account.rule b (fun x => x = 0 ∨ ∃ j, xs j = x))
    (low : ∀ j, level (xs j) < level b)
    (ne : ∀ j, xs j ≠ 0) (apart : xs false ≠ xs true) :
    Assembly account b xs where
  many := ⟨false,true,Bool.false_ne_true⟩
  distinct := by
    intro j k eq
    cases j <;> cases k
    · rfl
    · exact (apart eq).elim
    · exact (apart eq.symm).elim
    · rfl
  background := (· = 0)
  separate := ne
  joint := joint
  needed req rule j := (rule _).mpr ((joint _).mp (Or.inr ⟨j,rfl⟩))
  level := level
  ordered := ordered
  lower := low

def assembly : Assembly account 2 parts := by
  refine make _ _ ?_ (by intro j; cases j <;> decide) (by intro j; cases j <;> decide) (by decide)
  intro x
  simp [parts,world,OtherObjectTests.occurs,extra]
  omega

def children (j k : Bool) : Nat :=
  if j then (if k then 9 else 8) else (if k then 8 else 1)

def childBuild (j : Bool) : Assembly account (parts j) (children j) := by
  refine make _ _ ?_ (by intro k; cases j <;> cases k <;> decide)
    (by intro k; cases j <;> cases k <;> decide) (by cases j <;> decide)
  intro x
  cases j <;> simp [parts,children,world,OtherObjectTests.occurs,extra] <;> omega

theorem layers :
    Composite production ideas true (ideas.idea 2) parts ∧
    ∀ j, Composite production ideas true (ideas.idea (parts j)) (children j) ∧
      ∀ k, Strict ideas (ideas.idea (children j k)) (ideas.idea 2) := by
  apply nested foundation production ideas assembly (Or.inr rfl) agreement childBuild
  intro j k w
  change children j k + 10 = 0 ∨ w = true ↔ children j k = 0 ∨ w = true
  cases j <;> cases k <;> simp [children]

/-- External background can itself be a strict conceptual contributor.
Mere strictness need not distinguish internal parts. -/
theorem background :
    assembly.background 0 ∧ (∀ j, parts j ≠ 0) ∧ Strict ideas (ideas.idea 0) (ideas.idea 2) := by
  have cause : PartII.Path world.cause 0 2 := .edge (Or.inl (Or.inl rfl))
  exact ⟨rfl,assembly.separate,(strictIff foundation.cognition ideas cause).mpr
    fun back => (by decide : 2 ≠ 0) (involvesSelf _ source back)⟩

/-- Both 2 and 4 contribute to 3 and coexist with their ideas.
Merely declaring 4 a part of 2 cannot make its idea a constituent. -/
theorem unrelated :
    world.holds true 4 ∧ world.holds true 2 ∧ world.holds true (ideas.idea 4) ∧
    world.holds true (ideas.idea 2) ∧ world.cause 4 3 ∧ world.cause 2 3 ∧
    ¬ PartII.Path (IdeaOrder world ideas) (ideas.idea 4) (ideas.idea 2) := by
  have avoid {x y} (p : Involves world x y) :
      x ≠ 3 → x ≠ 4 → x ≠ 5 → y ≠ 4 := by
    induction p with
    | self => exact fun _ h _ => h
    | via step _ ih =>
      simp only [world,extra,OtherObjectTests.occurs,OtherObjectTests.candidates] at step
      intro a b c
      apply ih <;> omega
  refine ⟨Or.inr rfl,Or.inr rfl,Or.inr rfl,Or.inr rfl,
    Or.inl (Or.inr (Or.inl ⟨Or.inr rfl,rfl⟩)),
    Or.inl (Or.inr (Or.inl ⟨Or.inl rfl,rfl⟩)),?_⟩
  intro path
  have use : Involves world 2 4 := by
    simpa only [ideas.faithful] using ideaInvolves ideas path _ (.self _)
  exact avoid use (by decide) (by decide) (by decide) rfl

/-- With every input switching together the background alone
predicts occurrence, though omitting either component destroys
the display of a complete rule. -/
theorem correlated :
    predicts assembly ideas (fun _ => False) ∧ ¬ variesAlone assembly ∧
    ∀ j, ¬ explains account ideas (ideas.idea 2) (fun y => y ≠ ideas.idea (parts j)) := by
  have empty : predicts assembly ideas (fun _ => False) :=
    fun _ ext _ => Or.inr (ext 0 rfl)
  exact ⟨empty,fun independent =>
    ((predictionIff assembly ideas agreement.1).mpr independent _).mp empty false,
    indispensable assembly.toFormation ideas⟩

/-- Distinct things may still involve one another. A causal step
alone then fails to give proper conceptual containment. -/
theorem cycle (i : Ideas Witness.frame) :
    Witness.frame.cause 1 2 ∧ PartII.Path (IdeaOrder Witness.frame i) (i.idea 1) (i.idea 2) ∧
    ¬ Strict i (i.idea 1) (i.idea 2) := by
  have cause : Witness.frame.cause 1 2 := Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩
  exact ⟨cause,II.p7Forward Witness.ground.cognition i (.edge cause),
    fun strict => (strictIff Witness.ground.cognition i (.edge cause)).mp strict
      (.via (Or.inr (by decide)) (.self _))⟩

/-- Two independent contributions. The sources exist throughout.
Only body 2 and its idea 12 require both switches to be on. -/
def paired : Frame Nat Nat (Bool × Bool) where
  inside := world.inside
  needs := world.needs
  cause := world.cause
  common := world.common
  has := world.has
  limitedBy := world.limitedBy
  holds w x := (x ≠ 2 ∧ x ≠ 12) ∨ (w.1 = true ∧ w.2 = true)

def pairIdeas : Ideas paired where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := ideas.idea
  object := ideas.object
  faithful := ideas.faithful
  aspect := ideas.aspect
  thinking := ideas.thinking

private def supply (w : Bool × Bool) (x y : Nat) :=
  (x = 0 ∧ (y ≠ 12 ∨ w.1 = true ∧ w.2 = true)) ∨
    (x = 6 ∧ w.1 = true) ∨ (x = 7 ∧ w.2 = true)

private def requires (y x : Nat) := (x = 0 ∧ y ≠ 0) ∨ (y = 2 ∧ (x = 6 ∨ x = 7))

def controls : CausalAccount paired where
  rule y u := ∀ x, u x ↔ requires y x
  exerts := supply
  produces := by
    intro y req rule x mem
    rcases (rule x).mp mem with ⟨zero,_⟩|⟨two,both⟩
    · exact Or.inl (Or.inl zero)
    · exact Or.inr (Or.inl ⟨both,two⟩)
  external := by
    intro y req rule x mem
    have h := (rule x).mp mem
    unfold requires at h
    omega
  present := by
    intro w x y h
    unfold supply at h
    exact Or.inl (by omega)
  covers := by
    intro w y live
    refine ⟨requires y,fun _ => Iff.rfl,?_⟩
    rintro x (⟨rfl,_⟩|⟨rfl,rfl|rfl⟩)
    · exact Or.inl ⟨rfl,live.imp_left And.right⟩
    · exact Or.inr (Or.inl ⟨rfl,(live.resolve_left fun no => no.1 rfl).1⟩)
    · exact Or.inr (Or.inr ⟨rfl,(live.resolve_left fun no => no.1 rfl).2⟩)
  sufficient := by
    intro y req rule w active
    by_cases two : y = 2
    · subst y
      have l := active 6 ((rule 6).mpr (Or.inr ⟨rfl,Or.inl rfl⟩))
      have r := active 7 ((rule 7).mpr (Or.inr ⟨rfl,Or.inr rfl⟩))
      simp [supply] at l r
      exact Or.inr ⟨l,r⟩
    by_cases twelve : y = 12
    · subst y
      have h := active 0 ((rule 0).mpr (Or.inl ⟨rfl,by decide⟩))
      exact Or.inr (by simpa [supply] using h)
    exact Or.inl ⟨two,twelve⟩

def independent : Assembly controls 2 parts where
  many := assembly.many
  distinct := assembly.distinct
  background := (· = 0)
  separate := assembly.separate
  joint := by
    intro x
    simp [parts,requires]
    omega
  needed req rule j := (rule _).mpr (Or.inr ⟨rfl,by cases j <;> simp [parts]⟩)
  level := level
  ordered := ordered
  lower := assembly.lower

/-- With independently variable contributions, accuracy over all
states really does require both ideas. Mere co-presence of the
component ideas still fails to ensure occurrence of the whole. -/
theorem independentInputs :
    variesAlone independent ∧
    (∀ stock, predicts independent pairIdeas stock ↔ ∀ j, stock (pairIdeas.idea (parts j))) ∧
    (∀ j, paired.holds (false,true) (pairIdeas.idea (parts j))) ∧
    ¬ paired.holds (false,true) (pairIdeas.idea 2) := by
  have varies : variesAlone independent := by
    intro j
    refine ⟨(j,!j),?_,?_,?_⟩
    · intro z hz
      exact Or.inl ⟨hz,Or.inl (by decide)⟩
    · intro k ne
      cases j <;> cases k <;> first | exact (ne rfl).elim | simp [controls,supply,parts]
    · cases j <;> simp [controls,supply,parts]
  have same : IdeaEvents.agrees pairIdeas 2 := by
    intro w
    simp [paired,pairIdeas,ideas]
  exact ⟨varies,(predictionIff independent pairIdeas same).mpr varies,
    fun j => Or.inl (by cases j <;> decide),by simp [paired,pairIdeas,ideas]⟩

end Ethica.Proofs.II.IdeaPartTests
