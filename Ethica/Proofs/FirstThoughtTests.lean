import Ethica.Proofs.Body
import Ethica.Proofs.Reasons
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.FirstThoughtTests

open FirstThought I I.Witness

def code (n : Nat) : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+n
  object y := y-n
  faithful x := Nat.add_sub_cancel x n
  aspect _ := 0
  thinking _ := rfl

/-- Ideas 3 and 4 represent objects 1 and 2. Act 1 is not an
idea. Switch each edge of the chain 3, 4, 1 independently. -/
def trial (pair step link : Bool) : Activity (code 2) where
  act y := y = 3 ∨ y = 4 ∨ y = 1
  before y z := (pair = true ∧ y = 3 ∧ z = 4) ∨
    (step = true ∧ y = 4 ∧ z = 1) ∨ (link = true ∧ y = 3 ∧ z = 1)
  asymmetric _ _ h k := by omega
  thinking := ⟨1,Or.inr (Or.inr rfl)⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl

private theorem ranked (p s l : Bool) : wellFounded (trial p s l) := by
  apply Subrelation.wf _ Nat.lt_wfRel.wf
  intro x y edge
  change x < y
  simp only [FirstThought.earlier,trial,code] at edge
  omega

private theorem givesIdea (p l : Bool) : A3 (trial p true l) := by
  rintro y (rfl|rfl|rfl) ne
  · exact (ne rfl).elim
  · exact (ne rfl).elim
  · exact ⟨2,Or.inr (Or.inl rfl),Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩

private theorem pairwise (s l : Bool) : directed (trial true s l) := by
  intro x y hx hy
  refine ⟨1,Or.inl rfl,?_,?_⟩ <;> simp [trial,code] at * <;> omega

private theorem linked : transitive (trial true true true) := by
  intro x y z _ _ _ _ left right
  simp [code,trial] at left right ⊢
  omega

/-- Two ideas of distinct objects and a further act succeed together.
The objects and ideas, like person 5, are absent at false. -/
theorem several :
    let a := trial true true true
    A3 a ∧ wellFounded a ∧ transitive a ∧ directed a ∧
    a.act ((code 2).idea 1) ∧ a.act ((code 2).idea 2) ∧ a.act 1 ∧
    (¬ ∃ x, Focus a x) ∧ First a 3 ∧ (∀ y, First a y → y = 3) ∧
    frame.holds a.now 1 ∧ ¬ Substance frame 1 := by
  intro a
  have chain : transitive a := linked
  have gap : ¬ frame.holds false 5 := by simp [frame]
  obtain ⟨r⟩ := ground.reasons
  have positive (x) (low : minimal a x) : x ≠ 0 := by
    have h := low.1
    simp only [a,code,trial] at h
    omega
  obtain ⟨x,first,only,live,mode⟩ := fromHuman a ground.cognition r
    (givesIdea _ _) (ranked _ _ _) chain (pairwise _ _) ⟨false,gap⟩
    (fun x low _ h => Or.inr (h.resolve_left (positive x low)))
    (fun _ _ _ h => Or.inr (h.resolve_left (by change _ + 2 ≠ 0; omega)))
  have eq : x = 1 := by
    have least := first.2 3 (Or.inl rfl)
    simp only [a,code,trial] at least
    omega
  subst x
  refine ⟨givesIdea _ _,ranked _ _ _,chain,pairwise _ _,Or.inl rfl,
    Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),?_,first,only,live,mode⟩
  rintro ⟨z,focus⟩
  exact (by decide : 1 ≠ 2)
    ((focus 1 (Or.inl rfl)).trans (focus 2 (Or.inr (Or.inl rfl))).symm)

theorem split :
    let a := trial false true false
    A3 a ∧ wellFounded a ∧ transitive a ∧ ¬ directed a ∧ ¬ ∃ y, First a y := by
  intro a
  have chain : transitive a := by
    intro x y z _ _ _ _ left _
    simp [a,trial,code] at left
  have apart : ¬ directed a := by
    intro pair
    obtain ⟨z,_,left,right⟩ := pair 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl))
    simp [a,trial,code] at left right
    omega
  exact ⟨givesIdea _ _,ranked _ _ _,chain,apart,
    fun first => apart ((firstIff a (givesIdea _ _) (ranked _ _ _) chain).mp first)⟩

theorem missingStep :
    let a := trial true true false
    A3 a ∧ wellFounded a ∧ directed a ∧ ¬ transitive a ∧ ¬ ∃ y, First a y := by
  intro a
  have none : ¬ ∃ y, First a y := by
    rintro ⟨y,_,first⟩
    have one := first 1 (Or.inr (Or.inr rfl))
    have three := first 3 (Or.inl rfl)
    simp [a,trial] at one three
    omega
  exact ⟨givesIdea _ _,ranked _ _ _,pairwise _ _,fun chain =>
    none ((firstIff a (givesIdea _ _) (ranked _ _ _) chain).mpr (pairwise _ _)),none⟩

theorem ungroundedAct :
    let a := trial true false false
    wellFounded a ∧ transitive a ∧ directed a ∧ ¬ A3 a ∧ ¬ ∃ y, First a y := by
  intro a
  have chain : transitive a := by
    intro x y z _ _ _ _ left right
    simp [a,trial,code] at left right
    omega
  have none : ¬ ∃ y, First a y := by
    rintro ⟨y,_,first⟩
    have one := first 1 (Or.inr (Or.inr rfl))
    have three := first 3 (Or.inl rfl)
    simp [a,trial] at one three
    omega
  exact ⟨ranked _ _ _,chain,pairwise _ _,fun a3 =>
    none ((firstIff a a3 (ranked _ _ _) chain).mpr (pairwise _ _)),none⟩

/-- Every pair of ideas has an earlier idea, but no descent ends. -/
def descending : Activity (code 2) where
  act y := 3 ≤ y
  before y z := z < y
  asymmetric _ _ h := Nat.lt_asymm h
  thinking := ⟨3,Nat.le_refl _⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl

theorem regress :
    A3 descending ∧ transitive descending ∧ directed descending ∧
    ¬ wellFounded descending ∧ ¬ ∃ y, First descending y := by
  have a3 : A3 descending := by
    intro y active no
    simp only [descending] at active
    exact (no (by simp [code]; omega)).elim
  have pair : directed descending := by
    intro x y _ _
    refine ⟨x+y+1,?_,Or.inr ?_,Or.inr ?_⟩ <;> simp only [descending,code] <;> omega
  have chain : transitive descending := fun _ _ _ _ _ _ _ xy yz => Nat.lt_trans yz xy
  have none : ¬ ∃ y, First descending y := by
    rintro ⟨y,here,first⟩
    have least := first (y+1) (Nat.le_succ_of_le here)
    change y = y+1 ∨ y+1 < y at least
    omega
  exact ⟨a3,chain,pair,fun wf => none ((firstIff descending a3 wf chain).mpr pair),none⟩

/-- Hold the first object fixed at 0, the necessary substance.
The idea of it may be transient (offset 2) or necessary (offset 0). -/
def sole (n : Nat) : Activity (code n) where
  act y := y = n
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨n,rfl⟩
  now := true
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl

private theorem soleOrder (n : Nat) :
    A3 (sole n) ∧ wellFounded (sole n) ∧ transitive (sole n) ∧ directed (sole n) ∧
    minimal (sole n) 0 ∧ First (sole n) ((code n).idea 0) := by
  have a3 : A3 (sole n) := by
    rintro y rfl no
    exact (no (by simp [code])).elim
  have wf : wellFounded (sole n) := by
    apply Subrelation.wf _ Nat.lt_wfRel.wf
    intro x y h
    exact Nat.lt_of_add_lt_add_right h.2.2
  have chain : transitive (sole n) := fun _ _ _ _ _ _ _ => Nat.lt_trans
  have pair : directed (sole n) := by
    intro x y hx hy
    exact ⟨x,hx,Or.inl rfl,Or.inl (Eq.trans hx (Eq.symm hy))⟩
  have low : minimal (sole n) 0 := by
    simp [minimal,sole,code]
  exact ⟨a3,wf,chain,pair,low,firstOfMinimal _ a3 chain pair low⟩

/-- The person 1 can be absent while the first object cannot.
Each direction used to derive the gap can fail by itself. -/
theorem gapLinks :
    ¬ frame.holds false 1 ∧ Substance frame 0 ∧
    (∀ n, A3 (sole n) ∧ wellFounded (sole n) ∧ transitive (sole n) ∧ directed (sole n) ∧
      minimal (sole n) 0 ∧ First (sole n) ((code n).idea 0)) ∧
    ((∀ x, minimal (sole 2) x → ∀ w, frame.holds w ((code 2).idea x) → frame.holds w 1) ∧
      ¬ (∀ w, frame.holds w 0 → frame.holds w ((code 2).idea 0))) ∧
    ((∀ x, minimal (sole 0) x → ∀ w, frame.holds w x → frame.holds w ((code 0).idea x)) ∧
      ¬ (∀ w, frame.holds w ((code 0).idea 0) → frame.holds w 1)) := by
  have gap : ¬ frame.holds false 1 := by simp [frame]
  refine ⟨gap,sub,soleOrder,⟨?_,?_⟩,⟨fun _ _ _ => id,?_⟩⟩
  · exact fun x _ _ h => Or.inr (h.resolve_left (by change x + 2 ≠ 0; omega))
  · exact fun bring => (by simp [frame,code] : ¬ frame.holds false ((code 2).idea 0))
      (bring false (Or.inl rfl))
  · exact fun bring => gap (bring false (Or.inl rfl))

/-- Replay the two ideas and the dependent act of several, keeping the
history but dropping both modal labels and causes of modes. -/
def unlabelled : Ideas (ReasonTests.restricted false false) :=
  ⟨0,1,Nat.zero_ne_one,(code 2).idea,(code 2).object,(code 2).faithful,
    (code 2).aspect,(code 2).thinking⟩

def replay : Activity unlabelled :=
  let a := trial true true true
  ⟨a.act,a.before,a.asymmetric,a.thinking,a.now,a.actual,a.fidelity⟩

theorem withoutGlobalReasons :
    let f := ReasonTests.restricted false false
    ¬ Nonempty (Reasons f) ∧ ¬ Discernible f ∧
    (∀ x, Substance f x → ¬ HumanEssence.Constitutes f x 1) ∧
    First replay 3 ∧ (∀ y, First replay y → y = 3) ∧
    f.holds replay.now 1 ∧ ModeOf f 1 0 ∧
    ∀ {T : Type} [Nonempty T] (q : Scope f T),
      (∀ w t, q.present 1 w t → f.holds w 1) → ModeWithGap q 1 := by
  intro f
  obtain ⟨labels,causes⟩ := ReasonTests.globalCosts false false
  have a4 : I.A4 f := fun y x edge => ground.cognition y x edge.2
  have book : SubstanceReasons f :=
    ⟨(· = 0),fun _ s _ _ => .inl (only s),fun _ s ⟨_,absent⟩ _ => absent (.inl (only s))⟩
  have gap (x) (low : minimal replay x) : ∃ w, ¬ f.holds w x := by
    have hx := low.1
    simp only [replay,unlabelled,trial,code] at hx
    exact ⟨false,fun h => Bool.false_ne_true (h.resolve_left (by omega))⟩
  obtain ⟨x,first,unique,live,_,⟨s,mode⟩,calendar⟩ :=
    II.byPriority replay ground.classification a4 book (givesIdea true true) (ranked true true true)
      linked (pairwise true true) gap
  have eq : x = 1 := by
    have least := first.2 3 (.inl rfl)
    simp only [replay,unlabelled,code,trial] at least
    omega
  subst x
  have away : ¬ f.holds false 1 := by simp [f,ReasonTests.restricted,frame]
  exact ⟨fun r => Bool.false_ne_true (causes.mp r),fun d => Bool.false_ne_true (labels.mp d),
    II.p10 a4 book ⟨_,live⟩ ⟨_,away⟩,first,unique,live,only mode.1 ▸ mode,calendar⟩

end Ethica.Proofs.II.FirstThoughtTests
