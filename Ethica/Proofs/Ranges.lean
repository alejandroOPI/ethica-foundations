import Ethica.Proofs.Nature

namespace Ethica.Proofs.I

variable {X A W : Type} {f : Frame X A W}

/-- Distinct attributes have different ranges of expression.
One range may be included in another. -/
def DifferentRanges (express : X → A → Prop) :=
  Function.Injective (fun a x => express x a)

theorem differentOfGrowth {express : X → A → Prop} (growth : FiniteGrowth express) :
    DifferentRanges express := by
  intro a b same
  apply Classical.byContradiction
  intro diff
  obtain ⟨x,yes,no⟩ := (freshIff _).mp growth [b] a (by simp [diff])
  exact no b (by simp) (Eq.mp (congrFun same x) yes)

def Recurrent (p : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ p i

/-- Infinitely many choices can agree on any finite list of tests.
Keep an unbounded class of indices at each binary split. -/
theorem agreementClass (tests : List (Nat → Prop)) :
    ∃ p, Recurrent p ∧ ∀ i j, p i → p j → ∀ t ∈ tests, t i ↔ t j := by
  induction tests with
  | nil => exact ⟨fun _ => True,fun n => ⟨n,Nat.le_refl n,trivial⟩,by simp⟩
  | cons t tests ih =>
    obtain ⟨p,often,same⟩ := ih
    by_cases yes : Recurrent (fun n => p n ∧ t n)
    · refine ⟨_,yes,fun i j hi hj u mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨fun _ => hj.2,fun _ => hi.2⟩
      · exact same _ _ hi.1 hj.1 u old
    · have no : Recurrent (fun n => p n ∧ ¬ t n) := by
        apply Classical.byContradiction
        intro ends
        apply yes
        intro n
        apply Classical.byContradiction
        intro missing
        apply ends
        intro k
        obtain ⟨i,high,ok⟩ := often (n+k)
        exact ⟨i,by omega,ok,fun hit => missing ⟨i,by omega,ok,hit⟩⟩
      refine ⟨_,no,fun i j hi hj u mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨fun h => (hi.2 h).elim,fun h => (hj.2 h).elim⟩
      · exact same _ _ hi.1 hj.1 u old

def NewPair (express : X → A → Prop) (profile : A → Prop)
    (prior : List (A × X)) (z : A × X) :=
  profile z.1 ∧ express z.2 z.1 ∧ ∀ u ∈ prior, u.1 ≠ z.1 ∧ u.2 ≠ z.2

/-- Compare two attributes that agree on every previously selected
effect and on equality with every previously selected attribute.
An effect distinguishing them is necessarily new. -/
theorem freshPair {express : X → A → Prop} (different : DifferentRanges express)
    (ways : Nat → A) (inj : ∀ i j, ways i = ways j → i = j)
    (profile : A → Prop) (has : ∀ i, profile (ways i)) (prior : List (A × X)) :
    ∃ z, NewPair express profile prior z := by
  let used := fun (u : A × X) i => u.1 = ways i
  let hit := fun (u : A × X) i => express u.2 (ways i)
  obtain ⟨p,often,agree⟩ := agreementClass (prior.map used ++ prior.map hit)
  obtain ⟨i,_,hi⟩ := often 0
  obtain ⟨j,lt,hj⟩ := often (i+1)
  have diff : ways i ≠ ways j := fun eq => Nat.ne_of_lt lt (inj _ _ eq)
  apply Classical.byContradiction
  intro stop
  have incl (k l) (hk : p k) (hl : p l) (ne : ways k ≠ ways l)
      (x) (yes : express x (ways k)) : express x (ways l) := by
    apply Classical.byContradiction
    intro no
    apply stop
    refine ⟨(ways k,x),has k,yes,fun u old => ?_⟩
    have same := agree _ _ hk hl
    have eq : u.1 = ways k ↔ u.1 = ways l :=
      same (used u) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u,old,rfl⟩)))
    have both : express u.2 (ways k) ↔ express u.2 (ways l) :=
      same (hit u) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u,old,rfl⟩)))
    exact ⟨fun h => ne (h.symm.trans (eq.mp h)),fun (h : u.2 = x) => no (h ▸ both.mp (h.symm ▸ yes))⟩
  exact diff (different (funext fun x => propext
    ⟨incl i j hi hj diff x,incl j i hj hi (Ne.symm diff) x⟩))

def Matched (express : X → A → Prop) (profile : A → Prop) :=
  ∃ ways : Nat → A, ∃ effects : Nat → X,
    (∀ i j, ways i = ways j → i = j) ∧ (∀ i j, effects i = effects j → i = j) ∧
    ∀ i, profile (ways i) ∧ express (effects i) (ways i)

theorem matching {express : X → A → Prop} (different : DifferentRanges express)
    (ways : Nat → A) (inj : ∀ i j, ways i = ways j → i = j)
    (profile : A → Prop) (has : ∀ i, profile (ways i)) : Matched express profile := by
  let next := fun xs => Classical.choose (freshPair different ways inj profile has xs)
  let history : Nat → List (A × X) := Nat.rec (motive := fun _ => List (A × X)) ([] : List (A × X)) (fun _ xs => next xs :: xs)
  let pick := fun i => next (history i)
  have prior (i j : Nat) (lt : i < j) : pick i ∈ history j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change pick i ∈ pick j :: history j
      by_cases eq : i = j
      · simp [eq]
      · exact List.mem_cons_of_mem _ (ih (by omega))
  have spec (i) : NewPair express profile (history i) (pick i) :=
    Classical.choose_spec (freshPair different ways inj profile has _)
  have diff (i j) (lt : i < j) := (spec j).2.2 _ (prior i j lt)
  refine ⟨fun i => (pick i).1,fun i => (pick i).2,?_,?_,fun i => ⟨(spec i).1,(spec i).2.1⟩⟩
  · intro i j eq
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt => (diff j i gt).1 eq.symm))
      (Nat.le_of_not_gt (fun gt => (diff i j gt).1 eq))
  · intro i j eq
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt => (diff j i gt).2 eq.symm))
      (Nat.le_of_not_gt (fun gt => (diff i j gt).2 eq))

theorem rangePlenitude (h : Ground f) (express : X → A → Prop)
    (different : DifferentRanges express) :
    ∃ g, Root f g ∧ Necessary f g ∧
      (Articulate f express ↔ ∀ x, Effects express (f.has g) x) ∧ Matched express (f.has g) := by
  obtain ⟨g,r,always,range,_⟩ := p16 h express
  obtain ⟨ways,inj,has⟩ := r.1.1.2.2.1
  exact ⟨g,r,always,range,matching different ways inj _ has⟩

end Ethica.Proofs.I
