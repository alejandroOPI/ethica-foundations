namespace Ethica.Proofs.IV

variable {X : Type}

/-- Strict comparison of powers of persevering. Ties and incomparable
powers are allowed. No units, differences or sums are specified. -/
structure PowerOrder (X : Type) where
  less : X → X → Prop
  irrefl : ∀ x, ¬ less x x
  trans : ∀ {x y z}, less x y → less y z → less x z

variable (r : PowerOrder X) (singular : X → Prop)

/-- First sentence of the axiom of Part IV, restricted to singular things. -/
def Stronger := ∀ x, singular x → ∃ y, singular y ∧ r.less x y

/-- The second sentence lets us pick a stronger thing capable of
destroying its predecessor. That modal relation need not be transitive. -/
def Destructive (canDestroy : X → X → Prop) :=
  ∀ x, singular x → ∃ y, singular y ∧ r.less x y ∧ canDestroy y x

theorem strongerOfDestructive {canDestroy : X → X → Prop}
    (ax : Destructive r singular canDestroy) : Stronger r singular := by
  intro x hx
  obtain ⟨y,hy,above,_⟩ := ax x hx
  exact ⟨y,hy,above⟩

structure Ascent (x : X) (a : Nat → X) : Prop where
  start : a 0 = x
  members : ∀ n, singular (a n)
  increasing : ∀ i j, i < j → r.less (a i) (a j)
  distinct : ∀ i j, a i = a j → i = j
  above : ∀ n, a (n+1) ≠ x ∧ r.less x (a (n+1))

/-- Preserve any additional condition on consecutive links. -/
theorem climb (link : X → X → Prop)
    (step : ∀ x, singular x → ∃ y, singular y ∧ r.less x y ∧ link y x)
    (x : X) (hx : singular x) :
    ∃ a, Ascent r singular x a ∧ ∀ n, link (a (n+1)) (a n) := by
  let D := {z // singular z}
  have next (u : D) : ∃ v : D, r.less u.val v.val ∧ link v.val u.val := by
    obtain ⟨y,hy,greater,edge⟩ := step u.val u.property
    exact ⟨⟨y,hy⟩,greater,edge⟩
  let seq : Nat → D := Nat.rec ⟨x,hx⟩ (fun _ prev => Classical.choose (next prev))
  let a (n : Nat) := (seq n).val
  have adj (n) : r.less (a n) (a (n+1)) ∧ link (a (n+1)) (a n) :=
    Classical.choose_spec (next (seq n))
  have inc (i j : Nat) (lt : i < j) : r.less (a i) (a j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i; exact (adj j).1
      · exact r.trans (ih (by omega)) (adj j).1
  have no (i j : Nat) (lt : i < j) (eq : a i = a j) : False :=
    r.irrefl _ (eq ▸ inc i j lt : r.less (a j) (a j))
  have inj (i j) (eq : a i = a j) : i = j := by
    exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => no j i lt eq.symm)
      (Nat.le_of_not_gt fun lt => no i j lt eq)
  exact ⟨a,⟨rfl,fun n => (seq n).property,inc,inj,
    fun n => ⟨fun eq => no 0 (n+1) (Nat.zero_lt_succ _) eq.symm,
      inc 0 (n+1) (Nat.zero_lt_succ _)⟩⟩,fun n => (adj n).2⟩

/-- IV.3. Read "in infinitum" by the successive A, B, ... of
the demonstration. Every later source is other than the starting
thing. Only adjacent links need be possible causes of destruction. -/
theorem p3 (ax : Stronger r singular) (x : X) (hx : singular x) :
    (∃ y, singular y ∧ y ≠ x ∧ r.less x y) ∧
    (∃ a, Ascent r singular x a) ∧
    ∀ canDestroy, Destructive r singular canDestroy →
      ∃ a, Ascent r singular x a ∧ ∀ n, canDestroy (a (n+1)) (a n) := by
  have step (u) (hu : singular u) : ∃ v, singular v ∧ r.less u v ∧ True := by
    obtain ⟨v,hv,greater⟩ := ax u hu
    exact ⟨v,hv,greater,trivial⟩
  obtain ⟨a,up,_⟩ := climb r singular (fun _ _ => True) step x hx
  exact ⟨⟨a 1,up.members 1,up.above 0⟩,⟨a,up⟩,fun _ destroy =>
    climb r singular _ destroy x hx⟩

/-- Every finite collection of singular sources above x misses one
above x. The escaped source need not exceed incomparable entries. -/
theorem escapes (ax : Stronger r singular) (x : X) (hx : singular x) (xs : List X) :
    ∃ y, singular y ∧ r.less x y ∧ y ∉ xs := by
  obtain ⟨a,up⟩ := (p3 r singular ax x hx).2.1
  have bound (ys : List X) : ∃ b, ∀ n, a n ∈ ys → n ≤ b := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons y ys ih =>
      obtain ⟨b,le⟩ := ih
      by_cases hit : ∃ i, a i = y
      · obtain ⟨i,rfl⟩ := hit
        refine ⟨b+i,fun n mem => ?_⟩
        rcases List.mem_cons.mp mem with eq | old
        · rw [up.distinct _ _ eq]; omega
        · have := le _ old; omega
      · exact ⟨b,fun n mem => le _ ((List.mem_cons.mp mem).resolve_left (fun eq => hit ⟨n,eq⟩))⟩
  obtain ⟨b,lim⟩ := bound xs
  exact ⟨a (b+1),up.members _,(up.above b).2,fun mem => Nat.not_succ_le_self b (lim _ mem)⟩

end Ethica.Proofs.IV
