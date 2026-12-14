import Ethica.Proofs.Opposition

namespace Ethica.Proofs.IV

open PartIII PartIV Affect
variable {X S O V A W : Type}

theorem causalCommonality {f : I.Frame X A W} (h : I.Ground f) (a5 : I.A5 f)
    (changes : X → X → Prop) (effective : ∀ x y, changes x y → f.cause x y)
    {x y} (unrelated : ¬ f.common x y) : ¬ changes x y :=
  fun acts => I.p3 f h.cognition a5 unrelated (effective _ _ acts)

theorem largerRepertoire {f : I.Frame X A W} {i : II.Ideas f} (m : II.Mind i) (h : I.Ground f)
    {before after : Nat} (increase : before < after)
    (events : Fin after → X) (varied : ∀ a b, events a = events b → a = b)
    (occurs : ∀ a, m.event m.body (events a))
    (value : Nat → Nat) (better : ∀ n, value n < value (n+1)) :
    value before < value after ∧
    ∃ ideas : Fin after → X, (∀ a, m.sees (ideas a)) ∧
      (∀ a, ideas a = i.idea (events a)) ∧ ∀ a b, ideas a = ideas b → a = b :=
  ⟨e4p38 increase value better, II.capacityReport m h events varied occurs⟩

section Coordination

variable {P : Type}

/-- Positive counts per cycle for the parts of a composite. -/
structure Rhythm (P : Type) where
  runs : P → Nat
  moving : ∀ i, 0 < runs i

def Ratio (a b : Rhythm P) :=
  ∀ i j, a.runs i * b.runs j = b.runs i * a.runs j

/-- After possibly different positive numbers of complete cycles,
all the component counts match simultaneously. -/
def synchronizes (a b : Rhythm P) :=
  ∃ n m : Nat, 0 < n ∧ 0 < m ∧ ∀ i, a.runs i * n = b.runs i * m

theorem synchronization (pivot : P) (a b : Rhythm P) : synchronizes a b ↔ Ratio a b := by
  constructor
  · rintro ⟨n,m,positive,_,all⟩ i j
    apply Nat.eq_of_mul_eq_mul_right positive
    calc
      _ = (a.runs i * n) * b.runs j := by ac_rfl
      _ = (b.runs i * m) * b.runs j := by rw [all]
      _ = b.runs i * (b.runs j * m) := by ac_rfl
      _ = _ := by rw [← all, Nat.mul_assoc]
  · intro same
    exact ⟨b.runs pivot,a.runs pivot,b.moving pivot,a.moving pivot,fun i => same i pivot⟩

theorem followsRhythm {a b c : Rhythm P} (ab : synchronizes a b) (bc : synchronizes b c) :
    synchronizes a c := by
  obtain ⟨n,m,p,q,left⟩ := ab
  obtain ⟨k,l,r,s,right⟩ := bc
  refine ⟨n*k,l*m,Nat.mul_pos p r,Nat.mul_pos s q,fun i => ?_⟩
  rw [← Nat.mul_assoc,left,← Nat.mul_assoc,← right]
  ac_rfl

theorem reverseRhythm {a b : Rhythm P} (h : synchronizes a b) : synchronizes b a := by
  obtain ⟨n,m,p,q,eq⟩ := h
  exact ⟨m,n,q,p,fun i => (eq i).symm⟩

def receives (supply : X → Prop) (demand : X → Rhythm P) (body : Rhythm P) (e : X) :=
  supply e ∧ synchronizes (demand e) body

/-- Compare an individual's repertoire with the same stock of
external interactions. All offers are calibrated to the original
body. A newly responsive individual might have other opportunities. -/
theorem synchronousParts {f : I.Frame X A W} {i : II.Ideas f} (m : II.Mind i) (h : I.Ground f)
    (pivot : P) (present later : Rhythm P) (supply : X → Prop) (demand : X → Rhythm P)
    (events : ∀ e, m.event m.body e ↔ receives supply demand present e)
    (matched : ∀ e, supply e → synchronizes (demand e) present)
    {n : Nat} (count : III.Capacity (m.event m.body) n) (live : 0 < n)
    (value : Nat → Nat) (better : ∀ k, value k < value (k+1)) :
    let after := receives supply demand later
    (Ratio present later → III.Capacity after n ∧ ∀ e, after e ↔ m.event m.body e) ∧
    (¬ Ratio present later → III.Capacity after 0) ∧
    (∀ k, III.Capacity after k →
      (Ratio present later ↔ value 0 < value k) ∧ (¬ Ratio present later ↔ value k < value n)) ∧
    III.Fits m.sees n := by
  intro after
  obtain ⟨family,inBody,unique⟩ := count.1
  obtain ⟨positive,ideas,seen,_,distinct⟩ := largerRepertoire m h live family
    (fun _ _ eq => unique eq) inBody value better
  have same (ratio : Ratio present later) : ∀ e, after e ↔ m.event m.body e := by
    intro e
    rw [events]
    exact ⟨fun hit => ⟨hit.1,matched e hit.1⟩,fun hit =>
      ⟨hit.1,followsRhythm hit.2 ((synchronization pivot _ _).mpr ratio)⟩⟩
  have survives (ratio : Ratio present later) : III.Capacity after n := by
    rw [show after = m.event m.body from funext fun e => propext (same ratio e)]
    exact count
  have lost (change : ¬ Ratio present later) : III.Capacity after 0 := by
    refine ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun ⦃j⦄ => Fin.elim0 j⟩,?_⟩
    rintro k ⟨attempt,hits,_⟩
    by_cases pos : 0 < k
    · have hit := hits ⟨0,pos⟩
      exact (change ((synchronization pivot _ _).mp
        (followsRhythm (reverseRhythm (matched _ hit.1)) hit.2))).elim
    · omega
  refine ⟨fun ratio => ⟨survives ratio,same ratio⟩,lost,?_,ideas,seen,fun ⦃a b⦄ => distinct a b⟩
  intro k now
  by_cases ratio : Ratio present later
  · have still := survives ratio
    have eq := Nat.le_antisymm (still.2 k now.1) (now.2 n still.1)
    simp [eq,ratio,positive]
  · have eq := Nat.eq_zero_of_le_zero ((lost ratio).2 k now.1)
    simp [eq,ratio,positive]

end Coordination

def joint (left right : S → O) (s : S) := (left s, right s)

theorem jointEvidence (left right : S → O) (target : S → V)
    (alone : ¬ PartII.Determines left target)
    (help : ∀ s t, left s = left t → target s ≠ target t → right s ≠ right t) :
    PartII.Determines (joint left right) target ∧
      ∃ s t, left s = left t ∧ joint left right s ≠ joint left right t := by
  have enough : PartII.Determines (joint left right) target :=
    fun s t same => Classical.byContradiction fun diff =>
      help s t (congrArg Prod.fst same) diff (congrArg Prod.snd same)
  refine ⟨enough, Classical.byContradiction fun none => alone ?_⟩
  exact fun s t eq => enough s t (Classical.byContradiction fun ne => none ⟨s, t, eq, ne⟩)

theorem signedChange (a : Affect) (n : Nat) (felt : 0 < n) :
    worth (a.add (negative n)) < worth a ∧ worth a < worth (a.add (positive n)) := by
  simp [worth, add, negative, positive]
  omega

theorem uniformMinimum (a b n : Nat) (felt : 0 < n) (room : 0 < whole a b) :
    whole (a-n) (b-n) < whole a b ∧ whole a b < whole (a+n) (b+n) := by
  unfold whole at *
  omega

theorem divertedCapacity (a b : Nat) (room : 0 < whole a b) :
    ∃ n, a < a+n ∧ whole (a+n) (b-n) < whole a b ∧
      whole (a+n) (b-n) < whole (a+n-1) b := by
  refine ⟨b, ?_⟩
  unfold whole at *
  omega

theorem unlimitedMagnitude (a b : Nat) (room : 0 < whole a b) (limit : Nat) :
    ∃ n, limit < (positive n).desire ∧ limit < (positive n).joy ∧
      whole (a+n) (b-n) < whole a b := by
  refine ⟨b+limit+1, ?_⟩
  simp only [whole, positive, desire] at *
  omega

/-- A direct good must remain harmless in each of its components.
This leaves open the net value of a mixed episode. -/
def goodInItself (a : Affect) :=
  ∀ part : Affect, part.joy ≤ a.joy → part.pain ≤ a.pain → 0 ≤ worth part

/-- The two forecasts may be weighted differently. The subject
registers both live possibilities, even if only one is cued. -/
def attends (j : II.Judgment S O Bool) (s : S) (a : Affect) :=
  (II.Candidates j (j.signal s) true → 0 < a.joy) ∧
  (II.Candidates j (j.signal s) false → 0 < a.pain)

/-- The value comparison uses only the presence of both components.
Their origin can be established independently of any forecast model. -/
theorem costOfMixture (a : Affect) (both : mixed a) :
    ¬ goodInItself a ∧
    worth a < worth (positive a.joy) ∧ worth (negative a.pain) < worth a := by
  obtain ⟨joy,pain⟩ := both
  refine ⟨fun good => ?_,?_,?_⟩
  · have bad := (signedChange (positive 0) a.pain pain).1
    have nonneg := good (negative a.pain) (Nat.zero_le _) (Nat.le_refl _)
    simp [positive,negative,worth,add] at bad nonneg
    omega
  · have lower := (signedChange (positive a.joy) a.pain pain).1
    simpa [positive,negative,worth,add] using lower
  · have higher := (signedChange (negative a.pain) a.joy joy).2
    simpa [positive,negative,worth,add] using higher

theorem feltAlternatives {F : Type} (j : II.Judgment S O Bool) (s : S) (date : Int) (b : Bool)
    (history : Nat → F ⊕ (Int × Affect) → Prop) (n : Nat) (cue : F → Prop)
    (felt : III.anticipation j s date b history n cue)
    (a : Affect) (weighs : attends j s a) :
    mixed a ∧ ¬ goodInItself a ∧
    worth a < worth (positive a.joy) ∧ worth (negative a.pain) < worth a := by
  have doubt := (III.alternatives j s b).mpr felt.2.2
  obtain ⟨yes,no⟩ := (III.alternatives j s true).mp doubt
  have joy := weighs.1 yes
  have pain := weighs.2 no
  exact ⟨⟨joy,pain⟩,costOfMixture a ⟨joy,pain⟩⟩

theorem numericalError (estimate actual : Nat) (mistake : estimate ≠ actual) :
    approval estimate actual ≤ approval actual actual ∧ 0 < error estimate actual :=
  ⟨e4p52 actual estimate, (e4p48 _ _).mpr mistake⟩

theorem trustedPraise (actual praise : Nat) (high : actual < praise)
    (adopted : Nat) (trust : praise ≤ adopted) :
    actual < adopted ∧ 0 < error adopted actual := by
  have rise := Nat.lt_of_lt_of_le high trust
  exact ⟨rise, (numericalError _ _ (Ne.symm (Nat.ne_of_lt rise))).2⟩

theorem p50 (relief : Affect) (sorrow : Nat) (felt : 0 < sorrow) :
    worth (relief.add (negative sorrow)) < worth relief :=
  (signedChange _ _ felt).1

theorem p51 (j : II.Judgment S O Nat) (reason : III.Active j) (s : S)
    (merit : 0 < j.reality s) : 0 < j.interpret (j.signal s) ∧
      error (j.interpret (j.signal s)) (j.reality s) = 0 := by
  have correct := II.supportedTruth j ((III.reportIff j).1.mp reason) s
  unfold II.Accurate at correct
  rw [correct]
  exact ⟨merit, by simp [error]⟩

theorem p52 (j : II.Judgment S O Nat) (reason : III.Active j) (s : S) :
    Best (fun estimate => approval estimate (j.reality s)) (j.interpret (j.signal s)) := by
  have correct := II.supportedTruth j ((III.reportIff j).1.mp reason) s
  unfold II.Accurate at correct
  rw [correct]
  exact e4p52 _

theorem underestimation (j : II.Judgment S O Nat) (s : S)
    (low : j.interpret (j.signal s) < j.reality s) : ¬ III.Active j ∧ III.Passive j :=
  passiveReport j (fun clear => Nat.ne_of_lt low (II.supportedTruth j clear s))

theorem p54 (j : II.Judgment S O Nat) (s : S)
    (incorrect : ¬ II.Accurate j s) (regret : Nat) (pain : 0 < regret) :
    ¬ III.Active j ∧
    error (j.interpret (j.signal s)) (j.reality s) <
      error (j.interpret (j.signal s)) (j.reality s) + regret ∧
    regret < error (j.interpret (j.signal s)) (j.reality s) + regret :=
  ⟨(passiveReport j (fun clear => incorrect (II.supportedTruth j clear s))).1,
    e4p54 _ _ ((numericalError _ _ incorrect).2) pain⟩

theorem excessiveError (j : II.Judgment S O Nat) (s : S) (bound : Nat)
    (extreme : j.reality s + bound < j.interpret (j.signal s) ∨
      j.interpret (j.signal s) + bound < j.reality s) :
    bound < error (j.interpret (j.signal s)) (j.reality s) ∧ ¬ III.Active j := by
  have large := e4p55 _ _ _ extreme
  exact ⟨large, (passiveReport j (fun clear =>
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) large))
      (by rw [show _ = j.reality s from II.supportedTruth j clear s]; simp [error]))).1⟩

theorem depletedBudget (j : II.Judgment S O Nat) (s : S) (bound resources : Nat)
    (extreme : j.reality s + bound < j.interpret (j.signal s) ∨
      j.interpret (j.signal s) + bound < j.reality s) (small : bound < resources) :
    ¬ III.Active j ∧
    resources - error (j.interpret (j.signal s)) (j.reality s) < resources - bound :=
  ⟨(excessiveError j s bound extreme).2, e4p56 _ _ _ _ extreme small⟩

theorem flatteryScore (actual image : Nat) (pride : actual < image) :
    approval actual image < approval image image := by
  unfold approval error
  omega

theorem earnedApproval (j : II.Judgment S O Nat) (reason : III.Active j) (s : S)
    (merit : 0 < j.reality s) :
    0 < approval (j.interpret (j.signal s)) (j.reality s) := by
  have correct := (p51 j reason s merit).2
  unfold approval
  rw [correct, Nat.sub_zero]
  exact merit

end Ethica.Proofs.IV
