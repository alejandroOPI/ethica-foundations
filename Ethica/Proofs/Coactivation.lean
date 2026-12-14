namespace Ethica.Proofs.II.Coactivation

/-- II.18. One encounter can contain repeated impacts on a part.
A mark belongs to the pattern of the whole encounter. A later
injury can erase a particular mark without destroying the rest.
Neither a cue-partner table nor an operation of recall is supplied. -/
structure Archive (X K : Type) where
  met : Nat → X → Prop
  code : X → K → Prop
  nonempty : ∀ x, ∃ k, code x k
  impacts : Nat → K → Nat
  depth : K → Nat
  erased : Nat → Nat → K → Prop

variable {X K : Type}

namespace Archive

variable (a : Archive X K)

def pattern (t : Nat) (k : K) := ∃ x, a.met t x ∧ a.code x k

/-- A mark is cut on the occasion of the encounter only. It must
survive the interval up to each subsequent reading. -/
def retained (t : Nat) (k : K) : Nat → Prop
  | 0 => False
  | n+1 =>
    (retained t k n ∨ (n = t ∧ a.pattern t k ∧ a.depth k ≤ a.impacts t k)) ∧
      ¬ a.erased t (n+1) k

def intact (t now : Nat) (k : K) :=
  a.depth k ≤ a.impacts t k ∧ ∀ u, t < u → u ≤ now → ¬ a.erased t u k

theorem retainedIff (t : Nat) (k : K) (now : Nat) :
    a.retained t k now ↔ t < now ∧ a.pattern t k ∧ a.intact t now k := by
  induction now with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained,ih]
    constructor
    · rintro ⟨(⟨past,mark,cut,keep⟩|⟨rfl,mark,cut⟩),safe⟩
      · refine ⟨by omega,mark,cut,fun u later le => ?_⟩
        rcases Nat.lt_or_eq_of_le le with lt|rfl
        · exact keep _ later (by omega)
        · exact safe
      · refine ⟨by omega,mark,cut,fun u later le => ?_⟩
        rwa [show u = n + 1 by omega]
    · rintro ⟨past,mark,cut,keep⟩
      refine ⟨?_,keep _ past (Nat.le_refl _)⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ past) with lt|eq
      · exact Or.inl ⟨lt,mark,cut,fun u later le => keep u later (by omega)⟩
      · exact Or.inr ⟨eq.symm,mark,cut⟩

/-- A cue probes the remaining traces by its marks alone. The
episode index and the other objects are unavailable to the probe. -/
def responds (now : Nat) (cue : X) (s : Nat) :=
  ∀ k, a.code cue k → a.retained s k now

/-- Parallel excitation. Every matching trace releases its remaining
marks on the same occasion. This is the substantive model of the
transition from a partial cue to a compound disposition. -/
def active (now : Nat) (cue : X) (k : K) :=
  ∃ s, a.responds now cue s ∧ a.retained s k now

def imaged (now : Nat) (cue x : X) :=
  ∀ k, a.code x k → a.active now cue k

theorem respondsEarlier {now s : Nat} {cue : X} (matchCue : a.responds now cue s) :
    s < now := by
  obtain ⟨k,mark⟩ := a.nonempty cue
  exact ((a.retainedIff s k now).mp (matchCue k mark)).1

end Archive

variable (a : Archive X K) {t now : Nat} {cue : X}

/-- Exact condition for simultaneous recovery. A mark of the earlier
pattern may be supplied by a different trace responding to the same
cue. The condition mentions only the impressions, their history of
wear, and the current probe. -/
theorem replayIff :
    (∀ x, a.met t x → a.imaged now cue x) ↔
      ∀ k, a.pattern t k → ∃ s, s < now ∧
        (∀ j, a.code cue j → a.pattern s j ∧ a.intact s now j) ∧
        a.pattern s k ∧ a.intact s now k := by
  constructor
  · rintro all k ⟨x,hit,mark⟩
    obtain ⟨s,respond,active⟩ := all x hit k mark
    obtain ⟨past,rest⟩ := (a.retainedIff s k now).mp active
    exact ⟨s,past,fun j hj => ((a.retainedIff s j now).mp (respond j hj)).2,rest⟩
  · intro cover x hit k mark
    obtain ⟨s,past,respond,rest⟩ := cover k ⟨x,hit,mark⟩
    exact ⟨s,fun j hj => (a.retainedIff s j now).mpr ⟨past,respond j hj⟩,
      (a.retainedIff s k now).mpr ⟨past,rest⟩⟩

/-- A single encounter suffices if it leaves a durable impression
of each mark. Other matching episodes need not be absent. -/
theorem replay (past : t < now) (hit : a.met t cue)
    (cut : ∀ k, a.pattern t k → a.depth k ≤ a.impacts t k)
    (keep : ∀ k, a.pattern t k → ∀ u, t < u → u ≤ now → ¬ a.erased t u k) :
    ∀ x, a.met t x → a.imaged now cue x := by
  have durable (k) (mark : a.pattern t k) : a.intact t now k := ⟨cut k mark,keep k mark⟩
  apply (replayIff a).mpr
  exact fun k mark => ⟨t,past,fun j hj =>
    ⟨⟨cue,hit,hj⟩,durable j ⟨cue,hit,hj⟩⟩,mark,durable k mark⟩

/-- When no other episode can respond, adequate inscription and
retention of the whole pattern are also necessary. -/
theorem isolatedIff (past : t < now) (hit : a.met t cue)
    (alone : ∀ s, a.responds now cue s → s = t) :
    (∀ x, a.met t x → a.imaged now cue x) ↔ ∀ k, a.pattern t k → a.intact t now k := by
  constructor
  · rintro all k ⟨x,met,mark⟩
    obtain ⟨s,respond,retained⟩ := all x met k mark
    rw [alone s respond] at retained
    exact ((a.retainedIff t k now).mp retained).2.2
  · exact fun safe => replay a past hit (fun k h => (safe k h).1) (fun k h => (safe k h).2)

/-- If a response can select a single matching episode, when does
*every* such choice recover all companions? Each responding trace
must contain the entire earlier pattern. This is stronger than
coverage by the family of responses. -/
theorem selectionIff :
    (∀ s, a.responds now cue s → ∀ x, a.met t x → ∀ k, a.code x k → a.retained s k now) ↔
      ∀ s, a.responds now cue s → ∀ k, a.pattern t k → a.pattern s k ∧ a.intact s now k := by
  constructor
  · rintro all s responds k ⟨x,met,mark⟩
    exact ((a.retainedIff s k now).mp (all s responds x met k mark)).2
  · exact fun all s responds x met k mark => (a.retainedIff s k now).mpr
      ⟨a.respondsEarlier responds,all s responds k ⟨x,met,mark⟩⟩

/-- A distinct physical mark per source. The two-impact threshold
illustrates repeated striking within one encounter. The chosen unit
serves as an example. Spinoza gives no numerical threshold. -/
def imprint (met : Nat → X → Prop) (n : Nat) : Archive X X where
  met := met
  code x k := x = k
  nonempty x := ⟨x,rfl⟩
  impacts _ _ := n
  depth _ := 2
  erased _ _ _ := False

theorem imprintReplay (met : Nat → X → Prop) {n : Nat} (past : t < now)
    (hit : met t cue) (struck : 2 ≤ n) :
    ∀ x, met t x → (imprint met n).imaged now cue x :=
  replay (imprint met n) past hit (fun _ _ => struck) (fun _ _ _ _ _ => id)

/-- Recover the familiar pairwise rule in this particular geometry.
A single impact can fail even though the encounter took place. -/
theorem imprintIff (met : Nat → X → Prop) (n now : Nat) (cue x : X) :
    (imprint met n).imaged now cue x ↔
      2 ≤ n ∧ ∃ s, s < now ∧ met s cue ∧ met s x := by
  constructor
  · intro h
    obtain ⟨s,respond,active⟩ := h x rfl
    obtain ⟨past,⟨y,hit,eq⟩,cut,_⟩ := ((imprint met n).retainedIff s x now).mp active
    obtain ⟨_,⟨z,yes,eq'⟩,_⟩ := ((imprint met n).retainedIff s cue now).mp (respond cue rfl)
    exact ⟨cut,s,past,(show z = cue from eq') ▸ yes,(show y = x from eq) ▸ hit⟩
  · rintro ⟨cut,s,past,hit,other⟩
    exact imprintReplay met past hit cut x other

end Ethica.Proofs.II.Coactivation
