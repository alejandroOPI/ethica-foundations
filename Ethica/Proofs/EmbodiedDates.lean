import Ethica.Proofs.DurationCalendars
import Ethica.Proofs.PerceptualRange

namespace Ethica.Proofs.II.EmbodiedDates
open I DurationKnowledge ConstitutiveActs ConstituentBody PerceptualRange

variable {X A W Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {t : History f (W × Nat) Act} {m : Mechanism f Act K D}
  {part : X → Prop} {clock : Clock i q part} {w : W} {x : X} {now : Nat}

/-- Copy an entire instant. The source, acts, ordering and presence all
come from the same instant. There is no freedom to change the mechanism. -/
def replay (t : History f (W × Nat) Act) (pick : W → Nat → W × Nat) :
    History f (W × Nat) Act where
  initial := t.initial
  source v := t.source (pick v.1 v.2)
  divine v := t.divine (pick v.1 v.2)
  present v := t.present (pick v.1 v.2)
  acts v := t.acts (pick v.1 v.2)
  event := t.event
  precedes v := t.precedes (pick v.1 v.2)

/-- Preserve every old sample somewhere. This matters because II.13
requires every mode to be exercised at some date. -/
structure Run (clock : Clock i q part) (t : History f (W × Nat) Act)
    (m : Mechanism f Act K D) (now : Nat) extends Completion clock.dates now where
  pick : W → Nat → W × Nat
  keep : ∀ v n, n ≤ now → pick v n = (v,n)
  onto : ∀ v n, ∃ u j, pick u j = (v,n)
  copy : ∀ v n y, scope.present y v n ↔ q.present y (pick v n).1 (pick v n).2
  datedCopy : ∀ v n y, dates.dated y v n ↔ clock.dates.dated y (pick v n).1 (pick v n).2
  exercises : Exercises i scope (replay t pick) m

def run (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (clock : Clock i q part) (ex : Exercises i q t m) (pick : W → Nat → W × Nat)
    (keep : ∀ v n, n ≤ now → pick v n = (v,n))
    (onto : ∀ v n, ∃ u j, pick u j = (v,n)) : Run clock t m now where
  toCompletion := resample h laws live clock.dates pick keep
  pick := pick
  keep := keep
  onto := onto
  copy := fun _ _ _ => Iff.rfl
  datedCopy := fun _ _ _ => Iff.rfl
  exercises := {
    law := fun v => ex.law (pick v.1 v.2)
    dates := fun y v n => ex.dates y (pick v n).1 (pick v n).2
    positive := fun v => ex.positive (pick v.1 v.2)
    reflects := ex.reflects
    somewhere := by
      intro y mode
      obtain ⟨v,n,yes⟩ := ex.somewhere y mode
      obtain ⟨u,j,eq⟩ := onto v n
      exact ⟨u,j,by simpa only [resample,eq] using yes⟩ }

/-- One other world can retain both displaced futures. Neither this
interleaving nor a repeated inventory is licensed by a law of succession.
Only the pointwise laws in Exercises and DatedLaws are at issue here. -/
theorem schedule (w u : W) (ne : u ≠ w) (now : Nat) (future : Nat → W × Nat) :
    ∃ pick : W → Nat → W × Nat,
      (∀ v n, n ≤ now → pick v n = (v,n)) ∧
      (∀ v n, ∃ a j, pick a j = (v,n)) ∧
      (∀ n, now < n → pick w n = future n) ∧
      ∀ v, v ≠ w → v ≠ u → ∀ n, pick v n = (v,n) := by
  classical
  let pick := fun v n => if n ≤ now then (v,n) else if v = w then future n
    else if v = u then (if n%2 = 0 then w else u,n/2) else (v,n)
  refine ⟨pick,fun v n le => by simp [pick,le],?_,fun n lt => by simp [pick,Nat.not_le.mpr lt],?_⟩
  case refine_2 =>
    intro v a b n
    simp [pick,a,b]
  intro v n
  by_cases past : n ≤ now
  · exact ⟨v,n,by simp [pick,past]⟩
  by_cases first : v = w
  · exact ⟨u,2*n,by simp [pick,show ¬ 2*n ≤ now by omega,ne,first]⟩
  by_cases second : v = u
  · exact ⟨u,2*n+1,by simp [pick,show ¬ 2*n+1 ≤ now by omega,ne,second,
      show (2*n+1)/2 = n by omega]⟩
  exact ⟨v,n,by simp [pick,past,first,second]⟩

theorem cutoff (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (clock : Clock i q part) (ex : Exercises i q t m) (other : ∃ u, u ≠ w)
    (gap : ¬ Unbounded q x) (here : q.present x w now) (last : Nat) (le : now ≤ last) :
    ∃ c : Run clock t m now, ∀ n, now ≤ n → (c.scope.present x w n ↔ n ≤ last) := by
  obtain ⟨u,ne⟩ := other
  obtain ⟨v,k,no⟩ : ∃ v k, ¬ q.present x v k := by
    simpa only [Unbounded,Classical.not_forall] using gap
  obtain ⟨pick,keep,onto,exactly,_⟩ := schedule w u ne now
    (fun n => if n ≤ last then (w,now) else (v,k))
  let c := run h laws live clock ex pick keep onto
  refine ⟨c,fun n later => ?_⟩
  rcases Nat.eq_or_lt_of_le later with rfl|lt
  · exact iff_of_true ((c.past _ _ (Nat.le_refl _) _).mpr here) le
  rw [c.copy]
  change q.present x (pick w n).1 (pick w n).2 ↔ _
  rw [exactly n lt]
  split
  · exact iff_of_true here (by assumption)
  exact iff_of_false no (by assumption)

namespace Run

variable (c : Run clock t m now) (past : ∀ v, clock.time v ≤ now)
include past

def observation : Clock i c.scope part where
  dates := c.dates
  time := clock.time
  objects := fun x member v => (c.past _ _ (past v) _).trans (clock.objects x member v)
  entries := fun x member v entry => (c.past _ _ (past v) _).mpr
    (clock.entries x member v ((c.entries _ _ (past v) _).mp entry))
  sources := fun g s v => (c.past _ _ (past v) _).mpr (clock.sources g s v)

theorem same : (c.observation past).occurs = clock.occurs :=
  funext fun v => funext fun y => propext (c.past v _ (past v) y)

theorem perceived : Perceived (c.observation past) m w = Perceived clock m w := by
  funext v y
  simp only [Perceived,c.same past,InTheObject.Happens,show (c.observation past).time =
    clock.time from rfl,c.past _ _ (past v)]

/-- All the clock-dependent premises of II.13 transfer, including
the restriction on the kinds of effects at unobserved dates. -/
theorem retain {p : Production f} {person body : X} {domain : X → Prop}
    (life : Life p clock w person)
    (eligible : ∀ y, Object clock person y → domain y)
    (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body) :
    Life p (c.observation past) w person ∧
    (∀ y, Object (c.observation past) person y → domain y) ∧
    Sensation (c.observation past) m person body ∧
    TwoKinds (c.observation past) person m ∧ Independent (c.observation past) domain body := by
  refine ⟨⟨life.live,life.away,?_,life.mental,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [c.same past]; exact life.thinks
  · rw [c.same past]; exact life.dep
  · rw [c.same past]; exact life.small
  · rw [c.same past]; exact life.reduce
  · unfold Object; rw [c.same past]; exact eligible
  · intro v yes
    obtain ⟨e,y,mem,⟨here,use⟩,needed⟩ := a4 v yes
    exact ⟨e,y,mem,⟨(c.past _ _ (past v) _).mpr here,use⟩,needed⟩
  · intro y obj e mode v n hit
    unfold Object at obj
    rw [c.same past] at obj
    exact a5 y obj e mode _ _ ⟨(c.copy _ _ _).mp hit.1,hit.2⟩
  unfold Independent; rw [c.same past]; exact free

end Run

/-- Hold the entire past through now fixed. In both alternatives the
life from now on is continuous and finite. Only the focal life is
required to have this shape. The upstream difference is conceptual. -/
def TwoLives (clock : Clock i q part) (t : History f (W × Nat) Act)
    (m : Mechanism f Act K D) (w : W) (x : X) (now : Nat)
    (past : ∀ v, clock.time v ≤ now) :=
  ∀ n, now < n → ∃ a b : Run clock t m now,
    (∀ j, now ≤ j → (a.scope.present x w j ↔ j ≤ now)) ∧
    (∀ j, now ≤ j → (b.scope.present x w j ↔ j ≤ n)) ∧
    Perceived (a.observation past) m w = Perceived (b.observation past) m w ∧
    separated b.dates a.dates x w w n

/-- Exact cost within replays of whole samples. No repeated availability
or exhaustion of a supplier in the starting history is needed. -/
theorem gapIff (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (clock : Clock i q part) (ex : Exercises i q t m) (other : ∃ u, u ≠ w)
    (past : ∀ v, clock.time v ≤ now) (mode : ¬ Substance f x) (here : q.present x w now) :
    TwoLives clock t m w x now past ↔ ¬ Unbounded q x := by
  constructor
  · intro both all
    obtain ⟨a,_,early,_⟩ := both (now+1) (by omega)
    exact Nat.not_succ_le_self now ((early _ (by omega)).mp ((a.copy _ _ _).mpr (all _ _)))
  intro gap n later
  obtain ⟨a,short⟩ := cutoff h laws live clock ex other gap here now (Nat.le_refl _)
  obtain ⟨b,long⟩ := cutoff h laws live clock ex other gap here n (by omega)
  have finite : ModeWithGap b.scope x :=
    ⟨mode,fun all => Nat.not_succ_le_self n ((long (n+1) (by omega)).mp (all _ _))⟩
  exact ⟨a,b,short,long,(a.perceived past).trans (b.perceived past).symm,
    across h b.laws a.laws (b.via.trans a.via.symm) b.dates a.dates (b.live w n) finite
      ((long n (by omega)).mpr (Nat.le_refl _))
      (fun yes => Nat.not_le.mpr later ((short n (by omega)).mp yes))⟩

/-- Even given the past of every act, a uniform forecast fails on some
lawful run. This does not imply ignorance among worlds of a fixed run. -/
theorem TwoLives.error {past : ∀ v, clock.time v ≤ now}
    (both : TwoLives clock t m w x now past) (n : Nat) (later : now < n)
    (forecast : (W → Fin (now+1) → X → Act → Prop) → Prop) :
    ∃ c : Run clock t m now, forecast (fun v j => (replay t c.pick).acts (v,j.val)) ≠
      c.scope.present x w n := by
  obtain ⟨a,b,early,late,_⟩ := both n later
  have same (c : Run clock t m now) :
      (fun v (j : Fin (now+1)) => (replay t c.pick).acts (v,j.val)) =
      fun v j => t.acts (v,j.val) := by
    funext v j
    exact congrArg t.acts (c.keep v j.val (Nat.le_of_lt_succ j.isLt))
  by_cases yes : forecast (fun v j => t.acts (v,j.val))
  · refine ⟨a,?_⟩
    rw [same]
    exact fun eq => Nat.not_le.mpr later ((early n (by omega)).mp (eq.mp yes))
  refine ⟨b,?_⟩
  rw [same]
  exact fun eq => yes (eq.mpr ((late n (by omega)).mpr (Nat.le_refl _)))

open EssenceProduction Contribution

/-- II.30 and II.31 share the same test. II.13 supplies the object and
II.A1 its gap. For any other present mode the gap must be established
separately. The prior ideas determine the dates in the original run. -/
theorem lives {p : Production f} {person body : X} {N : Type}
    (h : Ground f) (book : Account p N) (minimal : Irredundant p book.rules)
    (read : Reads book m) (ex : Exercises i q t m) (life : Life p clock w person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ y, Object clock person y → domain y)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (past : ∀ v, clock.time v ≤ clock.time w) :
    (∀ z, Initial clock.occurs part w z ↔ z = i.idea body) ∧
    KnowsDuration q (prior clock.dates body) body w ∧
    TwoLives clock t m w body (clock.time w) past ∧
    ∀ y, ¬ Substance f y → clock.occurs w y → y ≠ body →
      ¬ Object clock person y ∧
      (TwoLives clock t m w y (clock.time w) past ↔ ¬ Unbounded q y) := by
  obtain ⟨only,first,here,_⟩ := II.p13 h book minimal read ex life typed eligible extended a4 a5 free
  have other : ∃ u, u ≠ w := by
    obtain ⟨u,away⟩ := life.away
    exact ⟨u,fun eq => away (eq.symm ▸ life.live)⟩
  have obj := (only _).mpr rfl
  have gap := (clock.presence life.away obj).1.limited
  exact ⟨first,byOthers h laws live clock.dates gap w,
    (gapIff h laws live clock ex other past gap.1 ((clock.objects _ obj.1 w).mpr here)).mpr gap.2,
    fun y mode yes ne => ⟨mt (only y).mp ne,gapIff h laws live clock ex other past mode yes⟩⟩

end Ethica.Proofs.II.EmbodiedDates
