import Ethica.Proofs.AnswerParts
import Ethica.Proofs.PerceptualRange
import Ethica.Proofs.FullAccount

namespace Ethica.Proofs.II
open I ConstitutiveActs ConstituentBody InTheObject PerceptualRange AnswerOrder AnswerParts
  Referral III.EssentialInputs

variable {X A W T Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {part : X → Prop} {clock : Clock i q part} {now v : W} {x person g : X}

namespace MentalAnswers

/-- A completion proposes inputs for the object. It must keep the results
of the tests on the constitutive ideas. Elsewhere it can even be an
assignment that never occurs. -/
def Compatible (clock : Clock i q part) (t : History f (W × T) Act)
    (m : Mechanism f Act K D) (v : W) (u : Table X K D) :=
  ∀ z, part (i.idea z) → u z = Readout t m (v,clock.time v) (i.idea z)

/-- The same test scale at paired, exercised inputs. This compares
individual acts, without reference to the target or to an answer
proposed for it. Agreement on dates alone is weaker. -/
def Calibrated (clock : Clock i q part) (t : History f (W × T) Act)
    (m : Mechanism f Act K D) (v : W) :=
  ∀ z, part (i.idea z) → ∀ a b,
    t.acts (v,clock.time v) z a → t.acts (v,clock.time v) (i.idea z) b → m.test a = m.test b

theorem objectHere (clock : Clock i q part) (active : clock.occurs v (i.idea x)) :
    clock.occurs v x := by
  apply Classical.byContradiction
  intro no
  have gap : Apart q x := ⟨v,clock.time v,no,fun z s => clock.sources z s v⟩
  exact no ((clock.dates.agreement gap.limited v _).mpr active)

/-- II.8 supplies simultaneous exercise. The action law gives unique
test results even where it fails to distinguish acts. -/
theorem calibrationIff (ex : Exercises i q t m) :
    Calibrated clock t m v ↔ Compatible clock t m v (Readout t m (v,clock.time v)) := by
  constructor
  · intro scale z mem
    funext j d
    apply propext
    constructor
    · rintro ⟨a,act,rfl⟩
      have yes := (ex.dates _ _ _).mpr ⟨_,act⟩
      obtain ⟨b,other⟩ := (ex.dates _ _ _).mp
        (clock.entries _ mem v (clock.dates.complete _ _ _ yes))
      exact ⟨b,other,congrFun (scale z mem _ _ act other).symm j⟩
    rintro ⟨b,other,rfl⟩
    obtain ⟨a,act⟩ := (ex.dates _ _ _).mp
      (objectHere clock (v := v) ((ex.dates _ _ _).mpr ⟨_,other⟩))
    exact ⟨a,act,congrFun (scale z mem _ _ act other) j⟩
  intro read z mem a b act other
  funext j
  have hit : Readout t m (v,clock.time v) z j (m.test a j) := ⟨_,act,rfl⟩
  rw [read z mem] at hit
  obtain ⟨c,third,eq⟩ := hit
  exact eq.symm.trans ((((ex.law _ _ _).mp third).2 j).trans
    (((ex.law _ _ _).mp other).2 j).symm)

/-- II.11. An initial act of this mind persists at every living
state. Combining omissions suffices once an initial act is given. -/
theorem persists (thinks : Thinking f clock.occurs person part)
    (reduce : Reduce f clock.occurs person part)
    {y} (init : Initial clock.occurs part now y) : Essential f clock.occurs person part y := by
  refine ⟨init.1.1,fun w => ⟨fun active => (thinks w).mpr ⟨_,init.1.1,active⟩,?_⟩⟩
  intro live
  obtain ⟨u,on,both⟩ := reduce now w ((thinks now).mpr ⟨_,init.1⟩) live
  obtain ⟨z,mem,act⟩ := (thinks u).mp on
  rcases init.2 z ⟨mem,(both z mem act).1⟩ with eq|before
  · exact eq.symm ▸ (both z mem act).2
  exact before.1 w (both z mem act).2

theorem actual (ex : Exercises i q t m) (r : Root f g)
    {a : Act} (act : t.acts (v,clock.time v) x a) (k : K) :
    m.answer g x k (Readout t m (v,clock.time v)) = m.test a k := by
  have eq := ((ex.law _ _ _).mp act).2 k
  rw [r.1.2 _ (t.divine _).1] at eq
  exact eq.symm

/-- Neither global content parallelism nor a test of assent enters
the passage from constitutive sufficiency to correct object answers. -/
theorem accurate (ex : Exercises i q t m) (r : Root f g)
    (scale : Calibrated clock t m v) (enough : Relative m (i.idea x) part)
    {b : Act} (act : t.acts (v,clock.time v) x b)
    {u} (localData : Compatible clock t m v u) (k : K) :
    m.answer g x k u = m.test b k :=
  (down ex.reflects enough g r k u _ (fun z mem =>
    (localData z mem).trans (((calibrationIff ex).mp scale z mem).symm))).trans
      (actual ex r act k)

end MentalAnswers
open MentalAnswers

/-- II.34. The positive act agrees in content by II.32. The constitutive
inputs suffice for the answer in the mind and, via II.9, for the test
at its object. No acceptance or exclusion law is needed. -/
theorem p34 (h : Ground f) (analysis : FiniteAnalysis f (fun _ => True))
    (ex : Exercises i q t m) (thinks : Thinking f clock.occurs person part)
    (reduce : Reduce f clock.occurs person part) (dep : Dependence i clock.occurs part)
    (seen : Perceived clock m now v (i.idea x)) (enough : Relative m (i.idea x) part) :
    (∃ body, Object clock person body ∧
      Happens q m v (clock.time v) (i.idea body) (i.idea x)) ∧
    Agreement i (i.idea x) x ∧
    ∃ g, Root f g ∧ f.inside (i.idea x) g ∧
      ∃ a b, t.acts (v,clock.time v) (i.idea x) a ∧ t.acts (v,clock.time v) x b ∧
      (∀ u : Table X K D, u g = Readout t m (v,clock.time v) g →
        (∀ z, part z → u z = Readout t m (v,clock.time v) z) →
        ∀ k, m.answer g (i.idea x) k u = m.test a k) ∧
      (Calibrated clock t m v → ∀ u, Compatible clock t m v u →
        ∀ k, m.answer g x k u = m.test b k) := by
  obtain ⟨_,y,init,hit⟩ := seen
  have base := persists thinks reduce init
  have name := ConstitutiveActs.idea thinks dep base
  obtain ⟨g,r,all⟩ := II.p32 h i analysis
  obtain ⟨a,ideaAct⟩ := (ex.dates _ _ _).mp hit.1
  obtain ⟨b,act⟩ := (ex.dates _ _ _).mp (objectHere clock (v := v) hit.1)
  refine ⟨⟨i.object y,?_,?_⟩,((all _).2.2 x).mp (.inl (i.faithful x)),
    g,r,(all _).1,a,b,ideaAct,act,?_,fun scale _ localData => accurate ex r scale enough act localData⟩
  · unfold Object; rwa [name]
  · rwa [name]
  exact fun u source same k =>
    (enough g r k u _ source same).trans (actual ex r ideaAct k)

namespace MentalAnswers

/-- Grant the results of all omitted tests consulted for this question.
An answer is ruled out if no completion respecting this information can
still give it. The definition does not compare it to the actual answer. -/
def RuledOut (clock : Clock i q part) (t : History f (W × T) Act)
    (m : Mechanism f Act K D) (v : W) (x : X) (k : K) (d : D) :=
  ∀ u, Compatible clock t m v u →
    (∀ z j, m.uses (z,j) (x,k) → ¬ part (i.idea z) →
      u z j = Readout t m (v,clock.time v) z j) →
    m.answer (t.source (v,clock.time v)) x k u ≠ d

theorem correction (ex : Exercises i q t m) (scale : Calibrated clock t m v)
    (here : clock.occurs v x) (k : K) (d : D) :
    RuledOut clock t m v x k d ↔ ¬ Readout t m (v,clock.time v) x k d := by
  have fits := (calibrationIff ex).mp scale
  constructor
  · rintro no ⟨a,act,rfl⟩
    exact no _ fits (fun _ _ _ _ => rfl) (((ex.law _ _ _).mp act).2 k).symm
  intro wrong u comp fixed eq
  obtain ⟨b,act⟩ := (ex.dates _ _ _).mp here
  apply wrong
  refine ⟨_,act,(((ex.law _ _ _).mp act).2 k).trans (Eq.trans ?_ eq)⟩
  apply m.localAnswer
  intro z j used a
  by_cases mem : part (i.idea z)
  · rw [comp z mem,fits z mem]
  rw [fixed z j used mem]

/-- Each new row in this comparison is taken from the actual exercise.
No finite bound on the whole mechanism is required. -/
def FiniteAt (m : Mechanism f Act K D) (g x : X) (k : K) (a : Table X K D) :=
  ∃ keys : List (X × K), ∀ u : Table X K D, (∀ z j, (z,j) ∈ keys → u z j = a z j) →
    m.answer g x k u = m.answer g x k a

theorem restore {a u : Table X K D} {k : K} (r : Root f g)
    (finite : FiniteAt m g x k a) (diff : m.answer g x k u ≠ m.answer g x k a) :
    ∃ z j, u z j ≠ a z j ∧ sensitive m (z,j) (x,k) ∧
      ∃ before after : Table X K D,
        (∀ y l, before y l = u y l ∨ before y l = a y l) ∧
        (∀ y l, (y,l) ≠ (z,j) → before y l = after y l) ∧
        before z j = u z j ∧ after z j = a z j ∧
        m.answer g x k before ≠ m.answer g x k a ∧ m.answer g x k after = m.answer g x k a := by
  classical
  obtain ⟨keys,fixes⟩ := finite
  let add := fun (s : List (X × K)) y l => if (y,l) ∈ s then a y l else u y l
  have good : m.answer g x k (add keys) = m.answer g x k a :=
    fixes _ (fun y l mem => by simp [add,mem])
  clear fixes
  induction keys with
  | nil => exact (diff (by simpa [add] using good)).elim
  | cons key tail ih =>
    by_cases done : m.answer g x k (add tail) = m.answer g x k a
    · exact ih done
    obtain ⟨z,j⟩ := key
    have same (y l) (ne : (y,l) ≠ (z,j)) :
        add tail y l = add ((z,j)::tail) y l := by simp [add,ne]
    have change : m.answer g x k (add tail) ≠ m.answer g x k (add ((z,j)::tail)) :=
      fun eq => done (eq.trans good)
    have there : add ((z,j)::tail) z j = a z j := by simp [add]
    have ne : add tail z j ≠ a z j := by
      intro eq
      apply change
      congr 1
      funext y l
      by_cases hit : (y,l) = (z,j)
      · cases hit
        exact eq.trans there.symm
      exact same y l hit
    have choice (y l) : add tail y l = u y l ∨ add tail y l = a y l := by
      unfold add; split <;> simp
    have old := (choice z j).resolve_right ne
    exact ⟨z,j,fun eq => ne (old.trans eq),⟨g,r,_,_,same,change⟩,
      _,_,choice,same,old,there,done,good⟩

end MentalAnswers

/-- II.35. The verdict is the result of applying the actual rule to a
proposed completion. Ruling out this verdict by restoring omitted input
tests characterizes error. A finite certificate at this answer isolates
a single indispensable exercise on both sides of the II.9 comparison. -/
theorem p35 (h : Ground f) (analysis : FiniteAnalysis f (fun _ => True))
    (ex : Exercises i q t m) (thinks : Thinking f clock.occurs person part)
    (away : ∃ w, ¬ f.holds w person) (seen : Perceived clock m now v (i.idea x))
    (scale : Calibrated clock t m v) {u} (proposal : Compatible clock t m v u) (k : K) :
    let point := (v,clock.time v)
    let d := m.answer (t.source point) x k u
    (∃ g, Root f g ∧ f.inside (i.idea x) g ∧ f.needs (i.idea x) g ∧
      Agreement i (i.idea x) x ∧ Exhibits i (i.idea x) (i.idea x) ∧
      ¬ ForcesError i (fun y z => y = i.idea z) (Agreement i) (i.idea x) x) ∧
    (¬ Readout t m point x k d ↔ RuledOut clock t m v x k d) ∧
    (¬ Readout t m point x k d → ¬ Relative m (i.idea x) part ∧
      (∃ z j, ¬ part (i.idea z) ∧ m.uses (z,j) (x,k) ∧
        clock.occurs v z ∧ u z j ≠ Readout t m point z j) ∧
      (FiniteAt m (t.source point) x k (Readout t m point) →
        ∃ z j, ¬ part (i.idea z) ∧ u z j ≠ Readout t m point z j ∧
          Happens q m v (clock.time v) z x ∧
          Happens q m v (clock.time v) (i.idea z) (i.idea x))) := by
  intro point d
  obtain ⟨_,y,init,active,j,l,hit⟩ := seen
  obtain ⟨w,absent⟩ := away
  have mode : ¬ Substance f (i.idea x) := fun sub => absent ((thinks w).mpr
    ⟨y,init.1.1,requires ex.dates ex.positive hit w _ (clock.sources _ sub w)⟩)
  obtain ⟨g,r,all⟩ := II.p33 h i analysis
  obtain ⟨inside,need,_,each⟩ := all _ (i.thinking x) mode
  have here := objectHere clock (v := v) active
  obtain ⟨survive,correct,no⟩ := each x (.inl (i.faithful _))
  refine ⟨⟨g,r,inside,need,correct,survive,no⟩,(correction ex scale here k d).symm,?_⟩
  intro wrong
  obtain ⟨b,act⟩ := (ex.dates _ _ _).mp here
  have rt : Root f (t.source point) := (r.1.2 _ (t.divine point).1).symm ▸ r
  have omitted (z j) (ne : u z j ≠ Readout t m point z j) : ¬ part (i.idea z) :=
    fun mem => ne (congrFun ((proposal z mem).trans (((calibrationIff ex).mp scale z mem).symm)) j)
  have diff : m.answer (t.source point) x k u ≠ m.answer (t.source point) x k (Readout t m point) :=
    fun eq => wrong ⟨_,act,(((ex.law _ _ _).mp act).2 k).trans eq.symm⟩
  refine ⟨fun ok => wrong ⟨_,act,(accurate ex rt scale ok act proposal k).symm⟩,?_,?_⟩
  · apply Classical.byContradiction
    intro none
    apply diff
    apply m.localAnswer
    intro z j used a
    have yes := (ex.dates z v _).mpr (ex.positive _ _ _ act k z j used)
    have eq := Classical.byContradiction fun ne => none ⟨z,j,omitted z j ne,used,yes,ne⟩
    rw [eq]
  intro finite
  obtain ⟨z,j,ne,key,_⟩ := restore rt finite diff
  exact ⟨z,j,omitted z j ne,ne,⟨here,_,_,key⟩,active,_,_,reflection ex.reflects key⟩

end Ethica.Proofs.II
