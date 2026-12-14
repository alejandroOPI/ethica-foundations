import Ethica.Proofs.ActingPredecessors

namespace Ethica.Proofs.I

open Determination Cancellation

variable {X A W H Point Act K V N : Type} {f : Frame X A W}
  {m : Mechanism f Act K V}

/-- The pointwise laws used in I.29. No action is required at
a date of absence, and no agreement across histories is required. -/
structure DatedExercise (q : Scope f Point) (t : History f (W × Point) Act)
    (m : Mechanism f Act K V) : Prop where
  law : Governed t m
  supply : ∀ i x a, t.acts i x a → Supplied t m i x
  dates : Acting.Dates q t
  separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b
  ready : ∀ i x a, t.acts i x a → Ready t m i x
  stop : ∀ x, Terminates m.uses x

namespace DatedNecessity

variable {t : History f H Act} {w v : H} {x : X}

/-- On each endless chain of external consultations, at least one
link retains all the reports it supplied. The recipient need not
retain its own action for the link to pass this test. -/
def Meets (t : History f H Act) (m : Mechanism f Act K V) (w v : H) :=
  ∀ s : Nat → X, (∀ n, s (n+1) ≠ s n ∧ Acting.Input m (s (n+1)) (s n)) →
    ∃ n, ∀ j k, m.uses (s (n+1),j) (s n,k) →
      ∀ z, Readout t m w (s (n+1)) j z → Readout t m v (s (n+1)) j z

/-- A change in the reports of others costs an actual lost answer.
Positive supply excludes a previously empty position. The law
ensures agreement of all actions on the test in either record. -/
theorem changed (law : Governed t m) (supplied : Supplied t m w x)
    (diff : ¬ Outside t m w v x) :
    ∃ y j k b, y ≠ x ∧ m.uses (y,j) (x,k) ∧ f.cause y x ∧
      t.acts w y b ∧ ¬ Readout t m v y j (m.test b j) := by
  apply Classical.byContradiction
  intro none
  apply diff
  intro k y j uses other z
  obtain ⟨b,act⟩ := supplied k y j uses
  have ok : Readout t m v y j (m.test b j) := by
    apply Classical.byContradiction
    exact fun no => none ⟨y,j,k,b,other,uses,m.causal _ _ uses,act,no⟩
  obtain ⟨c,next,eq⟩ := ok
  have agree {u : H} {d e : Act} (one : t.acts u y d) (two : t.acts u y e) :
      m.test d j = m.test e j :=
    (((law _ _ _).mp one).2 j).trans (((law _ _ _).mp two).2 j).symm
  constructor
  · rintro ⟨d,atw,ans⟩
    exact ⟨c,next,eq.trans ((agree act atw).trans ans)⟩
  · rintro ⟨d,atv,ans⟩
    exact ⟨b,act,eq.symm.trans ((agree next atv).trans ans)⟩

/-- Starting with any lost action, continue through exercised external
inputs. The next test at a supplier need not be the question it answered.
It may have gone silent, making a different question decisive. -/
theorem regress (law : Governed t m)
    (positive : ∀ y b, t.acts w y b → Supplied t m w y)
    (retain : ∀ y b, t.acts w y b → Outside t m w v y → t.acts v y b)
    {a : Act} (act : t.acts w x a) (gone : ¬ t.acts v x a) :
    ∃ s : Nat → X, s 0 = x ∧ ∀ n, s (n+1) ≠ s n ∧
      ∃ j k b, m.uses (s (n+1),j) (s n,k) ∧ t.acts w (s (n+1)) b ∧
        ¬ Readout t m v (s (n+1)) j (m.test b j) := by
  let D := {z : X × Act // t.acts w z.1 z.2 ∧ ¬ t.acts v z.1 z.2}
  have step (z : D) : ∃ y : D, y.val.1 ≠ z.val.1 ∧ ∃ j k, m.uses (y.val.1,j) (z.val.1,k) ∧
      ¬ Readout t m v y.val.1 j (m.test y.val.2 j) := by
    have diff := fun ok => z.property.2 (retain _ _ z.property.1 ok)
    obtain ⟨y,j,k,b,other,edge,_,does,no⟩ := changed law (positive _ _ z.property.1) diff
    exact ⟨⟨(y,b),does,fun yes => no ⟨b,yes,rfl⟩⟩,other,j,k,edge,no⟩
  let s := Nat.rec (motive := fun _ => D) ⟨(x,a),act,gone⟩ (fun _ z => Classical.choose (step z))
  refine ⟨fun n => (s n).val.1,rfl,fun n => ?_⟩
  obtain ⟨other,j,k,edge,no⟩ := Classical.choose_spec (step (s n))
  exact ⟨other,j,k,_,edge,(s (n+1)).property.1,no⟩

theorem meetsIff (law : Governed t m)
    (positive : ∀ y b, t.acts w y b → Supplied t m w y)
    (retain : ∀ y b, t.acts w y b → Outside t m w v y → t.acts v y b) :
    Meets t m w v ↔ ∀ x a, t.acts w x a → t.acts v x a := by
  constructor
  · intro cover y b act
    apply Classical.byContradiction
    intro lost
    obtain ⟨s,_,chain⟩ := regress law positive retain act lost
    obtain ⟨n,kept⟩ := cover s fun i => by
      obtain ⟨ne,j,k,_,edge,_⟩ := chain i
      exact ⟨ne,j,k,edge⟩
    obtain ⟨_,j,k,c,edge,yes,no⟩ := chain n
    exact no (kept j k edge _ ⟨c,yes,rfl⟩)
  · intro all s _
    refine ⟨0,fun _ _ _ _ => ?_⟩
    rintro ⟨b,act,test⟩
    exact ⟨b,all _ _ act,test⟩

/-- A structural way to discharge the comparison. The region allowed
to vary has decreasing ranks upstream. No rank is required outside it. -/
theorem ranked (free : X → Prop) (rank : X → Nat)
    (decrease : ∀ y x, free y → free x → y ≠ x → Acting.Input m y x → rank y < rank x)
    (fixed : ∀ y, ¬ free y → ∀ j z, Readout t m w y j z → Readout t m v y j z) :
    Meets t m w v := by
  intro s chain
  have boundary : ∃ n, ¬ free (s (n+1)) := by
    apply Classical.byContradiction
    intro no
    have inside (n : Nat) : free (s (n+1)) := Classical.byContradiction fun out => no ⟨n,out⟩
    have bound (n : Nat) : rank (s (n+1)) + n ≤ rank (s 1) := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have lt := decrease _ _ (inside (n+1)) (inside n) (chain (n+1)).1 (chain (n+1)).2
        omega
    have bad := bound (rank (s 1) + 1)
    omega
  obtain ⟨n,out⟩ := boundary
  exact ⟨n,fun j _ _ => fixed _ out j⟩

end DatedNecessity

open DatedNecessity

variable {t : History f (W × Point) Act} {q : Scope f Point}

/-- I.29. Determine existence and action at a date. Distinguish
the impossibility of self-cancellation from invariance over histories.
The latter is characterized by a condition on external contributions. -/
theorem p29 (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (law : Governed t m) (positive : ∀ i x a, t.acts i x a → Supplied t m i x)
    (dates : Acting.Dates q t)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b)
    (ready : ∀ i x a, t.acts i x a → Ready t m i x)
    (stop : ∀ x, Terminates m.uses x) :
    ∃ g, Root f g ∧ Necessary f g ∧ (∀ x, f.inside x g ∧ Follows p g x ∧ f.cause g x) ∧
      (∀ w u x, (q.present x w u ↔ ∃ a, Directs t m d.makes (w,u) g x a ∧
          ∀ b, Directs t m d.makes (w,u) g x b → b = a) ∧
        ∀ a, (t.acts (w,u) x a ↔ Directs t m d.makes (w,u) g x a) ∧
          (¬ Directs t m d.makes (w,u) g x a → ¬ Determines t (w,u) x x a) ∧
          (Directs t m d.makes (w,u) g x a → ∀ v, Outside t m (w,u) (v,u) x →
            Determines t (v,u) g x a)) ∧
      ∀ u, (∀ w v, Meets t m (w,u) (v,u)) ↔
        ∀ w v x, (q.present x w u ↔ q.present x v u) ∧ t.acts (w,u) x = t.acts (v,u) x := by
  obtain ⟨g,r,all⟩ := p26 h p d law positive
  obtain ⟨z,rz,necessary,range,_⟩ := p16 h p.express
  rw [r.1.2 _ rz.1.1.1] at necessary range
  have transfer (i j x a) (given : Directs t m d.makes i g x a) (outside : Outside t m i j x) :
      Determines t j g x a := by
    have same := (r.1.2 _ (t.divine i).1).trans (r.1.2 _ (t.divine j).1).symm
    exact p27 law ((all i x a).2.1 given) same outside (ready _ _ _ ((all i x a).1.mpr given)) (stop x)
  refine ⟨g,r,necessary,fun x => ?_,fun w u x => ⟨?_,fun a =>
    ⟨(all _ _ _).1,(all _ _ _).2.2,fun given v => transfer _ (v,u) _ _ given⟩⟩,fun u => ?_⟩
  · have follows := range.mp p.articulate x
    obtain ⟨a,has,express⟩ := follows
    exact ⟨(r.2 x).1,⟨a,has,express⟩,p.efficacy _ _ a r.1.1.1 has express⟩
  · rw [dates x w u]
    constructor
    · rintro ⟨a,act⟩
      have given := (all _ _ _).1.mp act
      exact ⟨a,given,fun b also => separate b a fun k =>
        ((also.2.2 k).2).trans (given.2.2 k).2.symm⟩
    exact fun ⟨a,given,_⟩ => ⟨a,(all _ _ _).1.mpr given⟩
  · have comparison (w v : W) := meetsIff (w := (w,u)) (v := (v,u)) law (positive _)
      (fun x a act out => (transfer _ _ x a ((all _ _ _).1.mp act) out).1)
    constructor
    · intro cover w v x
      have eq := funext fun a => propext
        (Iff.intro ((comparison w v).mp (cover w v) x a) ((comparison v w).mp (cover v w) x a))
      exact ⟨by rw [dates,dates,eq],eq⟩
    intro stable w v
    exact (comparison w v).mpr fun x _ => by rw [(stable w v x).2]; exact id

end Ethica.Proofs.I

namespace Ethica.Proofs.I.DatedNecessity

open Determination Cancellation

variable {X A W Point Act K V N : Type} {f : Frame X A W}
  {t : History f (W × Point) Act} {m : Mechanism f Act K V} {q : Scope f Point}

/-- Copy the whole causal situation at a point. All subjects use
the same selection. No claim is made about preserving temporal order. -/
def reindex (t : History f (W × Point) Act) (pick : W × Point → W × Point) :
    History f (W × Point) Act :=
  { t with
    source i := t.source (pick i)
    divine i := t.divine (pick i)
    present i := t.present (pick i)
    acts i := t.acts (pick i)
    precedes i := t.precedes (pick i) }

def calendar (q : Scope f Point) (pick : W × Point → W × Point) : Scope f Point :=
  { q with present x w u := q.present x (pick (w,u)).1 (pick (w,u)).2 }

/-- Even the transmission laws of I.28 are pointwise. -/
theorem redate (h : Ground f) (laws : DatedLaws q) (pick : W × Point → W × Point) :
    DatedLaws (calendar q pick) where
  absolute _ _ _ _ direct _ _ _ _ := (p21 h q direct).2.2 laws _ _
  transmits y x via _ _ := laws.transmits y x via _ _

/-- If comparisons are to be licensed solely by the pointwise
premises, every reindexing is admissible. In two or more worlds
the path criterion then holds uniformly exactly when even different
dates agree on existence and action. A single dated gap obstructs it. -/
theorem uniformIff (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (law : Governed t m) (positive : ∀ i x a, t.acts i x a → Supplied t m i x)
    (dates : Acting.Dates q t)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b)
    (ready : ∀ i x a, t.acts i x a → Ready t m i x)
    (stop : ∀ x, Terminates m.uses x) {w v : W} (different : w ≠ v) :
    (∀ pick u l r, Meets (reindex t pick) m (l,u) (r,u)) ↔
      ∀ i j : W × Point, ∀ x,
        (q.present x i.1 i.2 ↔ q.present x j.1 j.2) ∧ t.acts i x = t.acts j x := by
  classical
  have test (pick : W × Point → W × Point) (u) :
      (∀ l r, Meets (reindex t pick) m (l,u) (r,u)) ↔
      ∀ l r x, ((calendar q pick).present x l u ↔ (calendar q pick).present x r u) ∧
        (reindex t pick).acts (l,u) x = (reindex t pick).acts (r,u) x := by
    obtain ⟨_,_,_,_,_,global⟩ := p29 (t := reindex t pick) (q := calendar q pick) (m := m)
      h p d (fun i => law (pick i)) (fun i => positive (pick i))
      (fun x l k => dates x (pick (l,k)).1 (pick (l,k)).2) separate
      (fun i => ready (pick i)) stop
    exact global u
  constructor
  · intro every i j x
    let pick : W × Point → W × Point := fun k => if k.1 = w then i else j
    have eq := (test pick i.2).mp (every pick i.2) w v x
    simpa [calendar,reindex,pick,Ne.symm different] using eq
  exact fun agree pick u => (test pick u).mpr fun l r => agree (pick (l,u)) (pick (r,u))

end Ethica.Proofs.I.DatedNecessity
