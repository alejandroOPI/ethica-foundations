import Ethica.Proofs.DatedNecessity
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.I
namespace DatedOrder
open DatedNecessity
variable {X A W Point Act K V N : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}
  {p : Production f}

/-- The earlier question may change when an actor goes silent.
Project onto distinct actors before asking where the regress goes. -/
def feeds (m : Mechanism f Act K V) (y x : X) :=
  y ≠ x ∧ Acting.Input m y x

def Crosses (edge : X → X → Prop) (seen : X → Prop) :=
  ∀ s : Nat → X, (∀ n, edge (s (n+1)) (s n)) → ∃ n, seen (s n)

def Recorded (t : History f (W × Point) Act) (m : Mechanism f Act K V) (seen : X → Prop) :=
  ∀ u w v x, seen x → ∀ k z, Readout t m (w,u) x k z → Readout t m (v,u) x k z

def SameDay (q : Scope f Point) (t : History f (W × Point) Act) :=
  ∀ u w v, (∀ x, q.present x w u ↔ q.present x v u) ∧
    t.acts (w,u) = t.acts (v,u) ∧ t.precedes (w,u) = t.precedes (v,u)

theorem meets {seen : X → Prop}
    (cover : Crosses (feeds m) seen) (fixed : Recorded t m seen) (u w v) :
    Meets t m (w,u) (v,u) := by
  intro s path
  obtain ⟨n,hit⟩ := cover (fun n => s (n+1)) fun n => path (n+1)
  exact ⟨n,fun j _ _ => fixed u w v _ hit j⟩

theorem order (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (tracks : TracksOrder t) :
    SameDay q t ↔ ∀ u w v, Meets t m (w,u) (v,u) := by
  obtain ⟨_,_,_,_,_,iffDay⟩ :=
    p29 h p d work.law work.supply work.dates work.separate work.ready work.stop
  constructor
  · intro same u
    apply (iffDay u).mpr
    exact fun w v x => ⟨(same u w v).1 x,congrFun (same u w v).2.1 x⟩
  intro cover u w v
  have every := (iffDay u).mp (cover u) w v
  have eq := funext fun x => (every x).2
  exact ⟨fun x => (every x).1,eq,by rw [tracks,tracks,eq]⟩

theorem sufficient (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (tracks : TracksOrder t) {seen : X → Prop}
    (cover : Crosses (feeds m) seen) (fixed : Recorded t m seen) :
    SameDay q t := (order h p d work tracks).mpr (meets cover fixed)

open Unobserved
variable (edge : X → X → Prop) (seen : X → Prop)

def arrows (i j : X × Unit) := edge i.1 j.1

def survey (i : X × Unit) := seen i.1

theorem projects :
    Crosses edge seen ↔ ∀ x, Covers (arrows edge) (survey seen) x := by
  constructor
  · intro test _ c _ links
    exact test (fun n => (c n).1) links
  intro all s links
  exact all (s 0) (fun n => (s n,())) rfl links

def copy {g : X} (r : Root f g) (start : W) (pick : W → Bool) :
    History f (W × Unit) (Unit → Prop) where
  initial := (start,())
  source _ := g
  divine _ := r.1.1
  present _ _ := True
  acts i := (histories (arrows edge) (survey seen) r).acts (pick i.1)
  event x _ := x
  precedes i := (histories (arrows edge) (survey seen) r).precedes (pick i.1)

def full (f : Frame X A W) : Scope f Unit where
  present _ _ _ := True
  direct _ _ := False
  via _ _ := False

/-- Uniformity is over rules on a fixed graph of external suppliers,
including rules with just one question. To test necessity it suffices
to examine records where every actor is present throughout. The
forward implication for arbitrary gaps is the lemma sufficient. -/
theorem exactness (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (external : ∀ y x, edge y x → y ≠ x)
    (causes : ∀ y x, edge y x → f.cause y x)
    {w v : W} (apart : w ≠ v) :
    Crosses edge seen ↔
      ∀ {P B J D : Type} (q : Scope f P) (t : History f (W × P) B)
        (m : Mechanism f B J D), feeds m = edge → DatedExercise q t m →
        TracksOrder t → (∀ x, Unbounded q x) → Recorded t m seen → SameDay q t := by
  classical
  constructor
  · intro yes P B J D q t m eq work tracks _ fixed
    exact sufficient h p d work tracks (eq.symm ▸ yes) fixed
  intro universal
  obtain ⟨g,r⟩ := root h
  let pick := fun a => decide (a = w)
  let u := copy edge seen r v pick
  have causal : ∀ i j, arrows edge i j → f.cause i.1 j.1 :=
    fun i j => causes _ _
  let l := propagate (arrows edge) (survey seen) causal
  have op := operation p (arrows edge) (survey seen) causal r
  have eq : feeds l = edge := by
    funext y x
    apply propext
    exact ⟨fun ⟨_,_,_,link⟩ => link,fun link => ⟨external _ _ link,(),(),link⟩⟩
  have work : DatedExercise (full f) u l := by
    refine ⟨fun i => op.law (pick i.1),fun _ _ _ _ _ _ _ _ => ⟨_,rfl⟩,
      fun _ _ _ => ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩,op.separate,?_,?_⟩
    · exact fun _ _ _ _ => op.represent _ _ trivial _
    rintro x ⟨chain,links⟩
    exact external x x (links 0) rfl
  have fixed : Recorded u l seen := by
    rintro _ a b x hit j z ⟨c,act,answer⟩
    have no : ¬ escapes (arrows edge) (survey seen) (x,j) :=
      fun esc => hidden _ _ esc hit
    have val (i) : bit (arrows edge) (survey seen) i x j = False :=
      propext ⟨fun yes => no yes.2,False.elim⟩
    change c = bit (arrows edge) (survey seen) (pick a) x at act
    subst c
    exact ⟨_,rfl,(val _).trans ((val _).symm.trans answer)⟩
  have same := (universal _ _ _ eq work (fun _ => rfl) (fun _ _ _ => trivial) fixed () w v).2.1
  intro s path
  apply Classical.byContradiction
  intro none
  have free : escapes (arrows edge) (survey seen) (s 0,()) :=
    ⟨fun n => (s n,()),rfl,fun n => ⟨path n,fun yes => none ⟨n,yes⟩⟩⟩
  have other : bit (arrows edge) (survey seen) (pick w) (s 0) =
      bit (arrows edge) (survey seen) (pick v) (s 0) :=
    (congrFun (congrFun same (s 0)) _).mp rfl
  have wrong := (Iff.of_eq (congrFun other ())).mp ⟨by simp [pick],free⟩
  exact apart (of_decide_eq_true wrong.1).symm

/-- A gap forces a failure of uniformity with no observations.
The competing histories use the same production and graph of external
suppliers. They need not obey the original local law. -/
theorem gapObstruction (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (laws : DatedLaws q) (classify : Acting.Classified q m)
    {x : X} {w v : W} {u : Point} (apart : w ≠ v)
    (gap : ModeWithGap q x) (here : q.present x w u) :
    ∃ (P B J D : Type) (q' : Scope f P) (t' : History f (W × P) B) (m' : Mechanism f B J D),
      feeds m' = feeds m ∧ DatedExercise q' t' m' ∧ TracksOrder t' ∧
      (∀ x, Unbounded q' x) ∧ ¬ SameDay q' t' := by
  obtain ⟨_,_,s,_,_,steps⟩ := p28 h p d work.law work.supply work.dates laws classify
    (work.ready _) gap here
  apply Classical.byContradiction
  intro none
  have causes : ∀ y x, feeds m y x → f.cause y x := by
    rintro y x ⟨_,j,k,edge⟩
    exact m.causal _ _ edge
  have hit := (exactness (feeds m) (fun _ => False) h p d
    (fun _ _ e => e.1) causes apart).mpr (by
      intro P B J D q' t' m' eq ok follows all _
      exact Classical.byContradiction fun bad =>
        none ⟨P,B,J,D,q',t',m',eq,ok,follows,all,bad⟩)
  obtain ⟨n,bad⟩ := hit s fun n => by
    obtain ⟨_,_,edge,_,_,_,j,k,_,use,_⟩ := steps n
    exact ⟨edge.1,j,k,use⟩
  exact bad

end DatedOrder

namespace DatedOrder

open Determination
variable {X A W H Point Act K V N : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}

/-- Test the rule on arbitrary input tables. A question may permit
consultations and yet be settled by the source alone. -/
def Direct (m : Mechanism f Act K V) (i : X × K) :=
  ∀ g u v, m.answer g i.1 i.2 u = m.answer g i.1 i.2 v

theorem coverOfGrounded (base : GroundedTests m) (x) :
    Covers m.uses (Direct m) x :=
  fun c _ path => (base ⟨c,path⟩).elim

/-- Compare two actual exercises. Positive supply lets us follow the
very question whose answer changed, because both suppliers acted.
When one exercise is missing this argument breaks down. -/
theorem sourceDiff {l : History f H Act} (law : Governed l m)
    (supply : ∀ i x a, l.acts i x a → Supplied l m i x)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b)
    {x : X} (cover : Covers m.uses (Direct m) x)
    {i j : H} {a b : Act} (left : l.acts i x a) (right : l.acts j x b)
    (diff : a ≠ b) : l.source i ≠ l.source j := by
  intro same
  let change := fun z : X × K =>
    (∃ c, l.acts i z.1 c) ∧ (∃ c, l.acts j z.1 c) ∧ Varies l m i j z
  have first : ∃ k, change (x,k) := by
    apply Classical.byContradiction
    intro none
    apply diff
    apply separate
    intro k
    have agree : ∀ y, Readout l m i x k y ↔ Readout l m j x k y :=
      Classical.byContradiction fun no => none ⟨k,⟨a,left⟩,⟨b,right⟩,no⟩
    obtain ⟨c,yes,eq⟩ := (agree _).mp ⟨a,left,rfl⟩
    exact eq.symm.trans ((((law _ _ _).mp yes).2 k).trans (((law _ _ _).mp right).2 k).symm)
  let D := {z // change z}
  have step (z : D) : ∃ y : D, m.uses y.val z.val := by
    obtain ⟨one,two,unequal⟩ := z.property
    obtain ⟨y,link,other⟩ := earlierActive law same one two unequal
    obtain ⟨c,does⟩ := one
    obtain ⟨e,acts⟩ := two
    exact ⟨⟨y,supply i _ c does _ _ _ link,supply j _ e acts _ _ _ link,other⟩,link⟩
  obtain ⟨k,hit⟩ := first
  let c := Nat.rec (motive := fun _ => D) ⟨(x,k),hit⟩ (fun _ z => Classical.choose (step z))
  obtain ⟨n,forced⟩ := cover (fun n => (c n).val) rfl fun n => Classical.choose_spec (step (c n))
  obtain ⟨⟨d,does⟩,⟨e,acts⟩,unequal⟩ := (c n).property
  apply unequal
  have fixed {b c' : Act} (lft : l.acts i (c n).val.1 b) (rgt : l.acts j (c n).val.1 c') :
      m.test b (c n).val.2 = m.test c' (c n).val.2 := by
    rw [((law _ _ _).mp lft).2,((law _ _ _).mp rgt).2,same]
    exact forced _ _ _
  exact fun _ => ⟨fun ⟨_,lft,eq⟩ => ⟨e,acts,(fixed lft acts).symm.trans eq⟩,
    fun ⟨_,rgt,eq⟩ => ⟨d,does,(fixed does rgt).trans eq⟩⟩

/-- A history includes each expression at some date. The date is
not prescribed, nor is the action that realizes the expression. -/
def Complete (p : Production f) (q : Scope f Point) :=
  ∀ g x, Divine f g → Follows p g x → ∀ w, ∃ u, q.present x w u

def Occurs (t : History f (W × Point) Act) (w : W) (x : X) (a : Act) :=
  ∃ u, t.acts (w,u) x a

/-- Generate paths after collecting events throughout the history.
Consecutive links need not occur on the same date. -/
def ProductionOrder (t : History f (W × Point) Act) (w : W) :=
  EventOrder f t.event (Occurs t w)

theorem completeIff (h : Ground f) (p : Production f) (work : DatedExercise q t m) :
    Complete p q ↔ ∀ w x, ∃ a, Occurs t w x a := by
  constructor
  · intro full w x
    obtain ⟨g,r,_,range,_⟩ := p16 h p.express
    obtain ⟨u,here⟩ := full g x r.1.1 (range.mp p.articulate x) w
    obtain ⟨a,act⟩ := (work.dates x w u).mp here
    exact ⟨a,u,act⟩
  intro all _ x _ _ w
  obtain ⟨a,u,act⟩ := all w x
  exact ⟨u,(work.dates x w u).mpr ⟨a,act⟩⟩

def Synchronized (q : Scope f Point) (seen : X → Prop) :=
  ∀ u w v x, seen x → q.present x w u → q.present x v u

end DatedOrder

open DatedOrder Determination
variable {X A W Point Act K V N : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}

/-- I.33. Compare the whole productions first. The stronger dated
reading has an additional cost, measurable on any set of actors
meeting every endless chain of external consultations. -/
theorem p33 (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (full : Complete p q)
    (cover : ∀ x, Covers m.uses (Direct m) x) :
    ∃ g, Root f g ∧ Necessary f g ∧
      (∀ x, Follows p g x ∧ ∃ a, ∀ w,
        (∃ u, Directs t m d.makes (w,u) g x a) ∧
        ∀ b, Occurs t w x b ↔ b = a) ∧
      (∀ w v, ProductionOrder t w = ProductionOrder t v) ∧
      (TracksOrder t → ∀ seen, Crosses (feeds m) seen →
        (SameDay q t ↔ Synchronized q seen)) := by
  obtain ⟨g,r,necessary,range,law,_⟩ := p29 h p d work.law work.supply work.dates
    work.separate work.ready work.stop
  have agree {x a b i j} (left : t.acts i x a) (right : t.acts j x b) : a = b :=
    Classical.byContradiction fun diff =>
      sourceDiff work.law work.supply work.separate (cover x) left right diff
        ((r.1.2 _ (t.divine i).1).trans (r.1.2 _ (t.divine j).1).symm)
  have someAct := (completeIff h p work).mp full
  refine ⟨g,r,necessary,?_,?_,?_⟩
  · intro x
    obtain ⟨a,u,act⟩ := someAct t.initial.1 x
    refine ⟨(range x).2.1,a,fun w => ?_⟩
    obtain ⟨b,l,does⟩ := someAct w x
    have eq := agree does act
    subst b
    exact ⟨⟨l,((law w l x).2 a).1.mp does⟩,fun c =>
      ⟨fun ⟨_,other⟩ => agree other act,fun same => same.symm ▸ ⟨l,does⟩⟩⟩
  · intro w v
    have subset (l k : W) (x a) : Occurs t l x a → Occurs t k x a := by
      rintro ⟨u,yes⟩
      obtain ⟨b,i,other⟩ := someAct k x
      exact ⟨i,agree other yes ▸ other⟩
    exact congrArg (EventOrder f t.event) (funext fun x => funext fun a =>
      propext ⟨subset w v x a,subset v w x a⟩)
  intro tracks seen every
  refine ⟨fun same u w v x _ => ((same u w v).1 x).mp,fun sync => ?_⟩
  apply sufficient h p d work tracks every
  rintro u w v x hit k z ⟨a,act,ans⟩
  obtain ⟨b,other⟩ := (work.dates x v u).mp (sync u w v x hit ((work.dates x w u).mpr ⟨a,act⟩))
  exact ⟨b,other,(congrArg (fun c => m.test c k) (agree other act)).trans ans⟩

end Ethica.Proofs.I
