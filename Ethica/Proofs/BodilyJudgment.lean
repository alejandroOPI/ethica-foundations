import Ethica.Proofs.SharedSource
import Ethica.Proofs.JointVerdict

namespace Ethica.Proofs.II.BodilyJudgment
open I I.Cancellation I.Determination I.DatedOrder JointFoundation PrivationTests
open AnswerOrder

/-- Remove the premature entry of 1 and admit all strictly higher
modal suppliers for transmission.
All modes now have the same two dates and the diagonal reads the
actual state, even at 1. The choice is forced on the diagonal. -/
def dates : Scope F Bool where
  present x _ t := x = 0 ∨ t = true
  direct := calendar.direct
  via y x := 0 < x ∧ x < y

theorem repair (x : Nat) (w t : Bool) :
    (dates.present x w w ↔ F.holds w x) ∧
    (calendar.present x w t ∧ ¬ dates.present x w t ↔ x = 1 ∧ t = false) ∧
    (dates.present x w t → calendar.present x w t) := by
  refine ⟨Iff.rfl,?_⟩
  change ((x ≤ 1 ∨ t = true ∨ (false = true ∧ 3 ≤ x)) ∧ ¬ (x = 0 ∨ t = true) ↔ _) ∧ _
  constructor
  · cases t <;> simp <;> omega
  rintro (rfl|h)
  · exact .inl (by decide)
  exact .inr (.inl h)

theorem laws : DatedLaws dates := by
  refine ⟨fun _ _ _ _ bad => bad.elim,?_⟩
  rintro y x ⟨pos,lt⟩ _ _ (bad|yes)
  · omega
  exact .inr yes

/-- The existing names are observable. A comparison at the subject
reports whether the contributing name is the near measurement.
The last test records the reply to the question for this topic. -/
inductive Key where
  | name
  | check
  | report (topic : Nat)
  | reply

structure Act where
  name : Nat
  report : Nat → Prop
  reply : Prop

abbrev Value := Nat ⊕ Prop
abbrev Inputs := Table Nat Key Value

def test (a : Act) : Key → Value
  | .name | .check => .inl a.name
  | .report x => .inr (a.report x)
  | .reply => .inr a.reply

/-- The name and check must agree for an act to exist. Every
non-source exercise requires a simultaneous supply from every cause. -/
def supplied (x : Nat) (u : Inputs) : Prop :=
  x = 0 ∨ ∀ y, F.cause y x → ∃ a, u y .name a

def report (x q : Nat) (u : Inputs) :=
  F.cause (sight.idea q) x ∧ u (sight.idea q) .name (.inl (sight.idea 8))

def reply (x : Nat) (u : Inputs) :=
  (x = 0 ∧ u 0 .name (.inl 0)) ∨
  (F.cause viewer.mind x ∧ u viewer.mind (.report x) (.inr True))

def reads (a b : Nat × Key) : Prop :=
  F.cause a.1 b.1 ∧ match b.2 with
  | .name => False
  | .check => a.2 = .name
  | .report q => a = (sight.idea q,.name)
  | .reply => (b.1 = 0 ∧ a = (0,.name)) ∨ a = (viewer.mind,.report b.1)

open Classical in
noncomputable def answer (x : Nat) (k : Key) (u : Inputs) : Value :=
  match k with
  | .name => .inl x
  | .check => .inl (if supplied x u then x else x+1)
  | .report q => .inr (report x q u)
  | .reply => .inr (reply x u)

noncomputable def mechanism : Mechanism F Act Key Value where
  enabled _ _ := True
  test := test
  uses := reads
  causal _ _ h := h.1
  answer _ := answer
  localAnswer := by
    intro _ x k u v same
    cases k with
    | name => rfl
    | check =>
      have iff : supplied x u ↔ supplied x v := by
        apply or_congr Iff.rfl
        exact forall_congr' fun y => forall_congr' fun edge =>
          exists_congr fun a => same y .name ⟨edge,rfl⟩ a
      by_cases live : supplied x u
      · simp [answer,live,iff.mp live]
      simp [answer,live,mt iff.mpr live]
    | report q =>
      apply congrArg Sum.inr
      apply propext
      exact ⟨fun ⟨edge,a⟩ => ⟨edge,(same _ _ ⟨edge,rfl⟩ _).mp a⟩,
        fun ⟨edge,a⟩ => ⟨edge,(same _ _ ⟨edge,rfl⟩ _).mpr a⟩⟩
    | reply =>
      apply congrArg Sum.inr
      apply propext
      apply or_congr
      · by_cases eq : x = 0
        · subst x
          exact and_congr Iff.rfl (same _ _ ⟨.inl rfl,.inl ⟨rfl,rfl⟩⟩ _)
        exact iff_of_false (fun h => eq h.1) (fun h => eq h.1)
      exact ⟨fun ⟨edge,a⟩ => ⟨edge,(same _ _ ⟨edge,.inr rfl⟩ _).mp a⟩,
        fun ⟨edge,a⟩ => ⟨edge,(same _ _ ⟨edge,.inr rfl⟩ _).mpr a⟩⟩

/-- Actual answers are evaluated in order from the supplied names,
then reports, then replies. No sign is assigned in the act schedule. -/
def labels (t : Bool) : Inputs := fun x _ a => (x = 0 ∨ t = true) ∧ Sum.inl x = a
def reports (t : Bool) : Inputs := fun x k a =>
  match k with
  | .report q => (x = 0 ∨ t = true) ∧ Sum.inr (report x q (labels t)) = a
  | _ => labels t x k a

def output (t : Bool) (x : Nat) : Act :=
  ⟨x,fun q => report x q (labels t),reply x (reports t)⟩

def occurs (i : Bool × Bool) (x : Nat) (a : Act) :=
  dates.present x i.1 i.2 ∧ a = output i.2 x

def series : History F (Bool × Bool) Act where
  initial := (true,true)
  source _ := 0
  divine _ := rooted.1.1
  present i x := dates.present x i.1 i.2
  acts := occurs
  event x _ := x
  precedes i := EventOrder F (fun x _ => x) (occurs i)

theorem separate (a b : Act) (equal : ∀ k, test a k = test b k) : a = b := by
  have l := Sum.inl.inj (equal .name)
  have r := funext fun q => Sum.inr.inj (equal (.report q))
  have h := Sum.inr.inj (equal .reply)
  cases a; cases b
  simp_all [test]

theorem fit (x : Nat) (u : Inputs) (a : Act) :
    (∀ k, test a k = answer x k u) ↔
    supplied x u ∧ a = ⟨x,fun q => report x q u,reply x u⟩ := by
  constructor
  · intro h
    have live : supplied x u := by
      apply Classical.byContradiction
      intro bad
      have eq := (h .name).symm.trans ((show test a .name = test a .check from rfl).trans (h .check))
      simp [answer,bad] at eq
    refine ⟨live,separate _ _ (fun k => (h k).trans ?_)⟩
    cases k <;> simp [test,answer,live]
  rintro ⟨live,rfl⟩ k
  cases k <;> simp [test,answer,live]

theorem actual (i : Bool × Bool) (x : Nat) (k : Key) (z : Value) :
    Readout series mechanism i x k z ↔
      dates.present x i.1 i.2 ∧ test (output i.2 x) k = z := by
  exact ⟨fun ⟨a,⟨here,eq⟩,yes⟩ => ⟨here,eq ▸ yes⟩,fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

theorem available (i : Bool × Bool) (x : Nat) :
    supplied x (Readout series mechanism i) ↔ dates.present x i.1 i.2 := by
  constructor
  · rintro (rfl|all)
    · exact .inl rfl
    by_cases zero : x = 0
    · exact .inl zero
    obtain ⟨z,yes⟩ := all (x+1) (.inr ⟨zero,Nat.lt_succ_self _⟩)
    exact .inr (((actual _ _ _ _).mp yes).1.resolve_left (Nat.succ_ne_zero _))
  rintro (rfl|live)
  · exact .inl rfl
  exact .inr fun y _ => ⟨_,(actual _ _ _ _).mpr ⟨.inr live,rfl⟩⟩

theorem law : Governed series mechanism := by
  intro i x a
  change (dates.present x i.1 i.2 ∧ a = output i.2 x) ↔
    True ∧ ∀ k, test a k = answer x k (Readout series mechanism i)
  rw [true_and,fit,available]
  have r (q) : report x q (Readout series mechanism i) = report x q (labels i.2) :=
    propext (and_congr Iff.rfl (actual _ _ _ _))
  have s : reply x (Readout series mechanism i) = reply x (reports i.2) :=
    propext (or_congr (and_congr Iff.rfl (actual _ _ _ _)) (and_congr Iff.rfl (actual _ _ _ _)))
  rw [funext r,s]
  exact Iff.rfl

theorem coactive (i : Bool × Bool) (x y : Nat) (here : dates.present x i.1 i.2)
    (edge : F.cause y x) : dates.present y i.1 i.2 := by
  rcases here with rfl | live
  · exact .inl (edge.resolve_right (fun bad => bad.1 rfl))
  exact .inr live

theorem bounded (a b : Nat × Key) (edge : reads a b) :
    a.2 ≠ .reply ∧ a.2 ≠ .check ∧ (b.2 ≠ .reply → a.2 = .name) := by
  rcases a with ⟨x,j⟩
  rcases b with ⟨y,k⟩
  cases k <;> simp [reads] at edge ⊢
  all_goals grind

theorem stop : ¬ ∃ c : Nat → Nat × Key, ∀ n, mechanism.uses (c (n+1)) (c n) := by
  rintro ⟨c,e⟩
  have start : (c 2).2 = .name := (bounded _ _ (e 1)).2.2 (bounded _ _ (e 0)).1
  have bad := (show reads (c 3) (c 2) from e 2).2
  rw [start] at bad
  exact bad

theorem work : DatedExercise dates series mechanism where
  law := law
  supply i x a hit _ y _ edge := ⟨_,coactive i x y hit.1 edge.1,rfl⟩
  dates _ _ _ := ⟨fun yes => ⟨_,yes,rfl⟩,fun ⟨_,act⟩ => act.1⟩
  separate := separate
  ready := by
    intro i x a hit
    have ok : supplied x (erased series mechanism i x) := by
      by_cases zero : x = 0
      · exact .inl zero
      refine .inr fun y edge => ⟨_,?_,(actual _ _ _ _).mpr ⟨coactive i x y hit.1 edge,rfl⟩⟩
      rintro rfl
      exact Nat.lt_irrefl _ ((edge.resolve_left zero).2)
    exact ⟨_,(fit _ _ _).mpr ⟨ok,rfl⟩⟩
  stop x := fun ⟨c,e⟩ => stop ⟨fun n => (x,c n),e⟩

/-- Intervene on the live table by removing just one name.
The perturbed table need not itself be a realizable history. -/
def live : Inputs := Readout series mechanism (true,true)
def remove (y : Nat) : Inputs := fun z j a => (z,j) ≠ (y,.name) ∧ live z j a

theorem deletion (y x : Nat) (edge : F.cause y x) :
    ∃ k, answer x k live ≠ answer x k (remove y) := by
  by_cases zero : x = 0
  · subst x
    have eq := edge.resolve_right (fun bad => bad.1 rfl)
    subst y
    refine ⟨.reply,fun eq => ?_⟩
    have no : reply 0 live = reply 0 (remove 0) := Sum.inr.inj eq
    have yes : reply 0 live := .inl ⟨rfl,(actual _ _ _ _).mpr ⟨.inl rfl,rfl⟩⟩
    rcases no.mp yes with ⟨_,bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    exact (by decide : viewer.mind ≠ 0) (bad.resolve_right (fun b => b.1 rfl))
  have yes : supplied x live := (available _ _).mpr (.inr rfl)
  have no : ¬ supplied x (remove y) := by
    rintro (eq|all)
    · exact zero eq
    obtain ⟨_,ne,_⟩ := all y edge
    exact ne rfl
  refine ⟨.check,?_⟩
  simp [answer,yes,no]

theorem effective : Effective mechanism := by
  intro y x edge
  obtain ⟨k,ne⟩ := deletion y x edge
  exact ⟨.name,k,0,rooted,live,remove y,fun z j other =>
    funext fun a => propext (and_iff_right other).symm,ne⟩

/-- A real gap is incompatible with consulting the source directly
under the classification premise used by the I.28 regress proof.
A single effective source edge suffices. -/
theorem sourceGap {X A W T B K D : Type} {f : Frame X A W} {q : Scope f T}
    (h : Ground f) (p : Production f) (calendarLaw : DatedLaws q)
    {x : X} (missing : ModeWithGap q x)
    {m : Mechanism f B K D} (eff : Effective m) : ¬ Acting.Classified q m := by
  intro classify
  obtain ⟨g,rt,all⟩ := I.p18 h p
  obtain ⟨j,k,hit⟩ := eff g x (all x).1
  have ne : g ≠ x := fun eq => missing.1 (eq ▸ rt.1.1.1)
  rcases classify _ _ ne ⟨j,k,III.EssentialInputs.necessary hit⟩ with ⟨a,direct⟩ | other
  · exact missing.2 ((I.p21 h q direct).2.2 calendarLaw)
  exact other.1 rt.1.1.1

theorem gap (x : Nat) (nonzero : x ≠ 0) : ModeWithGap dates x :=
  ⟨fun s => nonzero (Tests.sole _ s),
    fun all => nonzero ((all false false).resolve_right Bool.false_ne_true)⟩

theorem unified :
    SharedSource.Paired literal mechanism ∧ Effective mechanism ∧
    ModeIdentity.Parallel literal ∧ ¬ Acting.Classified dates mechanism ∧
    (∀ w v, ProductionOrder series w = ProductionOrder series v) ∧
    ∀ x, ∃ a, ∀ w b, Occurs series w x b ↔ b = a := by
  have complete : Complete production dates := fun _ _ _ _ _ => ⟨true,.inr rfl⟩
  obtain ⟨_,_,_,all,order,_⟩ := I.p33 foundation production account work complete
    (fun _ => coverOfGrounded stop _)
  refine ⟨SharedSource.literalLaw _,effective,readingsDiffer.2.2.2.1,
    sourceGap foundation production laws (gap 4 (by decide)) effective,order,fun x => ?_⟩
  obtain ⟨a,yes⟩ := (all x).2
  exact ⟨a,fun w => (yes w).2⟩

section Variations
open Acting
variable {X A W T B K D : Type} {f : Frame X A W} {q : Scope f T}
  {t : History f (W × T) B} {m : Mechanism f B K D}

/-- Only inputs that can distinguish the two dates have to mediate.
A constant supplier can be indispensable under intervention without
being responsible for a difference between actual dates. -/
def Varying (q : Scope f T) (t : History f (W × T) B) (m : Mechanism f B K D) :=
  ∀ i v x y j k, m.uses (y,j) (x,k) → y ≠ x →
    (¬ ∀ z, Readout t m i y j z ↔ Readout t m v y j z) →
      ¬ Substance f y ∧ q.via y x

theorem changedOrigin (h : Ground f) (exercise : DatedExercise q t m)
    (day : DatedLaws q) (changes : Varying q t m) (w : W) (u : T) (v : W × T) :
    OriginOn (consulted q m) (Lost q w u v) := by
  intro x _ lost
  obtain ⟨a,act⟩ := (exercise.dates x w u).mp lost.1
  obtain ⟨g,r⟩ := I.root h
  have same := (r.1.2 _ (t.divine (w,u)).1).trans (r.1.2 _ (t.divine v).1).symm
  apply Classical.byContradiction
  intro none
  apply lost.2
  apply (exercise.dates x v.1 v.2).mpr
  apply stillActs exercise.law act same _ (exercise.ready _ _ _ act)
  intro k y j edge other
  apply Classical.byContradiction
  intro diff
  obtain ⟨mode,via⟩ := changes _ _ _ _ _ _ edge other diff
  have atStart := (exercise.dates y w u).mpr (exercise.supply _ _ _ act k y j edge)
  exact none (.inr ⟨y,⟨other,mode,⟨via,j,k,edge⟩,m.causal _ _ edge⟩,atStart,
    fun yes => lost.2 (day.transmits _ _ via _ _ yes)⟩)

end Variations

theorem varying : Varying dates series mechanism := by
  intro i v x y j k edge _ diff
  rcases edge.1 with zero | ⟨ne,lt⟩
  · change y = 0 at zero
    subst y
    apply False.elim
    apply diff
    intro z
    rw [actual,actual]
    have same : output i.2 0 = output v.2 0 := by
      have one := unified.2.2.2.2.2 0
      obtain ⟨b,all⟩ := one
      exact ((all i.1 _).mp ⟨i.2,.inl rfl,rfl⟩).trans
        ((all v.1 _).mp ⟨v.2,.inl rfl,rfl⟩).symm
    rw [same]
    exact and_congr (iff_of_true (.inl rfl) (.inl rfl)) Iff.rfl
  change x < y at lt
  exact ⟨fun sub => (by omega : y ≠ 0) (Tests.sole _ sub),Nat.pos_of_ne_zero ne,lt⟩

/-- Recover the exercised chain for every mode. The narrower
variation test is derived for this mechanism, not postulated. -/
theorem predecessors (x : Nat) (mode : x ≠ 0) (w : Bool) :
    ∃ s : Nat → Nat, s 0 = x ∧ Function.Injective s ∧ RegressLaws dates s ∧
      ∀ n, ModeWithGap dates (s n) ∧ Link dates (s (n+1)) (s n) ∧
        ∃ j k z, mechanism.uses (s (n+1),j) (s n,k) ∧
          From series mechanism account.makes (w,true) 0 (s (n+1)) j z := by
  have origin := changedOrigin foundation work laws varying w true (w,false)
  obtain ⟨s,start,kept,steps,_⟩ := regressFromOrigin foundation _ (Acting.restrict laws mechanism)
    origin (x := x) (gap x mode) ⟨.inr rfl,fun absent => mode (absent.resolve_right Bool.false_ne_true)⟩
  have links (n) : Link dates (s (n+1)) (s n) := by
    obtain ⟨ne,ns,⟨via,_⟩,cause⟩ := (steps n).2
    exact ⟨ne,ns,via,cause⟩
  have lt (i j : Nat) (le : i < j) : s i < s j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step : s j < s (j+1) := (links j).2.2.1.2
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with eq | smaller
      · exact eq.symm ▸ step
      exact Nat.lt_trans (ih smaller) step
  have inj : Function.Injective s := by
    intro i j eq
    by_cases left : i < j
    · exact False.elim ((Nat.ne_of_lt (lt _ _ left)) eq)
    by_cases right : j < i
    · exact False.elim ((Nat.ne_of_lt (lt _ _ right)) eq.symm)
    omega
  obtain ⟨g,rt,all⟩ := I.p26 foundation production account work.law work.supply
  rw [rooted.1.2 _ rt.1.1.1] at all
  refine ⟨s,start,inj,traceRegress foundation laws links,fun n => ?_⟩
  obtain ⟨j,k,edge⟩ := (steps n).2.2.2.1.2
  obtain ⟨a,act⟩ := (work.dates _ w true).mp (kept n).1
  obtain ⟨z,yes⟩ := ((((all _ _ _).1.mp act).2.2 k).1 _ _ edge).2
  exact ⟨(steps n).1,links n,j,k,z,edge,yes⟩

/-- At a live date the comparison at any recipient with the specified
input is exact. The choice of 8 as the near name belongs to the law. -/
theorem comparison (x q : Nat) (w : Bool) {a : Act}
    (hit : series.acts (w,true) x a) (edge : F.cause (sight.idea q) x) :
    a.report q ↔ q = 8 := by
  obtain ⟨_,rfl⟩ := hit
  constructor
  · rintro ⟨_,_,same⟩
    have eq : sight.idea q = sight.idea 8 := Sum.inl.inj same
    exact (sight.faithful _).symm.trans ((congrArg sight.object eq).trans (sight.faithful _))
  rintro rfl
  exact ⟨edge,.inr rfl,rfl⟩

theorem polarity {x : Nat} (pos : 0 < x) {i : Bool × Bool} {a : Act}
    (hit : series.acts i x a) : a.reply ↔ x = 8 := by
  obtain ⟨here,rfl⟩ := hit
  have day : i.2 = true := here.resolve_left (Nat.ne_of_gt pos)
  change (output i.2 x).reply ↔ _
  rw [day]
  constructor
  · rintro (⟨zero,_⟩ | ⟨_,_,eq⟩)
    · exact False.elim ((Nat.ne_of_gt pos) zero)
    have yes : report viewer.mind x (labels true) := (Sum.inr.inj eq).mpr trivial
    have same : sight.idea x = sight.idea 8 := Sum.inl.inj yes.2.2
    exact (sight.faithful _).symm.trans ((congrArg sight.object same).trans (sight.faithful _))
  rintro rfl
  have yes : report viewer.mind 8 (labels true) :=
    ⟨.inr ⟨by decide,show 15 < 27 by decide⟩,.inr rfl,rfl⟩
  exact .inr ⟨.inr ⟨by decide,show 8 < 15 by decide⟩,.inr rfl,congrArg Sum.inr (eq_true yes)⟩

open SourceClosure

/-- The report is necessary and sufficient for the reply across
arbitrary compatible test laws. It cannot settle the unobserved
identity test of the entire actor. -/
theorem testCost (s : Bool) (visible : Key → Prop) :
    let x := sun.about s true
    (determined reads (fun u => u.1 = viewer.mind ∧ visible u.2) (x,.reply) ↔
      visible (.report x)) ∧ ¬ adequate reads viewer.mind visible x := by
  intro x
  have pos : x ≠ 0 := by cases s <;> decide
  have ne : x ≠ viewer.mind := by cases s <;> decide
  have diff : sight.idea x ≠ viewer.mind := by cases s <;> decide
  have next : reads (viewer.mind,.report x) (x,.reply) :=
    ⟨.inr ⟨pos,show x < viewer.mind by cases s <;> decide⟩,.inr rfl⟩
  have previous : reads (sight.idea x,.name) (viewer.mind,.report x) :=
    ⟨.inr ⟨show viewer.mind ≠ 0 by decide,show viewer.mind < sight.idea x by cases s <;> decide⟩,rfl⟩
  have hidden (y : Nat) (other : y ≠ viewer.mind) :
      ¬ Derivation reads (fun u => u.1 = viewer.mind ∧ visible u.2) (y,.name) := by
    intro tree
    cases tree with
    | given h => exact other h.1
    | infer live _ => obtain ⟨_,_,bad⟩ := live; exact bad
  rw [exactTest,branches]
  refine ⟨⟨?_,?_⟩,fun whole => hidden _ ne (branches.mp (exactTest.mp (whole .name)))⟩
  · intro tree
    cases tree with
    | given h => exact False.elim (ne h.1)
    | infer _ preds =>
      cases preds _ next with
      | given h => exact h.2
      | infer _ inputs => exact False.elim (hidden _ diff (inputs _ previous))
  intro sees
  refine .infer ⟨_,next⟩ ?_
  intro u edge
  have eq := (show (x = 0 ∧ u = (0,.name)) ∨ u = (viewer.mind,.report x)
    from edge.2).resolve_left (fun bad => pos bad.1)
  subst u
  exact .given ⟨rfl,sees⟩

/-- The two report sites are the literal body and its named first
idea. The returning answer is at the measured topic. -/
theorem agreement (w s sign : Bool) :
    let x := sun.about s true
    ∃ b m a, series.acts (w,true) viewer.body b ∧ series.acts (w,true) viewer.mind m ∧
      series.acts (w,true) x a ∧ (b.report x ↔ m.report x) ∧ (m.report x ↔ a.reply) ∧
      (sun.verdict both id s False sign ↔ (a.reply ↔ sign = true)) := by
  intro x
  have seen (y : Nat) : series.acts (w,true) y (output true y) := ⟨.inr rfl,rfl⟩
  have body := comparison _ x w (seen viewer.body)
    (.inr ⟨by decide,show viewer.body < sight.idea x by cases s <;> decide⟩)
  have mind := comparison _ x w (seen viewer.mind)
    (.inr ⟨by decide,show viewer.mind < sight.idea x by cases s <;> decide⟩)
  have result := polarity (show 0 < x by cases s <;> decide) (seen x)
  refine ⟨_,_,_,seen _,seen _,seen _,body.trans mind.symm,mind.trans result.symm,?_⟩
  rw [KnowledgeAudit.sunVerdict.2,result]
  cases s <;> cases sign <;> decide

/-- A report about a measured topic is not an activity of its
named act. The latter is too high in the order to read the mind. -/
theorem boundary :
    ¬ F.cause viewer.mind 27 ∧ ¬ (output true 27).reply ∧
    (output true 8).reply ∧ JointVerdict.acts.affirms 27 = true := by
  have yes (y : Nat) : series.acts (true,true) y (output true y) := ⟨.inr rfl,rfl⟩
  refine ⟨?_,mt (polarity (by decide) (yes 27)).mp (by decide),
    (polarity (by decide) (yes 8)).mpr rfl,?_⟩
  · change ¬ ((15 : Nat) = 0 ∨ (27 ≠ (0 : Nat) ∧ 27 < 15))
    decide
  exact (congrArg JointVerdict.decode (JointVerdict.topics true)).trans (JointVerdict.read true)

end Ethica.Proofs.II.BodilyJudgment
