import Ethica.Proofs.PerceptualCounts
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.RegisteredCounts

open I III III.PerceptualCounts BodilyDispositions IdeaEvents PartII

/-- Two ways an extra can enter. A perception might fail to be the
designated idea of its referent, or the observer's object might help
produce something outside the body's repertoire. Canonical coding
and physical closure of all actual dependencies exclude both. -/
theorem noExtras {X A W V S : Type} {f : Frame X A W} {i : Ideas f}
    {o : Observer i V} (d : Trials o S) (body : X)
    (canonical : ∀ s y, (d.during s).sees y → i.idea (i.object y) = y)
    (closed : ∀ s x e, o.object x → contributes i (d.date s) x e → d.event s body e) :
    ∀ y, ¬ Extra i (repertoire d.event body) d.able y := by
  rintro y ⟨⟨s,seen⟩,outside⟩
  obtain ⟨x,obj,dep⟩ := seen.1
  exact outside ⟨_,⟨s,closed s x _ obj dep⟩,canonical s y seen⟩

/-- A variant of DispositionTests. Stimulus 2 elicits 4 or 5 in
body 1. Body 1 also acts on recipient 3, producing 6, 7, 8 in the
first setting and only 8 in the second. The two series share the
same object, observer, rule, information function and event law. -/
abbrev Setting := Option Bool

def internal : Setting → Nat
  | some true => 5
  | _ => 4

def outside (s : Setting) (e : Nat) := e = 8 ∨ (s = none ∧ 6 ≤ e ∧ e ≤ 7)
def effect (s : Setting) (e : Nat) := e = internal s ∨ outside s e
def event (s : Setting) (x e : Nat) := (x = 1 ∧ e = internal s) ∨ (x = 3 ∧ outside s e)

theorem bounds (s) : 4 ≤ internal s ∧ internal s ≤ 5 := by
  rcases s with _|(_|_) <;> decide

def live (w : Option Setting) (x : Nat) :=
  x = 0 ∨ ∃ s, w = some s ∧ (x % 20 ≤ 3 ∨ effect s (x % 20))

def inputs (e z : Nat) :=
  (4 ≤ e ∧ e ≤ 5 ∧ (z = 1 ∨ z = 2)) ∨
  (6 ≤ e ∧ e ≤ 8 ∧ (z = 1 ∨ z = 3)) ∨
  (e ≠ 0 ∧ (e < 4 ∨ 8 < e) ∧ z = 0)

def frame : Frame Nat Nat (Option Setting) where
  inside := Witness.frame.inside
  needs e z := z = 0 ∨ inputs e z
  cause z e := z = 0 ∨ inputs e z
  common _ _ := True
  holds := live
  has := Witness.frame.has
  limitedBy _ _ := False

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+20
  object y := y-20
  faithful := by intro x; omega
  aspect y := if 20 ≤ y then 0 else 1
  thinking := by intro x; simp [show 20 ≤ x+20 by omega]

theorem dates (x : Nat) (pos : x ≠ 0) : agrees ideas x := by
  intro w
  simp [frame,ideas,live,pos]

theorem here (s x) : frame.holds (some s) (ideas.idea x) ↔ frame.holds (some s) x := by
  by_cases zero : x = 0
  · subst x
    simp [frame,ideas,live]
  · exact dates x zero _

def acts (w : Option Setting) (z e : Nat) :=
  if z = 0 then live w e else ∃ s, w = some s ∧ z ≤ 3 ∧ (z = 1 ∨ effect s e)

theorem exercisedInputs (w e) (yes : live w e) : ∀ z, inputs e z → acts w z e := by
  intro z req
  unfold acts
  split
  · exact yes
  unfold inputs at req
  obtain ⟨s,rfl,h⟩ := yes.resolve_left (by omega)
  rw [Nat.mod_eq_of_lt (show e < 20 by omega)] at h
  exact ⟨s,rfl,by omega,Or.inr (h.resolve_left (by omega))⟩

def account : CausalAccount frame where
  rule e req := req = inputs e
  exerts := acts
  produces := by rintro _ _ rfl _ yes; exact Or.inr yes
  external := by rintro _ _ rfl _ yes; unfold inputs at yes; omega
  present := by
    intro w z e yes
    unfold acts at yes
    split at yes
    · exact Or.inl (by assumption)
    obtain ⟨s,rfl,le,_⟩ := yes
    exact Or.inr ⟨s,rfl,Or.inl (by omega)⟩
  covers w e yes := ⟨_,rfl,exercisedInputs w e yes⟩
  sufficient := by
    rintro e _ rfl w active
    by_cases zero : e = 0
    · exact Or.inl zero
    by_cases ordinary : e < 4 ∨ 8 < e
    · exact active 0 (Or.inr (Or.inr ⟨zero,ordinary,rfl⟩))
    have signal : ∃ s, w = some s ∧ effect s e := by
      by_cases low : e ≤ 5
      · obtain ⟨s,eq,_,hit⟩ := active 2 (Or.inl ⟨by omega,low,Or.inr rfl⟩)
        exact ⟨s,eq,hit.resolve_left (by decide)⟩
      · obtain ⟨s,eq,_,hit⟩ := active 3 (Or.inr (Or.inl ⟨by omega,by omega,Or.inr rfl⟩))
        exact ⟨s,eq,hit.resolve_left (by decide)⟩
    obtain ⟨s,rfl,hit⟩ := signal
    exact Or.inr ⟨s,rfl,Or.inr (by rwa [Nat.mod_eq_of_lt (by omega)])⟩

theorem onlyRoot {x} (s : Substance frame x) : x = 0 := (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,fun _ h => h.resolve_right ?_⟩
    simp [inputs]
  refine ⟨?_,fun _ _ h => h,⟨none,0,Or.inl rfl,fun _ h => (h.2.1
    (onlyRoot h.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (onlyRoot sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl

theorem present (s) : frame.holds (some s) (ideas.idea 1) :=
  (here s 1).mpr (Or.inr ⟨s,rfl,Or.inl (by decide)⟩)

def observer : Observer ideas (Option Setting) where
  act y := y = ideas.idea 1
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := some none
  actual := by rintro _ rfl; exact present _
  fidelity x := (here _ x).mp
  subject := 1
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨none,by simp [frame,live]⟩
  object x := x = 1
  includes := rfl
  view _ w := w

def series {S : Type} (sel : S → Setting) : Trials observer S where
  date s := some (sel s)
  event s := event (sel s)
  actual := by rintro _ _ rfl; exact present _
  fidelity s x := (here (sel s) x).mp

theorem liveEffect {s e} (h : effect s e) : live (some s) e := by
  have bound := bounds s
  have lt : e < 20 := by unfold effect outside at h; omega
  exact Or.inr ⟨s,rfl,Or.inr (by rwa [Nat.mod_eq_of_lt lt])⟩

variable {S : Type} (sel : S → Setting)

theorem contactIn (s : S) :
    contact (series sel).event account (series sel).date s 1 2 (internal (sel s)) := by
  have b := bounds (sel s)
  exact ⟨Or.inl ⟨rfl,rfl⟩,by decide,inputs _,rfl,
    Or.inl ⟨b.1,b.2,Or.inl rfl⟩,Or.inl ⟨b.1,b.2,Or.inr rfl⟩,
    exercisedInputs _ _ (liveEffect (s := sel s) (Or.inl rfl))⟩

theorem contactOut (s : S) (e : Nat) (hit : outside (sel s) e) :
    contact (series sel).event account (series sel).date s 3 1 e := by
  have b : 6 ≤ e ∧ e ≤ 8 := by unfold outside at hit; omega
  exact ⟨Or.inr ⟨rfl,hit⟩,by decide,inputs _,rfl,
    Or.inr (Or.inl ⟨b.1,b.2,Or.inr rfl⟩),Or.inr (Or.inl ⟨b.1,b.2,Or.inl rfl⟩),
    exercisedInputs _ _ (liveEffect (s := sel s) (Or.inr hit))⟩

theorem registration (s : S) :
    Registration ((series sel).during s) account ((series sel).event s) := by
  constructor
  · rintro x e (rfl : x = 1) (⟨_,rfl⟩|⟨bad,_⟩)
    · exact dates _ (by have := bounds (sel s); omega)
    · exact (by decide : (1 : Nat) ≠ 3) bad |>.elim
  · rintro x e (rfl : x = 1) (⟨_,rfl⟩|⟨bad,_⟩)
    · obtain ⟨_,_,req,rule,inBody,_,use⟩ := contactIn sel s
      exact ⟨req,rule,inBody,use⟩
    · exact (by decide : (1 : Nat) ≠ 3) bad |>.elim
  · intro x e _ _ u act v same
    have eq : (series sel).date s = v := same
    exact eq ▸ act

theorem registered (s : S) : (series sel).Registered account 1 :=
  ⟨registration sel,⟨s,_,(contactIn sel s).1,
    p12 _ ground (registration sel s) 1 rfl _ (contactIn sel s).1⟩,fun missing => (missing rfl).elim⟩

private theorem range {y z} (p : Path (IdeaOrder frame ideas) y z)
    (source : ideas.object y ≠ 0) : 4 ≤ ideas.object z ∧ ideas.object z ≤ 8 := by
  induction p with
  | edge h =>
    change _ = 0 ∨ inputs _ _ at h
    unfold inputs at h
    omega
  | step h _ ih =>
    change _ = 0 ∨ inputs _ _ at h
    unfold inputs at h
    exact ih (by omega)

/-- The first act distinguishes every date. Only the events at the
two recipients can have a dependency path from the unique object.
Every seen item is the designated idea of one of those events. -/
theorem seesIff (s : S) (y : Nat) :
    ((series sel).during s).sees y ↔ ∃ e, effect (sel s) e ∧ ideas.idea e = y := by
  constructor
  · rintro ⟨⟨x,(rfl : x = 1),_,actual,path⟩,_⟩
    have b := range path (by decide)
    rw [ideas.faithful] at b
    obtain ⟨t,eq,seen⟩ := actual.resolve_left (by omega)
    have same : sel s = t := Option.some.inj eq
    subst t
    rw [Nat.mod_eq_of_lt (show ideas.object y < 20 by omega)] at seen
    exact ⟨_,seen.resolve_left (by omega),by simp only [ideas] at b ⊢; omega⟩
  · rintro ⟨e,hit,rfl⟩
    have use : input account ((series sel).date s) 1 e := by
      rcases hit with rfl|ext
      · obtain ⟨_,_,req,rule,member,_,yes⟩ := contactIn sel s
        exact ⟨req,rule,member,yes⟩
      · obtain ⟨_,_,req,rule,_,member,yes⟩ := contactOut sel s e ext
        exact ⟨req,rule,member,yes⟩
    obtain ⟨_,_,_,_,_,dep⟩ := exercised account ideas ground use
    refine ⟨⟨1,rfl,by rw [ideas.faithful]; exact dep⟩,ideas.idea 1,?_,?_⟩
    · exact ⟨rfl,fun _ act => Or.inl (Eq.symm act)⟩
    · intro v same
      have eq : some (sel s) = v := same
      exact eq ▸ (here _ _).mpr dep.2.1

theorem canonical (s : S) (y : Nat) (seen : ((series sel).during s).sees y) :
    ideas.idea (ideas.object y) = y := by
  obtain ⟨_,_,rfl⟩ := (seesIff sel s y).mp seen
  rw [ideas.faithful]

theorem bodily (e) :
    repertoire (series sel).event 1 e ↔ ∃ s, e = internal (sel s) := by
  simp [repertoire,series,event]

/-- A perception outside the bodily image corresponds exactly to
a change the observer's body helps produce in the other recipient. -/
theorem extras (y) :
    Extra ideas (repertoire (series sel).event 1) (series sel).able y ↔
      ∃ s e, contact (series sel).event account (series sel).date s 3 1 e ∧ ideas.idea e = y := by
  constructor
  · rintro ⟨⟨s,seen⟩,no⟩
    obtain ⟨e,h,rfl⟩ := (seesIff sel s _).mp seen
    exact ⟨s,e,contactOut sel s e (h.resolve_left fun eq =>
      no ⟨e,(bodily sel e).mpr ⟨s,eq⟩,rfl⟩),rfl⟩
  · rintro ⟨s,e,con,rfl⟩
    have ext := (con.1.resolve_left (fun h => (by decide : (3 : Nat) ≠ 1) h.1)).2
    refine ⟨⟨s,(seesIff sel s _).mpr ⟨e,Or.inr ext,rfl⟩⟩,?_⟩
    rintro ⟨x,body,eq⟩
    obtain ⟨j,rfl⟩ := (bodily sel x).mp body
    have b := bounds (sel j)
    have same := congrArg ideas.object eq
    rw [ideas.faithful,ideas.faithful] at same
    unfold outside at ext
    omega

def before (_ : Unit) : Setting := none
def after (b : Bool) : Setting := some b

theorem countsBefore :
    Capacity (repertoire (series before).event 1) 1 ∧
    Capacity (Extra ideas (repertoire (series before).event 1) (series before).able) 3 := by
  constructor
  · apply (listCapacity _ _).mp
    refine ⟨fun _ => 4,fun {j k} _ => Subsingleton.elim j k,fun e => ?_⟩
    simp [bodily,before,internal,eq_comm]
  · apply (listCapacity _ _).mp
    refine ⟨fun j => ideas.idea (6+j.val),?_,fun y => ?_⟩
    · intro j k eq
      have same := congrArg ideas.object eq
      rw [ideas.faithful,ideas.faithful] at same
      exact Fin.ext (by omega)
    rw [extras]
    constructor
    · rintro ⟨s,e,con,rfl⟩
      have ext := (con.1.resolve_left (fun h => (by decide : (3 : Nat) ≠ 1) h.1)).2
      unfold outside at ext
      exact ⟨⟨e-6,by omega⟩,congrArg ideas.idea (by dsimp; omega)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨(),_,contactOut before () _ (by simp only [outside,before,true_and]; omega),rfl⟩

theorem countsAfter :
    Capacity (repertoire (series after).event 1) 2 ∧
    Capacity (Extra ideas (repertoire (series after).event 1) (series after).able) 1 := by
  constructor
  · apply (listCapacity _ _).mp
    refine ⟨fun j => 4+j.val,fun {_ _} eq => Fin.ext (Nat.add_left_cancel eq),fun e => ?_⟩
    rw [bodily]
    constructor
    · rintro ⟨(_|_),rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨j,rfl⟩
      by_cases zero : j.val = 0
      · exact ⟨false,by dsimp; rw [zero]; rfl⟩
      · exact ⟨true,by dsimp; rw [show j.val = 1 by omega]; rfl⟩
  · apply (listCapacity _ _).mp
    refine ⟨fun _ => ideas.idea 8,fun {j k} _ => Subsingleton.elim j k,fun y => ?_⟩
    rw [extras]
    constructor
    · rintro ⟨s,e,con,rfl⟩
      have ext := (con.1.resolve_left (fun h => (by decide : (3 : Nat) ≠ 1) h.1)).2
      have eq : e = 8 := ext.resolve_right fun h => (by cases h.1)
      exact ⟨0,congrArg ideas.idea eq.symm⟩
    · rintro ⟨_,rfl⟩
      exact ⟨false,_,contactOut after false _ (Or.inl rfl),rfl⟩

theorem receives {n : Nat} (cap : Capacity (repertoire (series sel).event 1) n) :
    (series sel).receives account 1 n := by
  obtain ⟨g,inside,inj⟩ := cap.1
  refine ⟨g,fun j => ?_,inj⟩
  obtain ⟨s,eq⟩ := (bodily sel _).mp (inside j)
  exact ⟨s,2,eq.symm ▸ contactIn sel s⟩

/-- Strict reversal at II.14 even with a single object and full
information. The incoming repertoire grows from {4} to {4,5}.
The ideas of what happens in 3 fall from three to one. -/
theorem reversal :
    let a := series before
    let b := series after
    Ground frame ∧ (∀ x, observer.object x ↔ x = 1) ∧
    a.Registered account 1 ∧ b.Registered account 1 ∧
    a.receives account 1 1 ∧ b.receives account 1 2 ∧
    (∀ e, repertoire a.event 1 e → repertoire b.event 1 e) ∧
    moreWays (repertoire a.event 1) (repertoire b.event 1) ∧
    moreWays (a.bodily 1) (b.bodily 1) ∧
    Capacity a.able 4 ∧ Capacity b.able 3 ∧
    moreWays b.able a.able ∧ ¬ moreWays a.able b.able := by
  intro a b
  have first := registered before ()
  have last := registered after false
  have one := receives before countsBefore.1
  have two := receives after countsAfter.1
  have more := (moreWaysIff countsBefore.1 countsAfter.1).mpr (by decide)
  obtain ⟨_,_,four,three,criterion⟩ := trialComparison ground first last one two
    countsBefore.1 countsAfter.1 countsBefore.2 countsAfter.2 more
  refine ⟨ground,fun _ => Iff.rfl,first,last,one,two,?_,more,
    (a.moreIff b ground first last).mp more,four,three,
    (moreWaysIff three four).mpr (by decide),mt criterion.mp (by decide)⟩
  intro e hit
  obtain ⟨s,eq⟩ := (bodily before e).mp hit
  exact (bodily after e).mpr ⟨false,eq⟩

end Ethica.Proofs.II.RegisteredCounts
