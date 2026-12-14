import Ethica.Proofs.Reasons
import Ethica.Proofs.Ranges

namespace Ethica.Proofs.I

open PartI.Reality

variable {X A W : Type} {f : Frame X A W}

def FiniteRecovery (express : X → A → Prop) :=
  ∀ (xs ys : List A), Effects express (· ∈ xs) = Effects express (· ∈ ys) →
    ∀ a, a ∈ xs ↔ a ∈ ys

/-- Finite growth already amounts to exact recovery of every
finite description from all of its consequences. -/
theorem growthIffRecovery (express : X → A → Prop) :
    FiniteGrowth express ↔ FiniteRecovery express := by
  constructor
  · intro growth
    have keep (xs ys : List A) (eq : Effects express (· ∈ xs) = Effects express (· ∈ ys))
        (a) (yes : a ∈ xs) : a ∈ ys := by
      apply Classical.byContradiction
      intro no
      obtain ⟨x,hit,miss⟩ := (freshIff _).mp growth ys a no
      obtain ⟨b,old,h⟩ := Eq.mp (congrFun eq x) ⟨a,yes,hit⟩
      exact miss b old h
    exact fun xs ys eq a => ⟨keep xs ys eq a,keep ys xs eq.symm a⟩
  · intro recover xs a no
    have keep (x) : Effects express (· ∈ xs) x → Effects express (· ∈ a :: xs) x :=
      fun ⟨b,old,hit⟩ => ⟨b,List.mem_cons_of_mem a old,hit⟩
    refine ⟨keep,?_⟩
    apply Classical.byContradiction
    intro none
    have eq : Effects express (· ∈ xs) = Effects express (· ∈ a :: xs) :=
      funext fun x => propext ⟨keep x,fun h => Classical.byContradiction fun miss => none ⟨x,h,miss⟩⟩
    exact no ((recover _ _ eq a).mpr (by simp))

/-- I.9 transfers a comparison of essential content to possession.
The smaller profile must have a finite description for this use
of the growth hypothesis. -/
theorem richerConsequences (content : X → A → Prop) (d4 : Expresses f content)
    {express : X → A → Prop} (growth : FiniteGrowth express)
    {x y : X} (richer : Enriches (content x) (content y))
    (finite : ∃ prior : List A, ∀ a, f.has x a ↔ a ∈ prior) :
    Enriches (Effects express (f.has x)) (Effects express (f.has y)) := by
  obtain ⟨keep,a,yes,no⟩ := directComparison f content d4 richer
  obtain ⟨xs,listed⟩ := finite
  obtain ⟨z,hit,miss⟩ := (freshIff _).mp growth xs a (fun h => no ((listed a).mpr h))
  exact ⟨fun _ ⟨b,old,h⟩ => ⟨b,keep b old,h⟩,z,⟨a,yes,hit⟩,
    fun ⟨b,old,h⟩ => miss b ((listed b).mp old) h⟩

/-- A downstream reading of "necessarily follow". The literal
presentation reading of I.30 restricts real contents to aspects and actual
modes. Each such mode is an expression with one determined act across lawful histories by I.33.
The history laws are additional, not used to prove I.16 itself. -/
theorem lawfulRange {C H Act : Type} (h : Ground f) (p : Production f)
    (different : DifferentRanges p.express) (o : Order f H Act) (real : Realizes p o)
    (d : Presentation X A C) (via : ThroughAttribute f d) :
    ∃ g, Root f g ∧ Necessary f g ∧
      Matched (fun x a => p.express x a ∧ ∃ act, ∀ w, Determines o.history w g x act) (f.has g) ∧
      ∀ y, InNature f d y ↔
        (∃ a, f.has g a ∧ y = d.aspect g a) ∨
        ∃ x w, ModeOf f x g ∧ f.holds w x ∧ y = d.thing x ∧
          Follows p g x ∧ ∃ act, ∀ v, Determines o.history v g x act := by
  obtain ⟨g,r,always,range,ways,xs,inj,distinct,hit⟩ := rangePlenitude h _ different
  obtain ⟨s,rs,fixed⟩ := fixedActions h p o real
  obtain ⟨t,rt,scope⟩ := literalRange h d via
  rw [r.1.2 s rs.1.1.1] at fixed
  rw [r.1.2 t rt.1.1.1] at scope
  have acts (x) : ∃ a, ∀ w, Determines o.history w g x a := by
    obtain ⟨a,yes⟩ := fixed x
    exact ⟨a,fun w => (yes w).1⟩
  refine ⟨g,r,always,⟨ways,xs,inj,distinct,fun i =>
    ⟨(hit i).1,(hit i).2,acts _⟩⟩,fun y => ⟨?_,?_⟩⟩
  · intro h
    rcases (scope (InNature f d)).mp (fun _ k => k) y h with asp | ⟨x,w,m,present,eq⟩
    · exact Or.inl asp
    · exact Or.inr ⟨x,w,m,present,eq,range.mp p.articulate x,acts x⟩
  · intro h
    apply (scope (RealContent f d g)).mpr (fun _ k => k) y
    rcases h with asp | ⟨x,w,m,present,eq,_⟩
    · exact Or.inl asp
    · exact Or.inr ⟨x,w,m,present,eq⟩

namespace GrowthTests

open Witness

/-- Effect x is expressed through every attribute except the
finitely many positions marked with a 1 in x's binary expansion. -/
def shared (x a : Nat) := x.testBit a = false

theorem above (x a : Nat) (high : x ≤ a) : shared x a :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := x))
    (Nat.pow_le_pow_right (by decide : 2 > 0) high))

def sharedProduction : Production frame where
  express := shared
  articulate x _ _ _ := ⟨x,above x x (Nat.le_refl _)⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

def mask : List Nat → Nat
  | [] => 0
  | a :: xs => 2^a ||| mask xs

theorem unmarked (xs : List Nat) (a : Nat) : shared (mask xs) a ↔ a ∉ xs := by
  induction xs with
  | nil => simp [mask,shared]
  | cons b xs ih =>
    simp [mask,shared,Nat.testBit_or,Nat.testBit_two_pow] at *
    exact ⟨fun h => ⟨Ne.symm h.1,ih.mp h.2⟩,fun h => ⟨Ne.symm h.1,ih.mpr h.2⟩⟩

theorem sharedGrowth : FiniteGrowth shared := by
  apply (freshIff _).mpr
  intro xs a fresh
  exact ⟨mask xs,(unmarked xs a).mpr fresh,fun b old hit => (unmarked xs b).mp hit old⟩

theorem overlap :
    Ground frame ∧ Plenitude shared (frame.has 0) ∧ FiniteRecovery shared ∧
    (∀ x a, shared x a → ∃ b, a ≠ b ∧ shared x b) ∧
    ¬ Function.Injective (Effects shared) := by
  obtain ⟨g,r,_,all⟩ := p16Full ground shared sharedProduction.articulate sharedGrowth
  rw [only r.1.1.1] at all
  have extra (x a : Nat) (_ : shared x a) : ∃ b, a ≠ b ∧ shared x b :=
    ⟨x+a+1,by omega,above _ _ (by omega)⟩
  refine ⟨ground,all,(growthIffRecovery _).mp sharedGrowth,extra,?_⟩
  intro recover
  obtain ⟨x,yes,unique⟩ := (recoverProfile _).mp recover 0
  obtain ⟨b,ne,hit⟩ := extra x 0 yes
  exact ne (unique b hit)

/-- Even with finite growth, removing an attribute from the
universal profile can leave the whole causal range unchanged. -/
theorem powerOmission :
    let power := fun (_ : Nat) (a : Nat) => a ≠ 0
    Ground frame ∧ FiniteGrowth sharedProduction.express ∧ Individuates (profiles frame) ∧
    (∀ g, Divine frame g → Effects sharedProduction.express (power g) = Power frame g) ∧
    ¬ ∃ g, Root frame g ∧ power g = (profiles frame).essence g := by
  intro power
  refine ⟨ground,sharedGrowth,fun _ _ h => h,?_,?_⟩
  · intro g god
    rw [only god.1]
    exact funext fun x => propext ⟨fun _ => Or.inl rfl,
      fun _ => ⟨x+1,Nat.succ_ne_zero _,above _ _ (by omega)⟩⟩
  · rintro ⟨g,r,eq⟩
    exact (Eq.mpr (congrFun eq 0) (r.1.1.2.1 0)) rfl

/-- Infinitely many new effects can still omit an object of
the domain. The omission is an actual mode in this model. -/
def skip (x a : Nat) := x = a+2

theorem incomplete :
    Ground frame ∧ Root frame 0 ∧ ManyWays skip (frame.has 0) ∧ Efficacy frame skip ∧
    ModeOf frame 1 0 ∧ frame.holds true 1 ∧ ¬ Effects skip (frame.has 0) 1 ∧
    ¬ Articulate frame skip := by
  have growth : FiniteGrowth skip := growthOfDistinctive (fun a =>
    ⟨a+2,rfl,fun _ eq => Nat.succ.inj (Nat.succ.inj eq)⟩)
  obtain ⟨g,r,_,range,many⟩ := p16 ground skip
  have zero := only r.1.1.1
  subst g
  have lost : ¬ Effects skip (frame.has 0) 1 := by
    rintro ⟨a,_,eq⟩
    unfold skip at eq
    omega
  exact ⟨ground,r,many growth,fun _ _ _ s _ _ => Or.inl (only s),
    ⟨sub,by decide,Or.inr rfl,Or.inl rfl⟩,Or.inr rfl,lost,fun art => lost (range.mp art 1)⟩

/-- Restricting the demonstration to comparisons between actual
profiles permits one strict increase and then exhaustion. -/
def pair : Frame Bool Nat Bool := { Models.inhabited with has := fun x a => x = true ∨ a = 0 }

def two : Production pair where
  express x a := x = false ∨ a ≠ 0
  articulate _ _ _ _ := ⟨1,Or.inr Nat.one_ne_zero⟩
  efficacy _ _ _ sub _ _ := (sub.2 true (Or.inr rfl)).symm

theorem actualProfiles :
    Ground pair ∧ Expresses pair pair.has ∧ Enriches (pair.has false) (pair.has true) ∧
    (∀ x, ∃ a, pair.has x a) ∧
    (∀ x y, Enriches (pair.has x) (pair.has y) →
      Enriches (Effects two.express (pair.has x)) (Effects two.express (pair.has y))) ∧
    (∀ a, ∃ x, two.express x a) ∧
    (∀ x, Follows two true x) ∧ ¬ ManyWays two.express (pair.has true) ∧
    ¬ Matched two.express (pair.has true) := by
  obtain ⟨laws,_,_,_,many,_,_,_⟩ := Models.model
  have sep : Discernible pair := by
    intro x y diff
    cases x <;> cases y
    · exact (diff rfl).elim
    · exact ⟨.negate (.feature 1),by simp [evaluate,pair],fun h => h (Or.inl rfl)⟩
    · exact ⟨.feature 1,Or.inl rfl,by simp [evaluate,pair]⟩
    · exact (diff rfl).elim
  have onlySub (x) (s : Substance pair x) : x = true := (s.2 true (Or.inr rfl)).symm
  have h : Ground pair := by
    refine ⟨laws.1,laws.2.1,⟨true,true,trivial,fun _ _ => trivial⟩,
      (substanceReasonCost pair laws.2.1).mpr (fun _ _ _ _ => trivial),
      sep.substances,?_,?_,many,fun _ _ => ⟨true,⟨Or.inl rfl,fun _ h => h.elim Eq.symm id⟩,?_⟩,?_⟩
    · intro x y sx sy _
      rw [onlySub _ sx,onlySub _ sy]
      exact fun _ => Iff.rfl
    · intro x y sx sy _
      rw [onlySub _ sx,onlySub _ sy]
      exact fun _ => Iff.rfl
    · exact ⟨Or.inl rfl,Or.inl rfl⟩
    · exact fun _ _ => ⟨0,Or.inr rfl⟩
  have gain : Enriches (pair.has false) (pair.has true) :=
    ⟨fun _ _ => Or.inl rfl,1,Or.inl rfl,by simp [pair]⟩
  have small : ¬ Matched two.express (pair.has true) := by
    rintro ⟨_,xs,_,inj,_⟩
    have pigeon (a b c : Bool) : a = b ∨ a = c ∨ b = c := by decide +revert
    rcases pigeon (xs 0) (xs 1) (xs 2) with eq | eq | eq
    · exact Nat.zero_ne_one (inj _ _ eq)
    · exact (by decide : 0 ≠ 2) (inj _ _ eq)
    · exact (by decide : 1 ≠ 2) (inj _ _ eq)
  refine ⟨h,fun _ _ => Iff.rfl,gain,fun _ => ⟨0,Or.inr rfl⟩,?_,
    fun _ => ⟨false,Or.inl rfl⟩,fun x => ⟨1,Or.inl rfl,Or.inr Nat.one_ne_zero⟩,?_,small⟩
  · intro x y richer
    obtain ⟨keep,a,yes,no⟩ := directComparison pair pair.has (fun _ _ => Iff.rfl) richer
    have ne : a ≠ 0 := fun eq => no (Or.inr eq)
    refine ⟨fun _ ⟨b,old,hit⟩ => ⟨b,keep b old,hit⟩,true,
      ⟨a,yes,Or.inr ne⟩,?_⟩
    rintro ⟨b,old,hit⟩
    exact no (Or.inl (old.resolve_right (hit.resolve_left (Ne.symm Bool.false_ne_true))))
  · rintro ⟨ways,xs,inj,diff,hit,_⟩
    exact small ⟨ways,xs,inj,diff,hit⟩

/-- Keep a complete expressive order with distinctive effects and
let each thing cause only itself. Even the local causal equation
holds. Universal production by the bearer fails. -/
def reflexive : Frame Nat Nat Bool := { constantFrame with cause := Eq }

theorem withoutEfficacy :
    Ground reflexive ∧ Determined reflexive ∧
    Articulate reflexive production.express ∧ Distinctive production.express ∧
    ManyWays production.express (reflexive.has 0) ∧
    (∀ x, Effects production.express (reflexive.has 0) x) ∧
    ¬ Efficacy reflexive production.express ∧
    ¬ ∃ g, Root reflexive g ∧ ∀ x, reflexive.cause g x ∧ reflexive.inside x g := by
  have h : Ground reflexive := by
    refine ⟨constantGround.classification,?_,constantGround.existing,
      ⟨fun _ => True,fun _ _ _ _ => .inl trivial,fun _ _ ⟨_,no⟩ _ => no trivial⟩,?_,
      constantGround.unity,constantGround.fixed,constantGround.abundant,
      constantGround.joint,constantGround.endowed⟩
    · rintro y x rfl
      exact Classical.em (y = 0)
    · exact Discernible.substances (Witness.labelTests rfl)
  obtain ⟨g,r,_,range,many⟩ := p16 h production.express
  have zero := only r.1.1.1
  subst g
  refine ⟨h,fun _ x => ⟨fun _ => ⟨x,trivial,rfl⟩,fun _ => trivial⟩,
    production.articulate,privateEffects,many (growthOfDistinctive privateEffects),
    range.mp production.articulate,?_,?_⟩
  · intro law
    exact Nat.zero_ne_one (law 0 1 0 sub (Or.inl rfl) (Or.inr rfl))
  · rintro ⟨s,rs,all⟩
    exact Nat.zero_ne_one ((only rs.1.1.1).symm.trans (all 1).1)

/-- Each attribute omits a different single effect. Two attributes
already cover everything. Matching still works, while the third
step of any strictly increasing sequence of unions is impossible. -/
def exceptOne : Production frame where
  express x a := x ≠ a
  articulate x _ _ _ := ⟨x+1,by omega⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

theorem distinctWithoutGrowth :
    Ground frame ∧ DifferentRanges exceptOne.express ∧
    (∀ x, Follows exceptOne 0 x) ∧ Matched exceptOne.express (frame.has 0) ∧
    ¬ ManyWays exceptOne.express (frame.has 0) ∧ ¬ FiniteGrowth exceptOne.express := by
  have diff : DifferentRanges exceptOne.express := by
    intro a b eq
    exact Classical.byContradiction fun ne => (Eq.mpr (congrFun eq a) ne) rfl
  obtain ⟨g,r,_,range,pairs⟩ := rangePlenitude ground _ diff
  have zero := only r.1.1.1
  subst g
  have fail : ¬ ManyWays exceptOne.express (frame.has 0) := by
    rintro ⟨ways,xs,inj,_,_,fresh⟩
    have same (i) (lt : i < 2) : xs 2 = ways i :=
      Classical.byContradiction (fresh i 2 lt)
    exact Nat.zero_ne_one (inj _ _ ((same 0 (by decide)).symm.trans (same 1 (by decide))))
  refine ⟨ground,diff,range.mp exceptOne.articulate,pairs,fail,fun growth => ?_⟩
  exact fail (increasingEffects growth id (fun _ _ h => h) _ (fun _ => Or.inl rfl))

theorem lawfulExample :
    Matched (fun x a => shared x a ∧ ∃ act, ∀ w, Determines order.history w 0 x act)
      (frame.has 0) ∧
    (∃ act, ∀ w, Determines order.history w 0 1 act) ∧ ¬ Necessary frame 1 := by
  obtain ⟨g,r,_,pairs,range⟩ := lawfulRange ground sharedProduction
    (differentOfGrowth sharedGrowth) order (fun _ _ _ => trivial) restricted limitedIntellect.2.1
  have zero := only r.1.1.1
  subst g
  refine ⟨pairs,?_,fun all => (all false).elim Nat.one_ne_zero Bool.false_ne_true⟩
  rcases (range (restricted.thing 1)).mp (limitedIntellect.2.2.1 _ rfl) with
    ⟨_,_,eq⟩ | ⟨x,_,_,_,eq,_,acts⟩
  · cases eq
  · simp [restricted] at eq
    split at eq
    · cases eq
    · exact (Sum.inl.inj eq).symm ▸ acts

end GrowthTests
end Ethica.Proofs.I
