import Ethica.Proofs.ReflectiveOrder
import Ethica.Proofs.ImageTrials
import Ethica.Proofs.PerceptionGapTests

namespace Ethica.Proofs.II.ReflectiveOrderTests

open I PartII IdeaEvents ReflectiveOrder

section

open DispositionTests ImageTrials

private theorem upstream {x y} (path : Path frame.cause x y)
    (outside : y < 4 ∨ 9 < y) : x = 0 := by
  induction path with
  | edge edge =>
    change _ = 0 ∨ inputs _ _ at edge
    unfold inputs at edge
    omega
  | step edge _ ih =>
    have middle := ih outside
    change _ = 0 ∨ inputs _ _ at edge
    unfold inputs at edge
    omega

/-- The registered recipient perceives event 6. Its idea 26 and
the idea of that idea 46 agree in every world. II.7 holds for
all pairs. Yet 26 depends only on the root, never on mind 23. -/
theorem missingOrder :
    let o := d.during 0
    Ground frame ∧ Registration o account (d.event 0) ∧
    (∀ x y, Path frame.cause x y ↔ Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea y)) ∧
    input account o.now 3 6 ∧ o.sees (ideas.idea 6) ∧
    IdeaEvents.agrees ideas 6 ∧ IdeaEvents.agrees ideas (ideas.idea 6) ∧
    frame.holds o.now (ideas.idea 3) ∧ settles ideas (o.view (ideas.idea o.subject)) o.now 26 ∧
    ¬ Lifts ideas 6 ∧ ¬ contributes ideas o.now (ideas.idea 3) (ideas.idea 6) := by
  intro o
  have analysis : CausalReading frame := fun _ _ need => .edge need
  have actual := (eventIff 0 6).mpr rfl
  have use : input account o.now 3 6 := (laws 0).active 3 6 rfl actual
  have seen : o.sees (ideas.idea 6) := d.represented ground reg _ _ actual
  have mind : frame.holds o.now (ideas.idea 3) := o.actual _ rfl
  have dated := DispositionTests.agrees (ideas.idea 6) (by decide)
  have known := (settlementIff o seen).mpr (fun v _ => (dated v).mpr)
  have no : ¬ Path frame.cause (ideas.idea 3) (ideas.idea 6) :=
    fun path => (by decide : ideas.idea 3 ≠ 0) (upstream path (by decide))
  refine ⟨ground,laws 0,fun x y => byAnalysis ground.cognition ideas
    (analysis.onTargets (· = y)) _ _ rfl,use,seen,DispositionTests.agrees _ (by decide),
    dated,mind,known,?_,?_⟩
  · obtain ⟨req,law,member,_⟩ := use
    exact fun lift => no (lift _ (account.produces _ _ law _ member))
  · exact fun dep => no (((reflectIff o ground seen mind
      (analysis.onTargets _)).mp ⟨dep,known⟩).1)

end

section

open IdeaEventTests PerceptionGapTests

private theorem pathUp : Path frame.cause (ideas.idea 1) (ideas.idea 2) := by
  have next (n : Nat) : frame.cause n (n+1) :=
    Or.inr ⟨Nat.succ_ne_zero _,Or.inr (Or.inl rfl)⟩
  exact .step (next 5) (.step (next 6) (.step (next 7) (.step (next 8) (.edge (next 9)))))

/-- A positive case with four intermediate stages in thought.
The information used is that of the first act, although the
observer also has another act. -/
theorem mediated :
    let o := listener true
    o.sees (ideas.idea 2) ∧ ¬ frame.cause (ideas.idea 1) (ideas.idea 2) ∧
    contributes ideas o.now (ideas.idea 1) (ideas.idea 2) ∧
    settles ideas (o.view (ideas.idea o.subject)) o.now (ideas.idea 2) := by
  intro o
  exact ⟨registered.2.2,by simp [frame,ideas,Witness.frame],reflectAlong o ground registered.2.2 actual.2.2.1 pathUp
    (fun v _ => (exactDates _ v).mpr)⟩

end

namespace HiddenDate

open IdeaEventTests

/-- Keep the order and all first-order data of the two switches.
An extra bit controls only the occurrence of 50, the idea of 10.
The first view contains both switch positions. -/
abbrev World := Trial × Bool

def live (w : World) (x : Nat) := on w.1 x ∧ (x = 50 → w.2 = true)

def scene : Frame Nat Nat World where
  inside := frame.inside
  needs := frame.needs
  cause := frame.cause
  common := frame.common
  holds := live
  has := frame.has
  limitedBy := frame.limitedBy

def coding : Ideas scene where
  thought := ideas.thought
  extension := ideas.extension
  distinct := ideas.distinct
  idea := ideas.idea
  object := ideas.object
  faithful := ideas.faithful
  aspect := ideas.aspect
  thinking := ideas.thinking

def account : CausalAccount scene where
  rule := reasons.rule
  exerts w z e := if z = 0 then live w e else (z = 1 ∨ z = 3) ∧ live w z
  produces := reasons.produces
  external := reasons.external
  present := by
    intro w z e active
    split at active
    · subst z
      exact ⟨Or.inl rfl,fun h => (by decide : (0 : Nat) ≠ 50) h |>.elim⟩
    · exact active.2
  covers := by
    intro w e liveNow
    refine ⟨inputs e,rfl,?_⟩
    rintro z (⟨rfl,rfl|rfl⟩|⟨_,_,rfl⟩)
    · simp [scene,live,on] at liveNow ⊢
      exact liveNow.1
    · simp [scene,live,on] at liveNow ⊢
      exact liveNow.2
    · exact liveNow
  sufficient := by
    rintro e _ rfl w active
    by_cases zero : e = 0
    · subst e
      simp [scene,live,on]
    by_cases special : e = 2
    · subst e
      have first := active 1 (Or.inl ⟨rfl,Or.inl rfl⟩)
      have last := active 3 (Or.inl ⟨rfl,Or.inr rfl⟩)
      simp [scene,live,on] at first last ⊢
      exact ⟨first,last⟩
    exact active 0 (Or.inr ⟨special,zero,rfl⟩)

theorem grounded : Ground scene where
  classification := ground.classification
  cognition := ground.cognition
  existing := ⟨(both,true),0,⟨Or.inl rfl,fun _ => rfl⟩,
    fun _ mode => (mode.2.1 (only mode.1).symm).elim⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

def observer : Observer coding Trial where
  act y := y = 5
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨5,rfl⟩
  now := (both,true)
  actual := by rintro _ rfl; simp [scene,live,both,on]
  fidelity x h := ⟨(exactDates x both).mp h.1,fun _ => rfl⟩
  subject := 1
  a3 := by rintro _ rfl ne; exact (ne rfl).elim
  focus := by intro z hit; change 5*z = 5 at hit; omega
  absent := ⟨((false,false),false),by simp [scene,live,on]⟩
  object x := x = 1
  includes := rfl
  view _ w := w.1

theorem registered : Registration observer account PerceptionGapTests.event := by
  constructor
  · rintro _ _ _ ⟨rfl,rfl⟩ w
    simp [scene,coding,ideas,live,on]
  · rintro _ _ _ ⟨rfl,rfl⟩
    refine ⟨inputs 2,rfl,Or.inl ⟨rfl,Or.inl rfl⟩,?_⟩
    rintro _ (⟨_,rfl|rfl⟩|⟨bad,_⟩)
    · simp [account,observer,live,on,both]
    · simp [account,observer,live,on,both]
    · exact (bad rfl).elim
  · rintro _ _ _ ⟨rfl,rfl⟩ u active ⟨v,bit⟩ same
    change both = v at same
    subst v
    simp only [account,observer,live] at active ⊢
    split at active <;> split
    all_goals simp_all <;> omega

/-- The observer knows the first occurrence and both thoughts
actually occur. The higher-order conceptual dependence persists,
but the hidden bit defeats settlement at that very same view. -/
theorem missingDate :
    Ground scene ∧ Registration observer account PerceptionGapTests.event ∧
    observer.sees (coding.idea 2) ∧
    contributes coding observer.now (coding.idea 1) (coding.idea 2) ∧
    scene.holds observer.now (coding.idea (coding.idea 2)) ∧
    ¬ settles coding (observer.view (coding.idea observer.subject)) observer.now (coding.idea 2) ∧
    ¬ CompleteAt observer 2 := by
  have seen := p12 observer grounded registered 1 rfl 2 ⟨rfl,rfl⟩
  have failure : ¬ settles coding (observer.view (coding.idea observer.subject))
      observer.now (coding.idea 2) :=
    fun knows => Bool.false_ne_true ((knows (both,false) rfl).2 rfl)
  exact ⟨grounded,registered,seen,⟨observer.actual _ rfl,firstSettlement observer seen _ rfl,
    p7Forward grounded.cognition coding pathUp⟩,by simp [scene,observer,coding,ideas,live,on,both],
    failure,mt (settlementIff observer seen).mpr failure⟩

end HiddenDate


namespace Switches

open IdeaEventTests

/-- Both switches contribute to 2. Their ideas 5 and 7 contribute
to 6. The coding preserves the four occurrence schedules. -/
def shift : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+4
  object y := y-4
  faithful := by intro x; omega
  aspect y := if 4 ≤ y then 0 else 1
  thinking := by intro x; simp [show 4 ≤ x+4 by omega]

theorem same (x : Nat) : agrees shift x := by
  intro v
  simp [frame,shift,on]

def req (e z : Nat) :=
  (e = 2 ∧ (z = 1 ∨ z = 3)) ∨ (e = 6 ∧ (z = 5 ∨ z = 7)) ∨
  (e ≠ 0 ∧ e ≠ 2 ∧ e ≠ 6 ∧ z = 0)

def jointRules : CausalAccount frame where
  rule e q := q = req e
  exerts w z e := req e z ∧ (if z = 0 then on w e else on w z)
  produces := by
    rintro _ _ rfl z (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨_,_,_,rfl⟩)
    all_goals simp [frame,Witness.frame]
  external := by rintro _ _ rfl _ h; unfold req at h; omega
  present := by
    rintro w z e ⟨_,h⟩
    split at h
    · subst z; exact Or.inl rfl
    · exact h
  covers := by
    intro w e yes
    refine ⟨req e,rfl,fun z mem => ⟨mem,?_⟩⟩
    rcases mem with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨_,_,_,rfl⟩) <;>
      simp [frame,on] at yes ⊢ <;> first | exact yes | exact yes.1 | exact yes.2
  sufficient := by
    rintro e _ rfl w acts
    by_cases zero : e = 0
    · subst e; exact Or.inl rfl
    by_cases two : e = 2
    · subst e
      have a := (acts 1 (Or.inl ⟨rfl,Or.inl rfl⟩)).2
      have b := (acts 3 (Or.inl ⟨rfl,Or.inr rfl⟩)).2
      simp [frame,on] at a b ⊢
      exact ⟨a,b⟩
    by_cases six : e = 6
    · subst e
      have a := (acts 5 (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))).2
      have b := (acts 7 (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩))).2
      simp [frame,on] at a b ⊢
      exact ⟨a,b⟩
    exact (acts 0 (Or.inr (Or.inr ⟨zero,two,six,rfl⟩))).2

def reader : Observer shift Trial where
  act y := y = 5
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨5,rfl⟩
  now := both
  actual := by rintro _ rfl; simp [frame,both,on]
  fidelity x := (same x both).mp
  subject := 1
  a3 := by rintro _ rfl ne; exact (ne rfl).elim
  focus := by intro z hit; change z+4 = 5 at hit; omega
  absent := ⟨(false,false),by simp [frame,on]⟩
  object x := x = 1
  includes := rfl
  view _ w := w

theorem isolate : Interrupt jointRules shift reader.now 1 2 := by
  refine ⟨(false,true),by simp [frame,on],?_⟩
  intro z ne active
  have seven : z = 7 := by
    have mem : req 6 z := active.1
    change z ≠ 5 at ne
    unfold req at mem
    omega
  subst z
  simp [jointRules,shift,req,on]

theorem recovered :
    Registration reader jointRules PerceptionGapTests.event ∧
    input jointRules reader.now (shift.idea 1) (shift.idea 2) ∧
    contributes shift reader.now (shift.idea 1) (shift.idea 2) ∧
    settles shift (reader.view (shift.idea reader.subject)) reader.now (shift.idea 2) := by
  have reg : Registration reader jointRules PerceptionGapTests.event := by
    constructor
    · exact fun _ e _ _ => same e
    · rintro _ _ _ ⟨rfl,rfl⟩
      refine ⟨req 2,rfl,Or.inl ⟨rfl,Or.inl rfl⟩,?_⟩
      intro z hz
      exact ⟨hz,by
        rcases hz with (⟨_,rfl|rfl⟩|⟨bad,_⟩|⟨_,bad,_⟩) <;> simp_all [reader,both,on]⟩
    · intro x e _ _ z act v eq
      change reader.now = v at eq
      exact eq ▸ act
  have seen := p12 reader ground reg 1 rfl 2 ⟨rfl,rfl⟩
  have need : ∀ q, jointRules.rule 2 q → q 1 := by
    rintro q rfl
    exact Or.inl ⟨rfl,Or.inl rfl⟩
  have faithful := fun v => (same 2 v).mp
  exact ⟨reg,(indispensable reader seen need faithful isolate).1,
    byInterruption reader ground seen need faithful isolate (fun v _ => (same _ v).mpr)⟩

end Switches

end Ethica.Proofs.II.ReflectiveOrderTests
