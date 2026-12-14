import Ethica.Proofs.PartKnowledge
import Ethica.Proofs.CompositeMindTests

namespace Ethica.Proofs.II.PartKnowledgeTests

open I PartII Profiles IdeaParts PartKnowledge
open IdeaPartTests (parts children world extra)
open OtherObjectTests (occurs candidates probe)

abbrev W := Bool × Bool

/-- Duplicate the live state of II.15. The second coordinate
selects the occupant of the shared position 8. Add a prior source
of the external body and another possible joint effect. -/
def causes (x y : Nat) := world.cause x y ∨
  (x = 9 ∧ y = 4) ∨ ((x = 2 ∨ x = 4) ∧ y = 20)

def frame : Frame Nat Nat W where
  inside := world.inside
  common := world.common
  limitedBy := world.limitedBy
  has := world.has
  cause := causes
  needs y x := causes x y
  holds w x := x = 0 ∨ w.1 = true

theorem rootCause (x : Nat) : frame.cause 0 x := Or.inl (Or.inl (Or.inl rfl))

theorem source : Substance frame 0 := by
  refine ⟨Or.inl rfl,?_⟩
  rintro x (edge|⟨_,bad⟩|⟨_,bad⟩)
  · exact IdeaPartTests.source.2 _ edge
  · cases bad
  · cases bad

theorem onlyRoot {x} (sub : Substance frame x) : x = 0 :=
  (sub.2 0 (rootCause x)).symm

def account : CausalAccount frame where
  rule y req := ∀ x, req x ↔ frame.cause x y ∧ x ≠ y
  exerts w _ _ := w.1 = true
  produces _ _ rule _ mem := ((rule _).mp mem).1
  external _ _ rule _ mem := ((rule _).mp mem).2
  present _ _ _ on := Or.inr on
  covers := by
    intro w y here
    refine ⟨fun x => frame.cause x y ∧ x ≠ y,fun _ => Iff.rfl,?_⟩
    intro x active
    rcases here with rfl | yes
    · exact (active.2 (source.2 x active.1)).elim
    · exact yes
  sufficient := by
    intro y req rule w active
    by_cases zero : y = 0
    · exact Or.inl zero
    · exact Or.inr (active 0 ((rule 0).mpr ⟨rootCause y,Ne.symm zero⟩))

theorem ground : Ground frame where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ source)
    · exact Or.inr ⟨0,source,eq,Or.inr rfl,rootCause _⟩
  cognition _ _ edge := edge
  existing := ⟨(true,true),1,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨0,source,Or.inl rfl,Or.inl rfl⟩
  endowed := fun _ sub => ⟨0,Or.inl (onlyRoot sub)⟩

def production : Production frame where
  express := IdeaPartTests.production.express
  articulate _ _ _ _ := ⟨1,Or.inl rfl⟩
  efficacy _ _ _ s _ _ := by rw [onlyRoot s]; exact rootCause _

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+30
  object y := y-30
  faithful := by intro x; omega
  aspect x := if 30 ≤ x then 0 else if x = 5 then 3 else 1
  thinking := by intro x; simp [show 30 ≤ x+30 by omega]

def observer (report : Bool) : Observer ideas W where
  act y := y = ideas.idea 2
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := (true,true)
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+30 = 2+30 at eq; omega
  absent := ⟨(false,true),fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 2)
  includes := rfl
  view _ w := (w.1,report && w.2)

theorem agrees (x : Nat) (pos : x ≠ 0) : IdeaEvents.agrees ideas x := by
  intro w
  change x+30 = 0 ∨ w.1 = true ↔ x = 0 ∨ w.1 = true
  simp [pos]

theorem registered (report : Bool) :
    Registration (observer report) account (occurs true) where
  dated := by
    intro _ e _ hit
    exact agrees _ (by rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega)
  active := by
    intro x e _ hit
    refine ⟨fun z => frame.cause z e ∧ z ≠ e,fun _ => Iff.rfl,
      ⟨Or.inl (Or.inl (Or.inr hit)),?_⟩,fun _ _ => rfl⟩
    rcases hit with ⟨(eq|eq),yes⟩|⟨eq,_,yes⟩ <;> omega
  stable _ _ _ _ _ _ _ same := (congrArg Prod.fst same).symm

theorem analysis (targets : Nat → Prop) : FiniteAnalysis frame targets :=
  analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)

theorem allowed (report : Bool) : OtherObjects.A5 ideas (observer report).sees := by
  rintro e _ ⟨⟨x,member,_,_,path⟩,_⟩
  change x = 2 at member
  subst x
  rw [ideas.faithful] at path
  have chain := (II.byAnalysis ground.cognition ideas (analysis (· = e)) 2 e rfl).mpr path
  have starts (y) (edge : frame.cause 2 y) : y = 3 ∨ y = 20 := by
    simpa [frame,causes,world,extra,occurs,candidates] using edge
  have dead (y z) (first : y = 3 ∨ y = 20) : ¬ frame.cause y z := by
    rcases first with rfl|rfl <;> simp [frame,causes,world,extra,occurs,candidates]
  cases chain with
  | edge edge => rcases starts _ edge with rfl|rfl <;> exact Or.inl rfl
  | step edge tail =>
    cases tail with
    | edge e | step e _ => exact (dead _ _ (starts _ edge) e).elim

def evidence (report : Bool) : BodyEvidence (observer report) production account 2 Unit where
  event := occurs true
  domain := candidates
  q := probe true
  reg := registered report
  locality := fun u v e agree =>
    CompositeMindTests.evidence.locality u v e (fun x hit => agree x (Or.inl hit))
  readable := by
    intro _ _ u v left right equal a _
    obtain ⟨g,rt⟩ := root IdeaPartTests.foundation
    exact CompositeMindTests.evidence.readable g rt u v left right equal a
      (fun _ _ => Or.inl (Or.inl (IdeaPartTests.onlyRoot rt.1.1.1)))
  covered _ eq := Or.inl eq
  realized := by
    intro x e _ diff
    have hit := (OtherObjectTests.effect true x e).mp diff
    refine ⟨hit,fun sub => ?_⟩
    have zero := onlyRoot sub
    rcases hit with ⟨_,eq⟩|⟨_,_,eq⟩ <;> omega
  extended := rfl
  felt := ⟨3,Or.inl ⟨Or.inl rfl,rfl⟩,
    p12 _ ground (registered report) 2 rfl 3 (Or.inl ⟨Or.inl rfl,rfl⟩)⟩
  vary no := (no rfl).elim
  a5 := allowed report
  add := OtherObjectTests.additive true
  channels := by
    rintro x _ e _ ok ⟨y,rfl,⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩
    · exact ⟨2,rfl,Or.inl ⟨Or.inl rfl,rfl⟩⟩
    · exact (ok.elim (by decide : 3 ≠ 1) (by decide : 3 ≠ 0)).elim
  identify := CompositeMindTests.evidence.identify

def rank (x : Nat) := if x = 20 then 4 else IdeaPartTests.level x

theorem ordered (x y : Nat) (cause : frame.needs y x) : rank x ≤ rank y := by
  simp only [frame,causes,world,extra,occurs,candidates] at cause
  unfold rank IdeaPartTests.level
  repeat' first | omega | split

/-- The added edges do not introduce inputs into any old assembly. -/
def liftAssembly {y : Nat} {slots : Bool → Nat}
    (a : Assembly IdeaPartTests.account y slots)
    (old : y ≠ 4 ∧ y ≠ 20) (small : ∀ j, slots j ≠ 20)
    (levels : a.level = IdeaPartTests.level) :
    Assembly account y slots where
  many := a.many
  distinct := a.distinct
  background := a.background
  separate := a.separate
  joint := by
    intro x
    rw [a.joint x]
    simp [frame,causes,old.1,old.2]
  needed := by
    intro req rule j
    obtain ⟨hit,ne⟩ := (a.joint _).mp (Or.inr ⟨j,rfl⟩)
    exact (rule _).mpr ⟨Or.inl hit,ne⟩
  level := rank
  ordered := ordered
  lower := by
    intro j
    simpa only [levels,rank,ite_eq_right (small j),ite_eq_right old.2] using a.lower j

def assembly : Assembly account 2 parts :=
  liftAssembly IdeaPartTests.assembly (by decide) (by intro j; cases j <;> decide) rfl

def childBuild (j : Bool) : Assembly account (parts j) (children j) :=
  liftAssembly (IdeaPartTests.childBuild j) (by cases j <;> decide)
    (by intro k; cases j <;> cases k <;> decide) rfl

theorem agreement : Agreement ideas 2 parts :=
  ⟨agrees _ (by decide),fun j => agrees _ (by cases j <;> decide)⟩

theorem agree (j k) : IdeaEvents.agrees ideas (children j k) :=
  agrees _ (by cases j <;> cases k <;> decide)

/-- A moving body is indexed by its kind and a distinguishing bit.
A fresh body of kind 8 can take over the old motion. Detached, its
predecessor transmits motion to a different recipient. -/
def profile : Profile W Nat (Nat × Bool) Nat (Nat × Nat) where
  occupant w x := (x,if x = 8 then w.2 else true)
  motion w u := if u.1 = 8 ∧ u.2 ≠ w.2 then 4 else 2
  role u destination := (u.1,destination)

def context (_ : W) := ()

theorem exchanged :
    profile.Exchange children (true,true) (true,false) where
  before := fun _ _ eq => congrArg Prod.fst eq
  after := fun _ _ eq => congrArg Prod.fst eq
  kind _ _ := rfl
  transmitted := by
    intro j k
    by_cases eight : children j k = 8 <;> simp [profile,eight]

theorem leaves : profile.Leaves 8 (true,true) (true,false) := by
  refine ⟨fun y eq => ?_,by decide⟩
  have eight : 8 = y := congrArg Prod.fst eq
  subst y
  exact (by decide : true ≠ false) (congrArg Prod.snd eq)

theorem replacement :
    Replaceable frame 2 profile children context (true,true) := by
  intro j
  refine ⟨!j,(true,false),Or.inr rfl,rfl,exchanged,?_⟩
  cases j <;> exact leaves

theorem limited :
    ByForm frame 2 profile children context ((observer false).view 32) (true,true) := by
  intro v here _ _
  have on : v.1 = true := here.resolve_left (by decide)
  simp [observer,on]

abbrev individual := profile.individual children (true,true)

theorem integrated :
    First (observer false).toActivity 32 ∧
    (∀ j, Composite production ideas (true,true) (ideas.idea (parts j)) (children j) ∧
      ¬ explains account ideas (ideas.idea (parts j)) (· = 32)) ∧
    (∀ j, PartKnowledge.Loss ideas 32 (parts j) (children j) profile
      ((observer false).view 32) (true,true)) ∧
    Missing ((observer false).view 32) individual (true,true) :=
  p24Strict (observer false) ground production (evidence false) assembly agreement childBuild agree
    (atWholeOfAnalysis (analysis _)) replacement limited

theorem hidden : Missing ((observer false).view 32) individual (true,true) :=
  (p24 (observer false) ground production (evidence false) assembly.toFormation
    (fun j => (childBuild j).toFormation) replacement limited).2.2.2

/-- The very same two nested assemblies and the same exchange permit
a more informative view. Knowing the new occupant's distinguishing
bit suffices to recover every original motion in this model. -/
theorem informative :
    First (observer true).toActivity 32 ∧
    Replaceable frame 2 profile children context (true,true) ∧
    (∀ j, Composite production ideas (true,true) (ideas.idea (parts j)) (children j) ∧
      ¬ explains account ideas (ideas.idea (parts j)) (· = 32) ∧
      Settled ((observer true).view 32) (individual j) (true,true)) ∧
    ¬ ByForm frame 2 profile children context ((observer true).view 32) (true,true) := by
  obtain ⟨first,_,nested,_⟩ := p15Strict (observer true) ground production (evidence true)
    assembly agreement childBuild agree (atWholeOfAnalysis (analysis _))
  refine ⟨first,replacement,fun j => ⟨(nested j).1,(integrated.2.1 j).2,?_⟩,?_⟩
  · intro v eq
    have same : (true,true) = v := by cases v; simpa [observer] using eq
    exact congrArg (individual j) same
  · intro read
    exact (by decide : true ≠ false) (congrArg Prod.snd
      (read (true,false) (Or.inr rfl) rfl (Profile.retained exchanged)))

end Ethica.Proofs.II.PartKnowledgeTests
