import Ethica.Proofs.Reasons
import Ethica.Proofs.AspectTests
import Ethica.Proofs.DerivationTests

namespace Ethica.Proofs.II.DivineIdeas

open I I.Witness V Tests

/-- Only the thought channel is enabled. The mechanism can realize
each required idea without realizing the rest of the domain. -/
def thinking : Order frame Bool Nat := { order with
  enabled := fun _ x => channel x = 0
  acts := fun _ x a => channel x = 0 ∧ a = x+1
  rule := fun _ _ _ => Iff.rfl }

theorem fromOneAttribute :
    FullThought products thinking.history presentation 0 ∧
    ManyWays (ExpressedIdeas products presentation (presentation.idea 0)) (frame.has 0) ∧
    ¬ Realizes products thinking ∧ ¬ Acting thinking.history true 1 := by
  obtain ⟨_,_,_,mental,_⟩ := sharedModel
  have instances : Particulars basis (fun x => ∃ obj, x = encode obj)
      (basis.name presentation.thought) := mental
  obtain ⟨g,r,full⟩ := fromThought (p := products) ground basis passage presentation instances
    (Order.exerciseLaw thinking) (by
      intro s a attr x _ y aspect _
      have eq : a = 0 := Option.some.inj attr.2.1
      exact ⟨aspect.trans eq,fun _ _ => ⟨y+1,rfl⟩⟩)
  rw [only r.1.1.1] at full
  have missing : channel 1 ≠ 0 := by decide
  refine ⟨full,full.2.2.2 (growthOfDistinctive channelEffects),?_,?_⟩
  · exact fun real => missing (real 0 1 ⟨channel 1,Or.inl rfl,rfl⟩)
  · rintro ⟨_,_,yes,_⟩
    exact missing yes

/-- Thought really is a divine attribute. Some thinking modes are
actual, yet the designated idea of the divine source is disabled. -/
def blocked : Order frame Bool Nat := { order with
  enabled := fun _ y => y ≠ 3
  acts := fun _ y a => y ≠ 3 ∧ a = y+1
  rule := fun _ _ _ => Iff.rfl }

theorem noFormation :
    AttributeOf basis 0 (fun x => ∃ obj, x = encode obj) (some 0) presentation.thought ∧
    FiniteGrowth products.express ∧ ExerciseLaw blocked.history blocked.mechanism ∧
    Acting blocked.history true (presentation.idea 1) ∧
    ¬ Acting blocked.history true (presentation.idea 0) ∧
    ¬ CanThink products blocked.mechanism presentation := by
  obtain ⟨_,_,_,mental,_⟩ := sharedModel
  obtain ⟨g,a,r,attr⟩ := byRecognition ground products.articulate basis passage mental
  have eq : a = 0 := Option.some.inj attr.2.1
  rw [only r.1.1.1,eq] at attr
  have no : ¬ Acting blocked.history true (presentation.idea 0) := by
    rintro ⟨_,_,bad,_⟩
    exact bad rfl
  have act : blocked.acts true (presentation.idea 1) 7 := ⟨by change 6 ≠ 3; decide,rfl⟩
  refine ⟨attr,growthOfDistinctive channelEffects,Order.exerciseLaw blocked,
    ⟨⟨7,act⟩,7,act⟩,no,?_⟩
  intro can
  obtain ⟨s,rs,_,_,all,_⟩ := fromCandidates ground products (Order.exerciseLaw blocked) presentation can
  exact no ((all 0).2.2 true)

/-- Two distinct modes can both present the same object under
thought. Each input still has a designated faithful encoding. -/
def twins : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := 2*x+1
  object y := (y-1)/2
  faithful x := by omega
  aspect _ := 0
  thinking _ := rfl

theorem duplicate :
    Ground frame ∧ FullThought production order.history twins 0 ∧
    ModeOf frame 1 0 ∧ ModeOf frame 2 0 ∧
    (∀ w, Acting order.history w 1 ∧ Acting order.history w 2) ∧
    CompleteIdea twins 1 ∧ CompleteIdea twins 2 ∧ twins.object 1 = twins.object 2 ∧
    ManyWays (ExpressedIdeas production twins 1) (frame.has 0) ∧
    ManyWays (ExpressedIdeas production twins 2) (frame.has 0) ∧
    DiscernibleOn frame (CompleteIdea twins) ∧ ¬ ContentSuffices twins := by
  have law := Order.exerciseLaw order
  have can : CanThink production order.mechanism twins :=
    fun _ _ _ _ => ⟨trivial,fun _ _ => ⟨_,rfl⟩⟩
  obtain ⟨s,rs,full⟩ := fromCandidates ground production law twins can
  obtain ⟨g,r,_,_,which,many,unique⟩ := uniquenessOfCandidates ground production law twins can
  rw [only rs.1.1.1] at full
  rw [only r.1.1.1] at which many unique
  have left : CompleteIdea twins 1 := ⟨rfl,(which 1).mpr rfl⟩
  have right : CompleteIdea twins 2 := ⟨rfl,(which 2).mpr rfl⟩
  have growth := growthOfDistinctive I.Witness.privateEffects
  have live (w x) : Acting order.history w x := ⟨⟨x+1,rfl⟩,x+1,rfl⟩
  have sep : DiscernibleOn frame (CompleteIdea twins) := fun x y _ _ => Witness.separate x y
  exact ⟨ground,full,ScopeTests.mode (by decide),ScopeTests.mode (by decide),
    fun w => ⟨live w 1,live w 2⟩,left,right,rfl,many 1 left growth,many 2 right growth,sep,
    fun enough => (by decide : (2 : Nat) ≠ 1) (unique.mpr ⟨enough,sep⟩ 2 right)⟩

/-- The two modes still exist. This reading admits only odd
numbers as presentations under thought. -/
def restricted : Ideas frame := { twins with
  aspect := fun y => if y % 2 = 1 then 0 else 1
  thinking := by intro x; change (if (2*x+1) % 2 = 1 then 0 else 1) = 0; split <;> omega }

theorem onePresentation :
    ContentSuffices restricted ∧ ∀ y, CompleteIdea restricted y ↔ y = 1 := by
  have can : CanThink production order.mechanism restricted :=
    fun _ _ _ _ => ⟨trivial,fun _ _ => ⟨_,rfl⟩⟩
  obtain ⟨g,r,whole,_,which,_,unique⟩ :=
    uniquenessOfCandidates ground production (Order.exerciseLaw order) restricted can
  rw [only r.1.1.1] at whole which unique
  have one (y) (complete : CompleteIdea restricted y) : y = 1 := by
    have zero : (y-1)/2 = 0 := (which y).mp complete.2
    have odd : (if y % 2 = 1 then 0 else 1) = 0 := complete.1
    split at odd <;> omega
  exact ⟨(unique.mp one).1,fun y => ⟨one y,fun eq => eq.symm ▸ whole⟩⟩

namespace Unmarked

abbrev world := ReasonTests.restricted false true

/-- Keep the two modes presenting 0 under thought. Do not count the
substance itself as one of the modes of thinking. -/
def pair : Ideas world where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := twins.idea
  object := twins.object
  faithful := twins.faithful
  aspect y := if y = 0 then 1 else 0
  thinking := by intro x; simp [twins]

def causes : Production world :=
  ⟨production.express,production.articulate,fun s x a sub _ expr =>
    ⟨.inr rfl,production.efficacy s x a sub (.inl (only sub)) expr⟩⟩

def schedule : Order world Bool Nat where
  initial := order.initial
  source := order.source
  divine _ := ⟨sub,fun _ => .inl rfl,⟨id,fun _ _ eq => eq,fun _ => .inl rfl⟩,
    fun ⟨_,st,ne,_⟩ => ne (only st)⟩
  law := order.law
  acts := order.acts
  enabled := order.enabled
  rule := order.rule
  event := order.event

/-- II.3 (candidates) with production and actual acts. Equal content now fixes every
feature and modification, yet two complete presentations remain. -/
theorem sameTests :
    Ground world ∧ FullThought causes schedule.history pair 0 ∧
    ContentSuffices pair ∧ CompleteIdea pair 1 ∧ CompleteIdea pair 2 ∧
    (∀ w, Acting schedule.history w 1 ∧ Acting schedule.history w 2) ∧
    ¬ DiscernibleOn world (CompleteIdea pair) := by
  have h := ReasonTests.scopedGround false true
  have law := Order.exerciseLaw schedule
  have can : CanThink causes schedule.mechanism pair :=
    fun _ _ _ _ => ⟨trivial,fun _ _ => ⟨_,rfl⟩⟩
  obtain ⟨g,r,full⟩ := fromCandidates h causes law pair can
  obtain ⟨s,rs,_,_,which,_,unique⟩ := uniquenessOfCandidates h causes law pair can
  rw [only r.1.1.1] at full
  rw [only rs.1.1.1] at which unique
  have nonzero (y) (c : CompleteIdea pair y) : y ≠ 0 := by
    rintro rfl
    exact Nat.one_ne_zero c.1
  have equal : ContentSuffices pair := by
    intro y z cy cz _
    have hy := nonzero y cy
    have hz := nonzero z cz
    constructor
    · intro a
      simp [world,ReasonTests.restricted,hy,hz]
    · intro x
      simp [Modifications,world,ReasonTests.restricted,frame,hy,hz]
  have active (x w) : Acting schedule.history w x := ⟨⟨x+1,rfl⟩,x+1,rfl⟩
  have two : CompleteIdea pair 2 := ⟨rfl,(which 2).mpr rfl⟩
  exact ⟨h,full,equal,⟨rfl,(which 1).mpr rfl⟩,two,fun w => ⟨active _ w,active _ w⟩,
    fun sep => (by decide : (2 : Nat) ≠ 1) (unique.mpr ⟨equal,sep⟩ 2 two)⟩

end Unmarked
end Ethica.Proofs.II.DivineIdeas
