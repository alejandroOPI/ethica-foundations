import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.BodilyPresenceTests

namespace Ethica.Proofs.II.ModeIdentityTests
open I PartII PerceptualRangeTests ModeIdentity

/-- Use the same Ground as II.13. Every individual is expressed
under thought and extension. These are the two attributes chosen
by the reading of the same frame with names. -/
def production : Production frame where
  express x a := x = 0 ∨ a = ideas.thought ∨ a = ideas.extension
  articulate _ _ _ _ := ⟨_,.inr (.inl rfl)⟩
  efficacy _ _ _ sub _ _ := .inl (Witness.only sub)

/-- A competing assignment exchanges 3 and 17. Both are absent
together. Every other individual, including the source, is fixed. -/
def assign (exchange : Bool) (x : Nat) :=
  if exchange then if x = 3 then 17 else if x = 17 then 3 else x else x

theorem undo (b x) : assign b (assign b x) = x := by
  cases b <;> simp [assign]
  by_cases three : x = 3 <;> by_cases many : x = 17 <;> simp_all

def reading (b : Bool) : Reading frame where
  thought := ideas.thought
  extension := ideas.extension
  distinct := ideas.distinct
  idea := assign b
  object := assign b
  faithful := undo b
  aspect := production.express
  thinking _ := .inr (.inl rfl)

theorem zero (b x) : assign b x = 0 ↔ x = 0 := by
  cases b <;> simp [assign]
  by_cases three : x = 3 <;> by_cases many : x = 17 <;> simp_all

theorem orders (b) : Parallel (reading b) ∧
    (∀ x y, frame.cause x y ↔ frame.cause ((reading b).idea x) ((reading b).idea y)) ∧
    ∀ w x, frame.holds w x ↔ frame.holds w ((reading b).idea x) := by
  refine ⟨(cost ground.cognition _).mpr (fun _ _ need => .edge need),?_,?_⟩
  · intro x y
    simp [frame,reading,zero]
  intro w x
  cases b <;> simp [frame,reading,assign]
  by_cases three : x = 3 <;> by_cases many : x = 17 <;> simp_all

theorem independence :
    Ground frame ∧ (∃ g, Root frame g ∧ ModeOf frame 3 g ∧ ModeOf frame 17 g) ∧
    frame.cause 5 3 ∧ frame.holds now 3 ∧ ¬ frame.holds none 3 ∧
    Parallel (reading false) ∧ Parallel (reading true) ∧
    (reading false).aspect = (reading true).aspect ∧
    (reading false).idea 3 = 3 ∧ (reading true).idea 3 ≠ 3 ∧
    (reading false).aspect 3 ideas.extension ∧ (reading false).aspect 3 ideas.thought := by
  obtain ⟨g,r⟩ := root ground
  have eq := Witness.only r.1.1.1
  subst g
  exact ⟨ground,⟨0,r,⟨r.1.1.1,by decide,.inr rfl,.inl rfl⟩,
    ⟨r.1.1.1,by decide,.inr rfl,.inl rfl⟩⟩,.inr (by decide),.inl (by decide),
    by simp [frame],(orders false).1,(orders true).1,rfl,rfl,by decide,.inr (.inr rfl),.inr (.inl rfl)⟩

/-- Even preserving every date in the II.13 calendar leaves the
exchange possible. The particular exercise of II.19 detects it. -/
theorem dates (b w x) : q.present x w () ↔ q.present ((reading b).idea x) w () := by
  by_cases three : x = 3
  · subst x
    cases b <;> simp [reading,assign,q,present]
  by_cases other : x = 17
  · subst x
    cases b <;> simp [reading,assign,q,present]
  cases b <;> simp [reading,assign,three,other]

open BodilyPresenceTests InTheObject
theorem exercise (b) :
    Happens q full now () ((reading b).idea 3) ((reading b).idea 7) ↔
      (reading b).idea 3 = 3 := by
  cases b
  · exact iff_of_true (seven (v := now) (by decide)).1 rfl
  refine iff_of_false ?_ (by decide)
  rintro ⟨_,j,k,hit⟩
  have used := III.EssentialInputs.necessary hit
  change (AnswerPartsTests.link 17 7 ∨ AnswerPartsTests.extra false 7 ∧ _) at used
  simp [AnswerPartsTests.link,ConstituentBodyTests.partner,AnswerPartsTests.extra] at used

theorem unqualified :
    ¬ (∀ x y, (reading false).aspect x ideas.extension →
      (reading false).aspect y ideas.thought → ¬ frame.cause x y) :=
  conflict (reading false) (x := 3) (y := 7) (.inr (.inr rfl)) rfl (.inr (by decide))

end Ethica.Proofs.II.ModeIdentityTests
