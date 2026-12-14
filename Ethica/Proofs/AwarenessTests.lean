import Ethica.Proofs.StrivingAwareness
import Ethica.Proofs.StrivingTests
import Ethica.Proofs.MindTests

namespace Ethica.Proofs.III.StrivingTests

open I I.Witness II.Tests V

/-- First coordinate reports the event. The second chooses whether
the contribution is solitary or shared. -/
abbrev TestCase := Bool × Bool

def experience : II.Experience observer TestCase where
  here := (true, false)
  live s := contact.live s.1
  occurs s := contact.occurs s.1
  signal s := contact.signal s.1
  actual := contact.actual
  own := contact.own
  source s := contact.source s.1
  report s := contact.report s.1

def state (s : TestCase) := if s.1 then observer.mind else 0
def partner (s : TestCase) : Option Nat := if s.2 then some 2 else none
def reflected := II.Reflection experience

theorem alive (t) : experience.live t observer.mind ↔ living.alive observer.mind (state t) := by
  change t.1 = true ↔ (if t.1 then 6 else 0) = 6
  cases t.1 <;> decide

theorem corresponds : II.Correspondence experience :=
  ⟨fun s => agreement.complete s.1, fun s => agreement.correct s.1⟩

theorem localEvidence : II.Supervenes experience := fun s t => contactLaw s.1 t.1

theorem canRemove : II.Removable experience observer.body := by
  intro s
  obtain ⟨t, absent, law⟩ := eraseSource _ (contact.own 2 rfl) s.1
  exact ⟨(t,s.2), absent, law⟩

theorem reads (s) : reflected s (presentation.idea 9) ↔ s.1 = true := by
  constructor
  · rintro ⟨y, seen, _⟩
    exact seen.1
  · exact fun yes => ⟨9, ⟨yes, rfl⟩, rfl⟩

def confused : II.Judgment TestCase (Nat → Prop) Bool where
  signal := reflected
  reality s := s.2
  interpret _ := false
  supported s := ⟨(s.1, false), rfl, rfl⟩

noncomputable def answer (signal : Nat → Prop) : Bool := by
  classical
  exact decide (signal (presentation.idea 9))

theorem correct (s) : answer (reflected s) = s.1 := by
  classical
  unfold answer
  cases eq : s.1
  · exact decide_eq_false (fun yes => Bool.false_ne_true (eq.symm.trans ((reads s).mp yes)))
  · exact decide_eq_true ((reads s).mpr eq)

noncomputable def clear : II.Judgment TestCase (Nat → Prop) Bool where
  signal := reflected
  reality s := s.1
  interpret := answer
  supported s := ⟨s, rfl, correct s⟩

theorem bothConditions :
    II.Adequate clear ∧ Active clear ∧ ¬ II.Adequate confused ∧ Passive confused ∧
    Recognizes play experience state clear.signal (play.essence observer.mind) ∧
    Recognizes play experience state confused.signal (play.essence observer.mind) ∧
    II.CanDoubt confused experience.here := by
  have known := awarenessMoves play experience state laws alive corresponds localEvidence
    canRemove ⟨2, rfl⟩ clear rfl
  have unsure := awarenessMoves play experience state laws alive corresponds localEvidence
    canRemove ⟨2, rfl⟩ confused rfl
  have adequate : II.Adequate clear := fun s t same =>
    (correct s).symm.trans ((congrArg answer same).trans (correct t))
  have lack : ¬ II.Adequate confused := fun all =>
    Bool.false_ne_true (all (true,false) (true,true) rfl)
  exact ⟨adequate, known.1 adequate, lack, unsure.2.1 lack, (known.2.2.1 _).mpr rfl,
    (unsure.2.2.1 _).mpr rfl, true, ⟨(true,true), rfl, rfl⟩, Ne.symm Bool.false_ne_true⟩

/-- Knowing that one is striving need not identify the current exercise. -/
theorem hiddenPartner :
    Recognizes play experience state reflected (play.essence observer.mind) ∧
    II.KnowsFrom reflected experience.here (fun t => ∃ a, Exertion play observer.mind (partner t) a) ∧
    ¬ ∃ a, II.KnowsFrom reflected experience.here (fun t => Exertion play observer.mind (partner t) a) := by
  refine ⟨bothConditions.2.2.2.2.1, fun _ _ => ⟨_, (contribution play laws _ _ _).mpr rfl⟩, ?_⟩
  rintro ⟨a, known⟩
  have alone := (contribution play laws _ _ _).mp (known (true, false) rfl)
  have joint := (contribution play laws _ _ _).mp (known (true, true) rfl)
  cases congrArg Prod.snd (alone.trans joint.symm)

/-- The claimant can acknowledge a partner or ignore it. Both
possibilities fit the same causal order and preservation test. -/
def style (ignore : Bool) : Dynamics living order Nat where
  essence := id
  response x c := (x, if ignore then none else c)
  perform r c := (r-1, if ignore then none else c)
  nature _ _ _ := rfl
  internal := by
    intro w x rule acted c
    change rule = x+1 at acted
    subst rule
    rfl

/-- With the cue, the two possibilities coincide at the present
observation. They always differ when the observed event is absent. -/
def styles (cue : Bool) (s : TestCase) := style (s.2 && !(cue && s.1))

def opinion (cue : Bool) : II.Judgment TestCase (Nat → Prop) (Option Nat → Claim) where
  signal := reflected
  reality := actualResponse (m := observer) (styles cue)
  interpret _ := play.response observer.mind
  supported s := ⟨(s.1,false),rfl,rfl⟩

theorem recognition (cue : Bool) :
    awareOfEffort experience state (styles cue) ∧ Passive (opinion cue) ∧
    (awareOfWhich experience state (styles cue) ↔ cue = true) ∧
    (II.CanDoubt (opinion cue) experience.here ↔ cue = false) := by
  have varies (b : Bool) (off : (cue && b) = false) :
      (opinion cue).reality (b,false) ≠ (opinion cue).reality (b,true) := by
    intro eq
    have same := congrArg Prod.snd (congrFun eq (some 2))
    simp [opinion,actualResponse,styles,style,off] at same
  obtain ⟨knows,criterion,_⟩ := ideaOfPower experience state (styles cue) laws alive
    corresponds (a := 2) rfl (opinion cue) rfl rfl
  refine ⟨knows,⟨(false,false),(false,true),rfl,varies false (by simp)⟩,?_⟩
  have doubt : II.CanDoubt (opinion cue) experience.here ↔ cue = false := by
    cases cue
    · exact ⟨fun _ => rfl,fun _ => ⟨_,⟨(true,true),rfl,rfl⟩,Ne.symm (varies true rfl)⟩⟩
    · have clearHere : II.ClearAt (opinion true) experience.here := by
        intro t same
        have seen : reflected experience.here = reflected t := same
        have on := (reads t).mp (seen ▸ (reads experience.here).mpr rfl)
        simp [opinion,actualResponse,styles,experience,on]
      exact ⟨fun yes => (((II.certaintyReport _ _).mp clearHere).2.1 yes).elim,by simp⟩
  exact ⟨by rw [criterion,doubt]; simp,doubt⟩

theorem duplicateNames :
    ¬ Distinguishes tagged ∧
    (observer.mind,true) ≠ tagged.essence observer.mind ∧
    Recognizes tagged experience state reflected (observer.mind,true) ∧
    Recognizes tagged experience state reflected (observer.mind,false) := by
  have knows := (awarenessMoves tagged experience state laws alive corresponds localEvidence
    canRemove ⟨2,rfl⟩ confused rfl).2.2.1
  exact ⟨indistinguishable.2.1,(indistinguishable.2.2 _).2.2,
    (knows _).mpr rfl,(knows _).mpr rfl⟩

end Ethica.Proofs.III.StrivingTests
