import Ethica.Proofs.IdeaEvents
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.IdeaEventTests

open I PartII IdeaEvents

abbrev Trial := Bool × Bool
abbrev both : Trial := (true,true)

/-- Modes 1 and 3 can vary independently. Mode 2 requires both.
The same incidence recurs at the designated ideas 5, 15 and 10. -/
def on (w : Trial) (x : Nat) :=
  x % 4 = 0 ∨ (x % 4 = 1 ∧ w.1) ∨ (x % 4 = 2 ∧ w.1 ∧ w.2) ∨ (x % 4 = 3 ∧ w.2)

def frame : Frame Nat Nat Trial where
  inside := Witness.frame.inside
  cause := Witness.frame.cause
  needs x y := Witness.frame.cause y x
  common _ _ := True
  holds := on
  has := Witness.frame.has
  limitedBy _ _ := False

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := 5*x
  object y := y/5
  faithful := by intro x; omega
  aspect y := if y % 5 = 0 then 0 else 1
  thinking := by intro x; simp

theorem exactDates (x : Nat) : agrees ideas x := by
  intro v
  have rem : 5*x % 4 = x % 4 := by omega
  simp only [frame,ideas,on,rem]

def inputs (e z : Nat) :=
  (e = 2 ∧ (z = 1 ∨ z = 3)) ∨ (e ≠ 2 ∧ e ≠ 0 ∧ z = 0)

/-- Every event has a fixed rule. Zero needs no inputs and
produces all other modes except 2 directly on their schedules.
Both positive inputs into 2 act whenever they occur. -/
def reasons : CausalAccount frame where
  rule e req := req = inputs e
  exerts w z e := if z = 0 then on w e else on w z
  produces := by
    rintro e _ rfl z (⟨rfl,rfl|rfl⟩ | ⟨_,_,rfl⟩)
    · exact Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨by decide,Or.inl rfl⟩
    · exact Or.inl rfl
  external := by
    rintro e _ rfl z h
    unfold inputs at h
    omega
  present := by
    intro w z e h
    split at h
    · subst z
      exact Or.inl rfl
    · exact h
  covers := by
    intro w e live
    refine ⟨inputs e,rfl,?_⟩
    rintro z (⟨rfl,rfl|rfl⟩ | ⟨_,_,rfl⟩)
    · simp [frame,on] at live ⊢
      exact live.1
    · simp [frame,on] at live ⊢
      exact live.2
    · exact live
  sufficient := by
    rintro e _ rfl w active
    by_cases zero : e = 0
    · subst e
      exact Or.inl rfl
    by_cases special : e = 2
    · subst e
      have left : on w 1 := active 1 (Or.inl ⟨rfl,Or.inl rfl⟩)
      have right : on w 3 := active 3 (Or.inl ⟨rfl,Or.inr rfl⟩)
      simp [on,frame] at left right ⊢
      exact ⟨left,right⟩
    exact active 0 (Or.inr ⟨special,zero,rfl⟩)

theorem only {x : Nat} (s : Substance frame x) : x = 0 := (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 :=
    ⟨Or.inl rfl,fun _ h => h.resolve_right (fun h => h.1 rfl)⟩
  refine ⟨?_,fun _ _ h => h,⟨both,0,Or.inl rfl,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨reasons.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (only sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl

def production : Production frame where
  express := Witness.production.express
  articulate x _ _ _ := Witness.production.articulate x 0 Witness.sub (Or.inr rfl)
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

def clock : Scope frame Unit where
  present x w _ := on w x
  direct _ _ := False
  via _ _ := False

def dates : Dating ideas clock where
  dated y w _ := on w (ideas.object y)
  sound _ _ _ := id
  complete x _ _ := by rw [ideas.faithful]; exact id
  realized x _ v _ := by rw [ideas.faithful]; exact exactDates x v

theorem joint :
    input reasons both 1 2 ∧ input reasons both 3 2 ∧
    contributes ideas both 1 2 ∧ contributes ideas both 3 2 ∧
    ∀ x y, Path frame.cause x y ↔
      Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea y) := by
  have all : ∀ z, inputs 2 z → reasons.exerts both z 2 := by
    rintro z (⟨_,rfl|rfl⟩|⟨ne,_⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
    · exact (ne rfl).elim
  have left : input reasons both 1 2 := ⟨_,rfl,Or.inl ⟨rfl,Or.inl rfl⟩,all⟩
  have right : input reasons both 3 2 := ⟨_,rfl,Or.inl ⟨rfl,Or.inr rfl⟩,all⟩
  obtain ⟨_,_,_,_,_,one⟩ := exercised _ ideas ground left
  obtain ⟨_,_,_,_,_,two⟩ := exercised _ ideas ground right
  have back : CausalReading frame := fun _ _ h => .edge h
  exact ⟨left,right,one,two,fun x y => II.byAnalysis ground.cognition ideas
    (back.onTargets (fun _ => True)) x y trivial⟩

theorem actual :
    Included production ideas 0 1 ∧ Included production ideas 0 2 ∧
    frame.holds both (ideas.idea 1) ∧ frame.holds both (ideas.idea 2) ∧
    Path (IdeaOrder frame ideas) (ideas.idea 1) (ideas.idea 2) := by
  have one : ModeWithGap clock 1 :=
    ⟨fun s => Nat.one_ne_zero (only s),fun all => by
      have h := all (false,false) (); simp [clock,on] at h⟩
  have two : ModeWithGap clock 2 :=
    ⟨fun s => (by decide : (2 : Nat) ≠ 0) (only s),fun all => by
      have h := all (false,false) (); simp [clock,on] at h⟩
  obtain ⟨g,r,result⟩ := dated ground production ideas clock dates (w := both) (t := ())
    one two joint.2.2.1.1 joint.2.2.1.2.1 (.edge (reasons.produces 2 _ rfl 1
      (Or.inl ⟨rfl,Or.inl rfl⟩)))
  exact only r.1.1.1 ▸ result

def signal (x : Nat) (w : Trial) := frame.holds w (ideas.idea x)

theorem missingInput :
    ¬ settles ideas (signal 1) both 2 ∧ ¬ settles ideas (signal 3) both 2 ∧
    settles ideas (fun w => (signal 1 w,signal 3 w)) both 2 := by
  have unique : ∀ u, reasons.rule 2 u → ∀ z, inputs 2 z → u z := by
    rintro u rfl _ h
    exact h
  have fires : ∀ z, inputs 2 z → ∀ w, frame.holds w z → reasons.exerts w z 2 := by
    rintro z (⟨_,rfl|rfl⟩|⟨ne,_⟩) w h
    · exact h
    · exact h
    · exact (ne rfl).elim
  have one := joint.2.2.1.1
  have three := joint.2.2.2.1.1
  refine ⟨fun settlesOne => ?_,fun settlesThree => ?_,?_⟩
  · have h := (aloneIff reasons ideas (exactDates 2) (exactDates 1) one rfl unique fires).mp
      settlesOne 3 (Or.inl ⟨rfl,Or.inr rfl⟩) (by decide) (true,false) (by simp [frame,on])
    simp [frame,on] at h
  · have h := (aloneIff reasons ideas (exactDates 2) (exactDates 3) three rfl unique fires).mp
      settlesThree 1 (Or.inl ⟨rfl,Or.inl rfl⟩) (by decide) (false,true) (by simp [frame,on])
    simp [frame,on] at h
  · intro v eq
    have left := (exactDates 1 v).mp (Eq.mp (congrArg Prod.fst eq) ((exactDates 1 both).mpr one))
    have right := (exactDates 3 v).mp (Eq.mp (congrArg Prod.snd eq) ((exactDates 3 both).mpr three))
    apply (exactDates 2 v).mpr
    simp [frame,on] at left right ⊢
    exact ⟨left,right⟩

end Ethica.Proofs.II.IdeaEventTests
