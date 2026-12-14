import Ethica.Proofs.FormOfIdea
import Ethica.Proofs.SecondOrder

namespace Ethica.Proofs.II

open I Form

variable {X A W T : Type} {f : Frame X A W} {i : Ideas f} {q : Scope f T} {x : X}

/-- A date witnessing absence of the object while substance is
present. This comparison makes no claim about the date of any idea. -/
def Apart (q : Scope f T) (x : X) :=
  ∃ w t, ¬ q.present x w t ∧ ∀ g, Substance f g → q.present g w t

theorem Apart.limited (away : Apart q x) : ModeWithGap q x := by
  obtain ⟨w,t,miss,all⟩ := away
  exact ⟨fun sub => miss (all x sub),fun every => miss (every w t)⟩

/-- II.8 keeps the idea within the divine order at the very date
when it cannot occur. Realization links the entry in the calendar
to the occurrence of the idea as a thing. -/
theorem Apart.next (away : Apart q x) (h : Ground f) (p : Production f)
    (d : Dating i q) :
    (∃ g, Root f g ∧ Included p i g x) ∧ Apart q (i.idea x) := by
  have finite := away.limited
  obtain ⟨w,t,miss,all⟩ := away
  obtain ⟨g,rt,inside,undated⟩ := undatedIdea h p i q d.dated d.sound miss
  exact ⟨⟨g,rt,inside⟩,w,t,fun here => undated ((d.realized x finite w t).mp here),all⟩

/-- Follow the series in II.21. Each member has the original dates,
including the missing date. No cause of an idea is stipulated. -/
theorem Apart.series (away : Apart q x)
    (d : Dating i q) (n : Nat) :
    Apart q (level i x n) ∧
    ∀ v u, q.present (level i x n) v u ↔ q.present x v u := by
  induction n with
  | zero => exact ⟨away,fun _ _ => Iff.rfl⟩
  | succ n ih =>
    have same (v u) := (SecondOrder.sameDate d ih.1.limited v u).symm.trans (ih.2 v u)
    obtain ⟨w,t,no,all⟩ := away
    exact ⟨⟨w,t,mt (same w t).mp no,all⟩,same⟩

/-- A selected instant of each state records the object accurately
and records substance. No constraint on the dates of other modes. -/
def Registers (q : Scope f T) (x : X) :=
  ∀ w, ∃ t, (q.present x w t ↔ f.holds w x) ∧ ∀ g, Substance f g → q.present g w t

theorem Registers.apart (record : Registers q x) (gap : ∃ w, ¬ f.holds w x) : Apart q x := by
  obtain ⟨w,no⟩ := gap
  obtain ⟨t,correct,all⟩ := record w
  exact ⟨w,t,mt correct.mp no,all⟩

/-- Test the cost of asking merely for some calendar. A single
missing date propagates through every iteration. Conversely put the
whole series on the dates of x, leaving all other names present. -/
theorem calendarIff (T : Type) [Nonempty T] (i : Ideas f) (x : X)
    (gap : ∃ w, ¬ f.holds w x) :
    (∃ q : Scope f T, Nonempty (Dating i q) ∧ Registers q x) ↔
    ∀ n, ¬ Substance f (level i x n) := by
  constructor
  · rintro ⟨q,⟨d⟩,record⟩ n
    exact ((record.apart gap).series d n).1.limited.1
  intro modes
  let q : Scope f T := {
    present := fun z w _ => (∃ n, level i x n = z) → f.holds w x
    direct := fun _ _ => False
    via := fun _ _ => False }
  obtain ⟨t⟩ := ‹Nonempty T›
  have aligned (w) : q.present x w t ↔ f.holds w x :=
    ⟨fun yes => yes ⟨0,rfl⟩,fun yes _ => yes⟩
  refine ⟨q,⟨?_⟩,fun w => ⟨t,aligned w,?_⟩⟩
  · refine ⟨fun y => q.present (i.object y),fun _ _ _ => id,?_,?_⟩
    · intro z v t
      rw [i.faithful]
      exact id
    · intro z finite v t
      rw [i.faithful]
      have member : ∃ n, level i x n = z :=
        Classical.byContradiction fun absent =>
          finite.2 fun _ _ hit => (absent hit).elim
      obtain ⟨n,eq⟩ := member
      exact ⟨fun present _ => present ⟨n+1,congrArg i.idea eq⟩,
        fun present _ => present ⟨n,eq⟩⟩
  · rintro g sub ⟨n,rfl⟩
    exact (modes n sub).elim

/-- The first idea of II.11 as a mode of the very substance in
whose intellect II.8 includes it. The existence of the idea in a
state of the Frame is distinct from its occurrence on a date. -/
theorem firstInTime (a : Activity i) (h : Ground f) (p : Production f)
    (a3 : A3 a) (focus : Focus a x) (absent : ∃ w, ¬ f.holds w x)
    (d : Dating i q) (record : Registers q x) :
    First a (i.idea x) ∧ ¬ Substance f x ∧ ¬ Substance f (i.idea x) ∧
    ∃ g, Root f g ∧ Included p i g x ∧ ModeOf f (i.idea x) g := by
  obtain ⟨_,first,_,rfl,_,mode⟩ := focused h a a3 focus absent
  obtain ⟨⟨g,rt,inside⟩,miss⟩ := (record.apart absent).next h p d
  have mental := miss.limited.1
  obtain ⟨s,link⟩ := (h.classification _).resolve_left mental
  exact ⟨first,mode,mental,g,rt,inside,rt.1.2 s link.1 ▸ link⟩

end Ethica.Proofs.II
