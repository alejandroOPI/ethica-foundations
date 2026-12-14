import Ethica.Proofs.Understanding

namespace Ethica.Proofs.IV

variable {X A W T S O V P : Type} {f : I.Frame X A W} {i : II.Ideas f}

/-- Attend to the present reports and the ideas of their causes.
This construction is shared with V.14. -/
def studyCauses (m : II.Mind i) (y : X) :=
  m.sees y ∨ ∃ a x, m.sees (i.idea a) ∧ f.cause x a ∧ y = i.idea x

structure Student (i : II.Ideas f) where
  Situations : Type
  mind : II.Mind i
  exp : II.Experience mind Situations
  corresponding : II.Correspondence exp
  localReports : II.Supervenes exp
  remove : II.Removable exp mind.body
  affected : ∃ a, mind.event mind.body a

namespace Student

variable (u : Student i)

/-- The student can follow this report to the source and answer
a question about an attribute of that source. -/
def grasps (g : X) (a : A) :=
  studyCauses u.mind (i.idea g) ∧ (II.essenceView i).interpret (i.idea g) a

def recognizes (g event : X) (s : u.Situations) :=
  u.exp.occurs s event ∧ II.Inquiry i (studyCauses u.mind) event g

/-- Joy in understanding is a transition. Here everyone starts
without evidence and gains a settled attribution of their own event. -/
def enjoys (g : X) :=
  III.growth III.blank (II.Reflection u.exp) u.exp.here ∧
  ∀ event, u.mind.event u.mind.body event →
    III.learned III.blank (II.Reflection u.exp) u.exp.here (u.recognizes g event) ∧
    exercises (II.Reflection u.exp) (u.recognizes g event)

theorem access (h : I.Ground f) (p : I.Production f) {g : X} (r : I.Root f g) :
    (∀ a, u.grasps g a) ∧ u.enjoys g := by
  obtain ⟨z,rz,_,_,grasp,_,_,read,paths⟩ :=
    II.conceptReport h p u.exp u.affected (studyCauses u.mind)
      (fun _ seen => Or.inl seen) (fun e seen x cause => Or.inr ⟨e,x,seen,cause,rfl⟩)
  have same := r.1.2 z rz.1.1.1
  subst z
  have united := (II.unitedPresence u.exp h u.corresponding).1.2.2
  obtain ⟨v,absent,_⟩ := u.remove u.exp.here
  have prior : ¬ III.knows III.blank u.exp.here (fun t => u.exp.live t u.mind.mind) :=
    fun known => absent ((united v).mp (known v rfl))
  have learns (a) (occurs : u.mind.event u.mind.body a) :
      III.growth III.blank (II.Reflection u.exp) u.exp.here ∧
      III.learned III.blank (II.Reflection u.exp) u.exp.here (u.recognizes g a) ∧
      exercises (II.Reflection u.exp) (u.recognizes g a) := by
    have stable : PartII.Determines (II.Reflection u.exp) (u.recognizes g a) := by
      intro s t eq
      unfold recognizes
      rw [show u.exp.occurs s a = u.exp.occurs t a from III.reflectedEvent u.exp a s t eq]
    have here : u.recognizes g a u.exp.here := ⟨(u.exp.actual a).mpr occurs,(paths a occurs).1⟩
    have body (t) (yes : u.recognizes g a t) := (united t).mpr
      (u.exp.source t a u.mind.body yes.1 (u.exp.own _ occurs))
    obtain ⟨_,growth,learned,_⟩ := III.firstReflection (U := Unit) u.exp h u.corresponding
      u.localReports u.remove III.blank (fun _ _ _ => rfl) prior _ body
      (fun t eq => Eq.mp (stable _ _ eq) here)
    exact ⟨growth,learned,(exerciseIff _ _).mpr (((rationalQuestions (II.Reflection u.exp)
      (II.Reflection u.exp)).1 _).mpr stable)⟩
  obtain ⟨a,event⟩ := u.affected
  refine ⟨fun attr => ⟨grasp,?_⟩,(learns a event).1,fun e event => (learns e event).2⟩
  rw [read]
  exact r.1.1.2.1 attr

end Student

/-- Independent access. All students may carry out the study together.
Equality concerns the object and extent of the attribute knowledge,
without comparing total emotional intensity. -/
theorem commonStudent (h : I.Ground f) (p : I.Production f) (i : II.Ideas f) (group : P → Student i) :
    ∃ g, I.Root f g ∧ Highest f g ∧ III.Active (II.essenceView i) ∧
      (∀ person, (group person).enjoys g) ∧
      (∀ person a, (group person).grasps g a ↔ f.has g a) ∧
      ∀ left right, (group left).grasps g = (group right).grasps g := by
  obtain ⟨g,r,active,_,highest,_⟩ := highestProfile h i
  have ready (person) := (group person).access h p r
  have all (person a) : (group person).grasps g a ↔ f.has g a :=
    ⟨fun _ => r.1.1.2.1 a,fun _ => (ready person).1 a⟩
  exact ⟨g,r,highest,active,fun person => (ready person).2,all,
    fun left right => funext fun a => propext ((all left a).trans (all right a).symm)⟩

end Ethica.Proofs.IV
