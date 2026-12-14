import Ethica.Proofs.LimitTests

namespace Ethica.Proofs.I.Circumstances

variable {I X A W Point : Type} {f : Frame X A W}

/-- Keep the attribute fixed. A single background condition may change.
The test applies even to assignments absent from the dated record. -/
def Insensitive (fires : (I → Bool) → Prop) :=
  ∀ (u v : I → Bool) (i : I), (∀ j, j ≠ i → u j = v j) → fires u → fires v

/-- At least one positive case has a finite sufficient description.
No fixed bound on the total number of circumstances is imposed. -/
def Certificate (fires : (I → Bool) → Prop) (u : I → Bool) :=
  ∃ inputs : List I, ∀ v : I → Bool, (∀ i ∈ inputs, v i = u i) → fires v

theorem uniform {fires : (I → Bool) → Prop} {u : I → Bool}
    (single : Insensitive fires) (finite : Certificate fires u) : ∀ v, fires v := by
  classical
  obtain ⟨inputs,forces⟩ := finite
  induction inputs with
  | nil => exact fun v => forces v (by simp)
  | cons i rest ih =>
    apply ih
    intro v agree
    let z := fun j => if j = i then u j else v j
    apply single z v i (by intro j ne; simp [z,ne])
    apply forces
    intro j mem
    rcases List.mem_cons.mp mem with eq | tail
    · simp [z,eq]
    · simp [z,agree j tail]

/-- The response describes what happens when the attribute is supplied.
The observed settings need not realize all possible assignments. -/
structure Response (q : Scope f Point) (a : A) (x : X) (I : Type) where
  setting : W → Point → I → Bool
  fires : (I → Bool) → Prop
  fits : ∀ g, Divine f g → ∀ w t, f.holds w g → f.has g a →
    (q.present x w t ↔ fires (setting w t))

variable {q : Scope f Point} {a : A} {x : X}

theorem atEveryDate (h : Ground f) (r : Response q a x I)
    (single : Insensitive r.fires) {u} (finite : Certificate r.fires u) : Unbounded q x := by
  obtain ⟨g,root,_,aspect⟩ := p19 h
  intro w t
  exact (r.fits g root.1.1 w t (aspect a w).1 (aspect a w).2).mpr (uniform single finite _)

/-- This supplies the missing temporal law for immediate rules.
Ordinary mediated steps still need their own transmission premise. -/
theorem calendar (h : Ground f)
    (tests : ∀ b y, q.direct b y → ∃ r : Response q b y I,
      Insensitive r.fires ∧ ∃ u, Certificate r.fires u)
    (transmit : ∀ y z, q.via y z → ∀ w t, q.present y w t → q.present z w t) :
    DatedLaws q := by
  refine ⟨?_,transmit⟩
  intro _ b y _ direct w t _ _
  obtain ⟨r,single,u,finite⟩ := tests b y direct
  exact atEveryDate h r single finite w t

/-- A response with no finite positive certificate. -/
def cofinal (u : Nat → Bool) := ∀ n, ∃ i, n < i ∧ u i = true

theorem oneEdit : Insensitive cofinal := by
  intro u v i same many n
  obtain ⟨j,big,yes⟩ := many (n+i)
  exact ⟨j,by omega,(same j (by omega)).symm.trans yes⟩

open LimitTests

/-- Keep the dates and the frame of the regress model, but propose
mode 2 as an additional immediate consequence. -/
def candidate : Scope (model false) Bool :=
  { track false with direct := fun b y => b = 0 ∧ (y = 1 ∨ y = 2) }

def infiniteTest : Response candidate 0 2 Nat where
  setting w t _ := w && t
  fires := cofinal
  fits := by
    intro _ _ w t _ _
    change 2 ≤ 1 ∨ w = true ∧ t = true ↔ cofinal (fun _ => w && t)
    constructor
    · rintro (bad | ⟨rfl,rfl⟩) n
      · omega
      · exact ⟨n+1,by omega,rfl⟩
    · intro yes
      obtain ⟨_,_,both⟩ := yes 0
      exact Or.inr (Bool.and_eq_true _ _ |>.mp both)

theorem infiniteChange :
    Ground (model false) ∧ candidate.direct 0 2 ∧ FromAttribute candidate 0 2 ∧
    (∀ w y, (model false).holds w y ↔ ∃ t, candidate.present y w t) ∧
    candidate.present 2 true true ∧ Insensitive infiniteTest.fires ∧
    (∀ u, ¬ Certificate infiniteTest.fires u) ∧ ¬ Unbounded candidate 2 := by
  have gap : ¬ Unbounded candidate 2 := fun all => by
    have impossible := all true false
    simp [candidate,track] at impossible
  have rule : candidate.direct 0 2 := ⟨rfl,Or.inr rfl⟩
  refine ⟨foundation false,rule,(p21 (foundation false) candidate rule).1,?_,
    Or.inr ⟨rfl,rfl⟩,oneEdit,fun u cert =>
      gap (atEveryDate (foundation false) infiniteTest oneEdit cert),gap⟩
  intro w y
  simp [model,candidate,track]

def sensitive : Response candidate 0 2 Nat where
  setting w t _ := w && t
  fires u := u 0 = true
  fits := by intro _ _ w t _ _; simp [candidate,track]

theorem oneCondition :
    Certificate sensitive.fires (fun _ => true) ∧ ¬ Insensitive sensitive.fires ∧
    (∀ w t, sensitive.fires (sensitive.setting w t) ↔
      infiniteTest.fires (infiniteTest.setting w t)) := by
  have cert : Certificate sensitive.fires (fun _ => true) :=
    ⟨[0],fun _ agree => agree 0 (by simp)⟩
  obtain ⟨g,root,_,aspect⟩ := p19 (foundation false)
  refine ⟨cert,fun single => ?_,fun w t => ?_⟩
  · have bad := atEveryDate (foundation false) sensitive single cert true false
    simp [candidate,track] at bad
  · have now := aspect 0 w
    exact (sensitive.fits g root.1.1 w t now.1 now.2).symm.trans
      (infiniteTest.fits g root.1.1 w t now.1 now.2)

end Ethica.Proofs.I.Circumstances
