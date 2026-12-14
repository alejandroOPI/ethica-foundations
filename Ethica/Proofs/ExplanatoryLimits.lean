import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.KnowingParts
import Ethica.Proofs.EncounterLimits
import Ethica.Proofs.RepeatedPerception

namespace Ethica.Proofs.II

open I PartII EssenceProduction Contribution ConstitutiveActs ConstituentBody InTheObject
  PerceptualRange JointContact AnswerParts Form

variable {X A W T Act K D N J L : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body x e : X} {now v : W} {clock : Clock i q part}
  {place : X → X → Prop} {pieces : J → X} {background : X → Prop}
  {children : J → L → X} {subBg : J → X → Prop}

namespace ExplanatoryLimits

/-- A sufficient collection of constitutive acts would have to contain the
external idea. Its object could never be present without the recipient.
Nor could any proper component supply an indispensable input directly. -/
theorem obstruction (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body)
    (form : Physical i m body pieces background)
    (hit : Contact clock m place v body x e)
    (ok : Relative m (i.idea e) part) :
    (∀ w, f.holds w x → clock.occurs w body) ∧
    ∀ j, ¬ Happens q m v (clock.time v) (pieces j) e := by
  have external := (bothNeeded ex.reflects hit ok).2.1
  have base := (only _).mpr rfl
  constructor
  · intro w present
    have on := clock.entries x external w
      (clock.dates.complete _ _ _ ((clock.objects x external w).mpr present))
    have alive := (thinks w).mpr ⟨_,external,on⟩
    have mental := (base.2 w).mpr alive
    apply Classical.byContradiction
    intro absent
    have gap : Apart q body := ⟨w,clock.time w,absent,fun g s => clock.sources g s w⟩
    exact absent ((clock.dates.agreement gap.limited w _).mpr mental)
  rintro j ⟨_,_,_,use⟩
  exact (border ex thinks only form.toFormation j (form.proper j)).2
    (essential (stock := fun z => part (i.idea z)) use (down ex.reflects ok))

/-- The explanation of a higher answer descends by one application of the
II.9 comparison. This works for any collection of rows, even an infinite one. -/
theorem descend (law : IdeaInputs.Reflects i m) (n : Nat) {stock : X → Prop}
    (ok : Relative m (level i body (n+1)) stock) :
    Suffices m body (fun z => stock (level i z (n+1))) := by
  induction n generalizing stock with
  | zero => exact down law ok
  | succ n ih =>
    have lower := down (x := level i body (n+1)) law ok
    exact ih (stock := fun y => stock (i.idea y)) (fun g r k u w _ => lower g r k u w)

/-- Even granting every reflection of this one event cannot supply
both of two different parts. This uses names indexed by attribute. -/
theorem allOrders (law : IdeaInputs.Reflects i m)
    (form : Physical i m body pieces background) (ext : i.aspect e = i.extension) (n : Nat) :
    ¬ Relative m (level i body (n+1)) (fun y => ∃ k, y = level i e (k+1)) := by
  intro ok
  have same (j : J) : pieces j = e := by
    obtain ⟨k,eq⟩ := form.needed _ (descend law n ok) j
    exact (Form.unique (form.extended j) ext (n+1) (k+1) eq).1
  obtain ⟨j,k,diff⟩ := form.many
  exact diff (form.distinct ((same j).trans (same k).symm))

open AnswerOrder

/-- Local comparison for II.29. Vary inputs at a fixed divine source.
The represented difference need only be visible at one common source
setting. No unique attribute or disjointness of names is required. -/
def DetectsAt (r : ModeIdentity.Reading f) (m : Mechanism f Act K D) (x : X) :=
  ∀ g, Root f g → ∀ k u w, u g = w g → m.answer g x k u ≠ m.answer g x k w →
    ∃ row, m.answer g (r.idea x) k (setSource g row (push r.idea r.object u)) ≠
      m.answer g (r.idea x) k (setSource g row (push r.idea r.object w))

theorem atNames (law : IdeaInputs.Reflects i m) (x : X) :
    DetectsAt (ModeIdentity.named i) m x :=
  fun g root k u w _ => law g root x k u w

/-- The matching-order step of II.29 from the failure in II.27.
In particular the inference survives literal identity. -/
theorem reflection {r : ModeIdentity.Reading f}
    (test : DetectsAt r m (r.idea body))
    (loss : ¬ Relative m (r.idea body) (· = r.idea e)) :
    ¬ Relative m (r.idea (r.idea body)) (· = r.idea (r.idea e)) := by
  intro higher
  apply loss
  intro g root k u w same agree
  apply Classical.byContradiction
  intro diff
  obtain ⟨row,ne⟩ := test g root k u w same diff
  apply ne
  apply higher g root
  · simp [setSource]
  rintro y rfl
  simp [setSource,push,r.faithful,agree _ rfl]

/-- I.A6 as a test of agreement. Even with the source row, a proposed
uniform interpreter of all orders must get some answer wrong. The input
assignments here need not occur as states of the actual history. -/
theorem disagreement {y : X}
    (loss : ¬ Relative m y (fun z => ∃ n, z = level i (i.idea e) n))
    (decode : X → K → (K → D → Prop) → (Nat → K → D → Prop) → D) :
    ∃ g, Root f g ∧ ∃ k, ∃ u : Table X K D,
      decode g k (u g) (fun n => u (level i (i.idea e) n)) ≠ m.answer g y k u := by
  apply Classical.byContradiction
  intro none
  have right (g) (r : Root f g) (k) (u : Table X K D) :
      decode g k (u g) (fun n => u (level i (i.idea e) n)) = m.answer g y k u :=
    Classical.byContradiction fun diff => none ⟨g,r,k,u,diff⟩
  apply loss
  intro g r k u w same agree
  have all : (fun n => u (level i (i.idea e) n)) = fun n => w (level i (i.idea e) n) :=
    funext fun n => agree _ ⟨n,rfl⟩
  rw [← right g r k u,← right g r k w,same,all]

end ExplanatoryLimits

/-- II.28. The listed mental inputs occur. The constitutive acts alone cannot
explain the effect, even if every contact recurs at every living date.
Use either an indispensable input from an affected part (Postulate III)
or the possibility of the external body's presence without this recipient. -/
theorem p28 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ y, Object clock person y → domain y)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j))
    (hit : Contact clock m place v body x e)
    (physical : (∃ j, Happens q m v (clock.time v) (pieces j) e) ∨
      (∃ w, f.holds w x ∧ ¬ clock.occurs w body)) :
    Perceived clock m now v (i.idea e) ∧ IncludesNature f e body ∧ IncludesNature f e x ∧
    Happens q m v (clock.time v) (i.idea x) (i.idea e) ∧
    (∀ j, clock.occurs v (i.idea (pieces j)) ∧
      (∀ c, Content f (pieces j) c → Content f e c) ∧
      ¬ Relative m (i.idea (pieces j)) part) ∧
    ¬ Relative m (i.idea e) part := by
  obtain ⟨only,first,_⟩ := II.p13 h book minimal read ex life typed eligible extended a4 a5 free
  have law := tracks h book ex life.away ((only _).mpr rfl) first place
  obtain ⟨seen,left,right,_,other,here,_,mental,_⟩ := jointly h.cognition ex law hit
  have loss := KnowingParts.incomplete h book minimal read ex life typed eligible extended a4 a5 free
    form sub
  refine ⟨seen,left,right,other,?_,?_⟩
  · intro j
    obtain ⟨_,active,cause,_⟩ := AnswerParts.joint ex form.toFormation here mental j
    refine ⟨active,fun c yes => left.2 c ((natureOfCause h.cognition cause).2 c yes),?_⟩
    intro ok
    apply (loss j).1
    exact fun g r k u w same agree => ok g r k u w same (fun y mem => agree y (.inl mem))
  intro ok
  obtain ⟨requires,none⟩ := ExplanatoryLimits.obstruction ex life.thinks only form hit ok
  rcases physical with ⟨j,used⟩|⟨w,present,absent⟩
  · exact none j used
  exact absent (requires w present)

/-- II.29. The idea of the affection (n = 0) fails the II.27 explanation
test. Its idea (n = 1) is an actual exercise of the same mind, yet fails
the corresponding test for the mind. This persists at every finite order. -/
theorem p29 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ y, Object clock person y → domain y)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (form : Physical i m body pieces background)
    (hit : Contact clock m place v body x e) :
    (∀ z, Initial clock.occurs part now z ↔ z = i.idea body) ∧
    Perceived clock m now v (i.idea e) ∧
    ∀ n : Nat, Represents i (level i (i.idea e) (n+1)) (level i (i.idea e) n) ∧
      expression i (level i (i.idea body) n) = expression i (i.idea body) ∧
      Happens q m v (clock.time v) (level i (i.idea body) n) (level i (i.idea e) n) ∧
      ¬ Relative m (level i (i.idea body) n) (fun y => ∃ k, y = level i (i.idea e) k) ∧
      ∀ decode : X → K → (K → D → Prop) → (Nat → K → D → Prop) → D,
        ∃ g, Root f g ∧ ∃ k, ∃ u : AnswerOrder.Table X K D,
          decode g k (u g) (fun j => u (level i (i.idea e) j)) ≠
            m.answer g (level i (i.idea body) n) k u := by
  obtain ⟨only,first,_⟩ := II.p13 h book minimal read ex life typed eligible extended a4 a5 free
  have obj := (only _).mpr rfl
  have law := tracks h book ex life.away obj first place
  have seen := (jointly h.cognition ex law hit).1
  refine ⟨first,seen,fun n => ?_⟩
  obtain ⟨same,rep,atDate⟩ := RepeatedPerception.series ex life.away obj first extended seen n
  have shift (y) (d : Nat) : level i (i.idea y) d = level i y (d+1) := by
    induction d with
    | zero => rfl
    | succ _ ih => exact congrArg i.idea ih
  have loss : ¬ Relative m (level i (i.idea body) n) (fun y => ∃ k, y = level i (i.idea e) k) := by
    simp only [shift]
    exact ExplanatoryLimits.allOrders ex.reflects form hit.2.1 n
  exact ⟨rep,same,(atDate v).1.mp seen,loss,ExplanatoryLimits.disagreement loss⟩

end Ethica.Proofs.II
