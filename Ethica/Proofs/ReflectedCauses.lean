import Ethica.Proofs.BodilyPresence

namespace Ethica.Proofs.II.ReflectedCauses
open I AnswerOrder AnswerParts
variable {X A W Act K D : Type} {f : Frame X A W}
  {m : Mechanism f Act K D} {i : Ideas f} {x g : X}

/-- If changing the root row alone never changes an answer,
fixing it in the definition of an explanation makes no difference. -/
theorem freeSource (r : Root f g) (indep : Suffices m x (· ≠ g))
    {stock : X → Prop} (ok : Relative m x stock) : Suffices m x stock := by
  intro a ra k u v same
  have eq := r.1.2 a ra.1.1.1
  subst a
  refine (indep g r k u (setSource g (v g) u) ?_).trans (ok g r k _ v ?_ ?_)
  · intro z ne
    simp [setSource,ne]
  · simp [setSource]
  intro z hz
  by_cases eq : z = g
  · simp [eq,setSource]
  simp [setSource,eq,same z hz]

/-- Test exactly which stocks settle the two thoughts with the
source fixed in each. This includes the stock containing every
individual except the idea of the source. -/
def Correspond (i : Ideas f) (m : Mechanism f Act K D) (x : X) :=
  ∀ stock, Relative m (i.idea x) stock ↔ Relative m x (fun z => stock (i.idea z))

theorem exactIff (r : Root f g) (reflects : IdeaInputs.Reflects i m)
    (copy : Copies i m x) :
    Correspond i m x ↔ Suffices m x (· ≠ g) := by
  constructor
  · intro ok
    have lower : Relative m x (fun z => i.idea z ≠ i.idea g) := by
      intro a ra k u v same agree
      have eq := r.1.2 a ra.1.1.1
      subst a
      have all : u = v := by
        funext z
        by_cases e : i.idea z = i.idea g
        · have zEq : z = g := by simpa only [i.faithful] using congrArg i.object e
          exact zEq.symm ▸ same
        exact agree z e
      rw [all]
    have including := down reflects ((ok (· ≠ i.idea g)).mpr lower)
    intro a ra k u v agree
    exact including a ra k u v (fun z ne => agree z (fun e => ne (congrArg i.idea e)))
  intro indep stock
  exact ⟨fun ok a ra k u v _ agree => down reflects ok a ra k u v agree,
    fun ok => up copy (freeSource r indep ok)⟩

/-- Keep the idea of the source available at the second level.
No independence condition on either thought is then necessary. -/
theorem withSource (r : Root f g) (reflects : IdeaInputs.Reflects i m)
    (copy : Copies i m x) (stock : X → Prop) :
    Relative m (i.idea x) (fun z => z = i.idea g ∨ stock z) ↔
      Relative m x (fun z => stock (i.idea z)) := by
  constructor
  · intro ok a ra k u v same agree
    have eq := r.1.2 a ra.1.1.1
    subst a
    apply down reflects ok g r k u v
    rintro z (e|yes)
    · have zEq : z = g := by simpa only [i.faithful] using congrArg i.object e
      exact zEq.symm ▸ same
    exact agree _ yes
  intro ok
  apply up copy
  intro a ra k u v agree
  have eq := r.1.2 a ra.1.1.1
  subst a
  exact ok g r k u v (agree g (.inl rfl)) (fun z yes => agree _ (.inr yes))

open ConstitutiveActs ConstituentBody BodilyPresence InTheObject
  EssenceProduction Contribution Determination III.EssentialInputs
variable {T N : Type} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act}
  {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}

/-- On the clock of II.13 each supplier of II.19 gives paired
exercises in thought. Their comparison needs no chosen regress. -/
theorem exercises (h : Ground f) (book : Account p N) (ex : Exercises i q t m)
    (obj : Object clock person body) (away : ∃ v, ¬ f.holds v person)
    (r : Root f g) (src : Supplier i m body x) (w : W) (live : f.holds w body) :
    ∃ j k z z', sensitive m (i.idea x,j) (i.idea body,k) ∧
      sensitive m (i.idea (i.idea x),j) (i.idea (i.idea body),k) ∧
      From t m book.makes (w,clock.time w) g (i.idea x) j z ∧
      From t m book.makes (w,clock.time w) g (i.idea (i.idea x)) j z' := by
  have gap := (clock.presence away obj).1
  have here := (clock.objects body obj.1 w).mpr live
  have first := (gap.series clock.dates 1).2 w (clock.time w)
  have next := (gap.series clock.dates 2).2 w (clock.time w)
  obtain ⟨_,_,_,j,k,hit⟩ := src
  have one := reflection ex.reflects hit
  have two := reflection ex.reflects one
  obtain ⟨a,ra,act⟩ := I.p26 h p book ex.law ex.positive
  rw [r.1.2 a ra.1.1.1] at act
  obtain ⟨_,left⟩ := (ex.dates (i.idea body) _ _).mp (first.mpr here)
  obtain ⟨_,right⟩ := (ex.dates (i.idea (i.idea body)) _ _).mp (next.mpr here)
  obtain ⟨_,z,leftFrom⟩ := (((act _ _ _).1.mp left).2.2 k).1 _ _ (necessary one)
  obtain ⟨_,z',rightFrom⟩ := (((act _ _ _).1.mp right).2.2 k).1 _ _ (necessary two)
  exact ⟨j,k,z,z',one,two,leftFrom,rightFrom⟩

/-- The idea of the mind and the idea of the body on the clock
of II.13. Compare all sufficient explanations as well as the
exercise of each indispensable supplier. -/
theorem atFirst (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (many : Renewal i m body) (copy : Copies i m (i.idea body)) :
    (∀ z, Initial clock.occurs part now z ↔ z = i.idea body) ∧
    ∃ g, Root f g ∧ Included p i g body ∧ Included p i g (i.idea body) ∧
    (∀ w, (clock.occurs w (i.idea body) ↔ f.holds w person) ∧
      (clock.occurs w (i.idea (i.idea body)) ↔ f.holds w person)) ∧
    (∀ w, f.holds w person → ∃ x y, x ≠ y ∧
      ∀ a, a = x ∨ a = y → ¬ part (i.idea a) ∧
        ∃ j k z z', sensitive m (i.idea a,j) (i.idea body,k) ∧
          sensitive m (i.idea (i.idea a),j) (i.idea (i.idea body),k) ∧
          From t m book.makes (w,clock.time w) g (i.idea a) j z ∧
          From t m book.makes (w,clock.time w) g (i.idea (i.idea a)) j z') ∧
    (∀ stock : X → Prop, Relative m (i.idea (i.idea body)) (fun z => z = i.idea g ∨ stock z) ↔
      Relative m (i.idea body) (fun z => stock (i.idea z))) ∧
    (Correspond i m (i.idea body) ↔ Suffices m (i.idea body) (· ≠ g)) := by
  obtain ⟨only,first,_,_,g,r,_,_,inc⟩ := II.p13 h book minimal read ex life typed eligible
    extended a4 a5 free
  have obj := (only body).mpr rfl
  obtain ⟨gap,base⟩ := clock.presence life.away obj
  have next := (gap.next h p clock.dates).2
  obtain ⟨a,ra,second⟩ := (next.next h p clock.dates).1
  rw [r.1.2 a ra.1.1.1] at second
  refine ⟨first,g,r,inc,second,fun w => ⟨obj.2 w,?_⟩,?_,
    withSource r ex.reflects copy,exactIff r ex.reflects copy⟩
  · exact ((SecondOrder.sameDate clock.dates next.limited w _).symm.trans (obj.2 w))
  intro w live
  obtain ⟨x,y,ne,left,right⟩ := many
  refine ⟨x,y,ne,fun a which => ?_⟩
  have src : Supplier i m body a := which.elim (fun e => e.symm ▸ left) (fun e => e.symm ▸ right)
  exact ⟨outside ex life.thinks only src,exercises h book ex obj life.away r src w ((base w).mpr live)⟩

end Ethica.Proofs.II.ReflectedCauses
