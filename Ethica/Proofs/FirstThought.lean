import Ethica.Proofs.ActsOfThought
import Ethica.Proofs.HumanEssence

namespace Ethica.Proofs.II.FirstThought

open I

variable {X A W : Type} {f : Frame X A W} {i : Ideas f} (a : Activity i)

/-- Order just the objects of constitutive ideas by the priority of
their ideas. No termination requirement is imposed on other acts. -/
def earlier (x y : X) :=
  a.act (i.idea x) ∧ a.act (i.idea y) ∧ a.before (i.idea x) (i.idea y)

def wellFounded := WellFounded (earlier a)

def minimal (x : X) :=
  a.act (i.idea x) ∧ ∀ y, a.act (i.idea y) → ¬ a.before (i.idea y) (i.idea x)

/-- Every two constitutive ideas admit a common predecessor, possibly
one of the two. There is no designated object of thought. -/
def directed :=
  ∀ x y, a.act (i.idea x) → a.act (i.idea y) →
    ∃ z, a.act (i.idea z) ∧ (i.idea z = i.idea x ∨ a.before (i.idea z) (i.idea x)) ∧
      (i.idea z = i.idea y ∨ a.before (i.idea z) (i.idea y))

/-- Only the step from a prior idea through another idea to an act
that is not itself an idea needs transitivity. -/
def transitive :=
  ∀ x y z, a.act (i.idea x) → a.act (i.idea y) → a.act z → i.idea (i.object z) ≠ z →
    a.before (i.idea x) (i.idea y) → a.before (i.idea y) z → a.before (i.idea x) z

theorem someIdea (a3 : A3 a) : ∃ x, a.act (i.idea x) := by
  obtain ⟨y,act⟩ := a.thinking
  by_cases eq : i.idea (i.object y) = y
  · exact ⟨_,eq.symm ▸ act⟩
  · obtain ⟨x,member,_⟩ := a3 y act eq
    exact ⟨x,member⟩

theorem someMinimal (a3 : A3 a) (wf : wellFounded a) : ∃ x, minimal a x := by
  obtain ⟨x,hx⟩ := someIdea a a3
  have descend (z) : a.act (i.idea z) → ∃ y, minimal a y := by
    induction z using (show WellFounded (earlier a) from wf).induction with
    | h z ih =>
      intro hz
      by_cases prev : ∃ y, a.act (i.idea y) ∧ a.before (i.idea y) (i.idea z)
      · obtain ⟨y,act,before⟩ := prev
        exact ih y ⟨act,hz,before⟩ act
      · exact ⟨z,hz,fun y hy before => prev ⟨y,hy,before⟩⟩
  exact descend x hx

/-- A3 forces any first act to be an idea. -/
theorem canonical (a3 : A3 a) {y : X} (first : First a y) :
    i.idea (i.object y) = y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,live,prior⟩ := a3 y first.1 no
  rcases first.2 _ live with eq | next
  · rw [eq] at prior
    exact a.asymmetric _ _ prior prior
  · exact a.asymmetric _ _ prior next

/-- Pairwise direction turns a minimal idea into one preceding
all other ideas. A3 then takes care of the remaining acts. -/
theorem firstOfMinimal (a3 : A3 a) (chain : transitive a) (pair : directed a)
    {x : X} (low : minimal a x) : First a (i.idea x) := by
  have prior (y) (act : a.act (i.idea y)) :
      i.idea x = i.idea y ∨ a.before (i.idea x) (i.idea y) := by
    obtain ⟨z,hz,left,right⟩ := pair x y low.1 act
    exact (left.resolve_right (low.2 _ hz)) ▸ right
  refine ⟨low.1,fun z hz => ?_⟩
  by_cases eq : i.idea (i.object z) = z
  · rw [← eq] at hz ⊢
    exact prior _ hz
  obtain ⟨y,act,step⟩ := a3 z hz eq
  rcases prior y act with same | before
  · exact Or.inr (same.symm ▸ step)
  · exact Or.inr (chain x y z low.1 act hz eq before step)

theorem firstIff (a3 : A3 a) (wf : wellFounded a) (chain : transitive a) :
    (∃ y, First a y) ↔ directed a := by
  constructor
  · rintro ⟨y,first⟩ x z hx hz
    refine ⟨i.object y,?_⟩
    rw [canonical a a3 first]
    exact ⟨first.1,first.2 _ hx,first.2 _ hz⟩
  · intro pair
    obtain ⟨_,low⟩ := someMinimal a a3 wf
    exact ⟨_,firstOfMinimal a a3 chain pair low⟩

/-- II.11 without the single-object restriction. Only the objects
of minimal ideas need admit absence. The present activity supplies
the other witness required by II.10. -/
theorem actual (a4 : I.A4 f) (r : SubstanceReasons f) (a3 : A3 a)
    (wf : wellFounded a) (chain : transitive a) (pair : directed a)
    (gap : ∀ x, minimal a x → ∃ w, ¬ f.holds w x) :
    ∃ x, First a (i.idea x) ∧ (∀ y, First a y → y = i.idea x) ∧
      f.holds a.now x ∧ ¬ Substance f x := by
  obtain ⟨x,low⟩ := someMinimal a a3 wf
  have first := firstOfMinimal a a3 chain pair low
  have live := a.fidelity x (a.actual _ low.1)
  refine ⟨x,first,?_,live,fun sub => p10 a4 r ⟨_,live⟩ (gap _ low) x sub (fun _ => Iff.rfl)⟩
  intro y hy
  exact (hy.2 _ first.1).resolve_right fun before =>
    (first.2 y hy.1).elim (fun same => by rw [same] at before; exact a.asymmetric _ _ before before)
      (a.asymmetric _ _ before)

/-- Recover the gap from II.A1 about the person. For this route one
must explain why the object's presence would bring its idea with it
and why that particular idea requires the person. Present fidelity
alone points in the opposite direction. -/
theorem fromHuman (a4 : I.A4 f) (r : SubstanceReasons f) (a3 : A3 a)
    (wf : wellFounded a) (chain : transitive a) (pair : directed a)
    {human : X} (absent : ∃ w, ¬ f.holds w human)
    (represented : ∀ x, minimal a x → ∀ w, f.holds w x → f.holds w (i.idea x))
    (belongs : ∀ x, minimal a x → ∀ w, f.holds w (i.idea x) → f.holds w human) :
    ∃ x, First a (i.idea x) ∧ (∀ y, First a y → y = i.idea x) ∧
      f.holds a.now x ∧ ¬ Substance f x := by
  obtain ⟨w,gap⟩ := absent
  exact actual a a4 r a3 wf chain pair fun x low =>
    ⟨w,fun here => gap (belongs x low w (represented x low w here))⟩

end Ethica.Proofs.II.FirstThought
