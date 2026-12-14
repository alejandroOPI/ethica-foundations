import Ethica.Proofs.Imagination

namespace Ethica.Proofs.III

open PartIII

variable {X S A W H Rule Move N : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move}

namespace Image

/-- Removing every capacity tests whether the content itself
requires power, independently of the subject who imagines it. -/
def needsPower (u : Image Move) := ¬ holds (fun _ => False) u

def entails (v u : Image Move) := ∀ powers, holds powers v → holds powers u

/-- For any finite image, a conjunction of available acts suffices to
fix the contribution of the actual repertoire. Additional acts can
still affect denials. A default available act handles the case where
the image mentions no available act. -/
theorem record (powers : Move → Prop) {a : Move} (given : powers a) (u : Image Move) :
    ∃ v : Image Move, v.positive ∧ holds powers v ∧
      ∀ extra, holds extra v →
        (holds extra u ↔ holds (fun m => powers m ∨ extra m) u) := by
  induction u with
  | can m =>
    by_cases yes : powers m
    · exact ⟨can m,True.intro,yes,fun _ seen => ⟨fun _ => Or.inl yes,fun _ => seen⟩⟩
    · exact ⟨can a,True.intro,given,fun _ _ => ⟨Or.inr,fun h => Or.resolve_left h yes⟩⟩
  | both u v left right =>
    obtain ⟨l,posL,okL,fixL⟩ := left
    obtain ⟨r,posR,okR,fixR⟩ := right
    exact ⟨both l r,⟨posL,posR⟩,⟨okL,okR⟩,fun extra yes =>
      and_congr (fixL extra yes.1) (fixR extra yes.2)⟩
  | either u v left right =>
    obtain ⟨l,posL,okL,fixL⟩ := left
    obtain ⟨r,posR,okR,fixR⟩ := right
    exact ⟨both l r,⟨posL,posR⟩,⟨okL,okR⟩,fun extra yes =>
      or_congr (fixL extra yes.1) (fixR extra yes.2)⟩
  | deny u ih =>
    obtain ⟨l,pos,ok,fix⟩ := ih
    exact ⟨l,pos,ok,fun extra yes => not_congr (fix extra yes)⟩

end Image

variable (d : Dynamics l o N)

namespace AffirmPower

/-- Only the chosen branches must be executable. The presence of a
denial elsewhere cannot take away the witness for a successful plan. -/
theorem stable {n : N} {u : Image Move} (plan : Plan d n u)
    (more : Move → Prop) (includeActs : ∀ a, repertoire d n a → more a) :
    Image.holds more u := by
  induction plan with
  | attempt c => exact includeActs _ ⟨c,rfl⟩
  | pair _ _ left right => exact ⟨left,right⟩
  | left _ yes => exact Or.inl yes
  | right _ yes => exact Or.inr yes

/-- Transfer the plan itself along the equality of responses in III.7.
No identification of names for powers is required. -/
theorem transfer {n m : N} {u : Image Move} (same : d.response n = d.response m)
    (plan : Plan d n u) : Plan d m u := by
  induction plan with
  | attempt c => rw [same]; exact .attempt c
  | pair _ _ left right => exact .pair left right
  | left _ yes => exact .left yes
  | right _ yes => exact .right yes

theorem planIff (b : Embodiment l o p) (x : X) (u : Image Move) :
    Motivated d x u ↔ Plan d (d.essence x) u := by
  constructor
  · rintro ⟨n,strives,plan⟩
    exact transfer d ((strivingMoves d b x (d.response n)).mp strives) plan
  · exact fun plan => ⟨_,(strivingMoves d b x _).mpr rfl,plan⟩

/-- For an image pursued through the subject's own plan, the single
remaining test for affirmation is failure at the empty repertoire. -/
theorem planned (b : Embodiment l o p) (x : X) {u : Image Move}
    (effort : Motivated d x u) :
    Image.affirms (repertoire d (d.essence x)) u ↔ u.needsPower := by
  have plan := (planIff d b x u).mp effort
  exact ⟨fun h => h.2.1,fun needs => ⟨realized d plan,needs,stable d plan⟩⟩

/-- Even an image containing essential uses of denial can have a
positive, executable ground. A single finite ground must suffice in
every repertoire where it holds. -/
theorem groundIff (b : Embodiment l o p) (x : X) (u : Image Move) :
    Image.affirms (repertoire d (d.essence x)) u ↔
      u.needsPower ∧ ∃ v : Image Move, v.positive ∧ Motivated d x v ∧ v.entails u := by
  let powers := repertoire d (d.essence x)
  constructor
  · rintro ⟨_,needs,up⟩
    have available : powers (d.response (d.essence x) none) := ⟨none,rfl⟩
    obtain ⟨v,pos,here,fix⟩ := Image.record powers available u
    refine ⟨needs,v,pos,(planIff d b x v).mpr (executable d _ pos here),?_⟩
    exact fun extra yes => (fix extra yes).mpr (up _ (fun _ h => Or.inl h))
  · rintro ⟨needs,v,_,effort,implies⟩
    have plan := (planIff d b x v).mp effort
    exact ⟨implies _ (realized d plan),needs,fun more grow =>
      implies _ (stable d plan more grow)⟩

end AffirmPower

/-- III.54. The exact condition on any pursued image. In the case
of a direct plan, only the empty-repertoire test remains. -/
theorem plannedImage (b : Embodiment l o p) (x : X) (u : Image Move) :
    (u.affirms (repertoire d (d.essence x)) ↔
      u.needsPower ∧ ∃ v, Image.positive v ∧ Motivated d x v ∧ v.entails u) ∧
    (Motivated d x u → Plan d (d.essence x) u ∧
      (u.affirms (repertoire d (d.essence x)) ↔ u.needsPower)) :=
  ⟨AffirmPower.groundIff d b x u,fun effort =>
    ⟨(AffirmPower.planIff d b x u).mp effort,AffirmPower.planned d b x effort⟩⟩

namespace AffirmPower

/-- Track only the moves mentioned in the goal. -/
def mentions (m : Move) : Image Move → Prop
  | .can a => a = m
  | .both u v | .either u v => mentions m u ∨ mentions m v
  | .deny u => mentions m u

theorem sameContent (u : Image Move) (later extra : Move → Prop)
    (same : ∀ m, mentions m u → (later m ↔ extra m)) :
    u.holds later ↔ u.holds extra := by
  induction u with
  | can a => exact same _ rfl
  | both u v left right =>
    exact and_congr (left fun m h => same m (Or.inl h)) (right fun m h => same m (Or.inr h))
  | either u v left right =>
    exact or_congr (left fun m h => same m (Or.inl h)) (right fun m h => same m (Or.inr h))
  | deny u ih => exact not_congr (ih same)

/-- III.55. A later failure costs a specific contribution mentioned
in the image itself, even if the later repertoire adds other powers.
The stronger conclusion that total power falls needs another premise. -/
theorem obstruction (b : Embodiment l o p) (x : X) {v u : Image Move}
    (effort : Motivated d x v) (implies : v.entails u)
    (later : Move → Prop) (blocked : ¬ u.holds later) :
    ∃ c a, Exertion d x c a ∧ mentions a u ∧ ¬ later a := by
  have execute := ((plannedImage d b x v).2 effort).1
  let extra := fun a => repertoire d (d.essence x) a ∨ later a
  have yes := implies extra (stable d execute extra (fun _ h => Or.inl h))
  apply Classical.byContradiction
  intro no
  refine blocked ((sameContent u later extra ?_).mpr yes)
  intro a used
  refine ⟨Or.inr,?_⟩
  rintro (⟨c,real⟩|ok)
  · exact Classical.byContradiction fun missing =>
      no ⟨c,a,(contribution d b x c a).mpr real,used,missing⟩
  · exact ok

end AffirmPower
end Ethica.Proofs.III
