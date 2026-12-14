import Ethica.Proofs.Striving

namespace Ethica.Proofs.III

open PartIII

variable {X S A W H Rule Move N : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move}

/-- An image can present a power, a combination of powers, alternatives,
or a denial. Conjunction need not mean simultaneous execution. -/
inductive Image (Move : Type) where
  | can (a : Move)
  | both (u v : Image Move)
  | either (u v : Image Move)
  | deny (u : Image Move)

namespace Image

def holds (powers : Move → Prop) : Image Move → Prop
  | can a => powers a
  | both u v => holds powers u ∧ holds powers v
  | either u v => holds powers u ∨ holds powers v
  | deny u => ¬ holds powers u

def positive : Image Move → Prop
  | can _ => True
  | both u v | either u v => positive u ∧ positive v
  | deny _ => False

def affirms (powers : Move → Prop) (u : Image Move) :=
  holds powers u ∧ ¬ holds (fun _ => False) u ∧
    ∀ more, (∀ a, powers a → more a) → holds more u

theorem support {u : Image Move} (pos : positive u) (powers : Move → Prop) :
    ¬ holds (fun _ => False) u ∧
      ∀ more, (∀ a, powers a → more a) → holds powers u → holds more u := by
  induction u with
  | can a => exact ⟨id, fun _ grow => grow a⟩
  | both u v hu hv =>
    obtain ⟨no, up⟩ := hu pos.1
    exact ⟨fun yes => no yes.1, fun more grow yes =>
      ⟨up more grow yes.1, (hv pos.2).2 more grow yes.2⟩⟩
  | either u v hu hv =>
    obtain ⟨no, up⟩ := hu pos.1
    obtain ⟨other, rise⟩ := hv pos.2
    exact ⟨fun yes => Or.elim yes no other,
      fun more grow yes => Or.imp (up more grow) (rise more grow) yes⟩
  | deny => contradiction

end Image

variable (d : Dynamics l o N)

/-- A plan calls for responses from a candidate power. A choice
requires only one executable branch. There is no act of denial. -/
inductive Plan (n : N) : Image Move → Prop where
  | attempt (c) : Plan n (.can (d.response n c))
  | pair {u v} : Plan n u → Plan n v → Plan n (.both u v)
  | left {u v} : Plan n u → Plan n (.either u v)
  | right {u v} : Plan n v → Plan n (.either u v)

def repertoire (n : N) (a : Move) := ∃ c, d.response n c = a

def Motivated (x : X) (u : Image Move) := ∃ n, Striving d x n ∧ Plan d n u

theorem realized {n : N} {u : Image Move} (plan : Plan d n u) :
    Image.holds (repertoire d n) u := by
  induction plan with
  | attempt c => exact ⟨c, rfl⟩
  | pair _ _ a b => exact ⟨a, b⟩
  | left _ a => exact Or.inl a
  | right _ a => exact Or.inr a

theorem executable (n : N) {u : Image Move} (pos : u.positive)
    (holds : Image.holds (repertoire d n) u) : Plan d n u := by
  induction u with
  | can a =>
    obtain ⟨c, rfl⟩ := holds
    exact .attempt c
  | both u v hu hv => exact .pair (hu pos.1 holds.1) (hv pos.2 holds.2)
  | either u v hu hv =>
    exact Or.elim holds (fun a => .left (hu pos.1 a)) (fun a => .right (hv pos.2 a))
  | deny => contradiction

/-- The profile result of III.7 suffices for affirmation, even when
an invisible label prevents identification of the power. -/
theorem motivationIff (b : Embodiment l o p) (x : X) {u : Image Move} (pos : u.positive) :
    Motivated d x u ↔ Image.affirms (repertoire d (d.essence x)) u := by
  constructor
  · rintro ⟨n, strive, plan⟩
    have same := (strivingProfile d b x n).mp strive
    have eq : repertoire d n = repertoire d (d.essence x) := by
      unfold repertoire
      rw [same]
    rw [← eq]
    obtain ⟨no, up⟩ := Image.support pos (repertoire d n)
    exact ⟨realized d plan, no, fun more grow => up more grow (realized d plan)⟩
  · intro yes
    exact ⟨_, (strivingProfile d b x _).mpr rfl, executable d _ pos yes.1⟩

/-- Effort is left independent. The two translation premises govern
active pursuit alone and place no restriction on passive images. -/
theorem positivePursuit (b : Embodiment l o p)
    (x : X) (pursues : Image Move → Prop)
    (form : ∀ u, pursues u → u.positive)
    (origin : ∀ u, pursues u → Motivated d x u) :
    ∀ u, pursues u → Plan d (d.essence x) u ∧
      Image.affirms (repertoire d (d.essence x)) u := by
  intro u effort
  have yes := (motivationIff d b x (form u effort)).mp (origin u effort)
  exact ⟨executable d _ (form u effort) yes.1,yes⟩

end Ethica.Proofs.III
