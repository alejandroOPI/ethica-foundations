import Ethica.Proofs.IdentitySynthesis

namespace Ethica.Proofs.I.ProductiveFamily
variable {X A W : Type} {f : Frame X A W}

/-- Within some family of attributes, no finite selection reaches
all effects of that family. Lists may repeat or omit attributes. -/
def Unbounded (e : X → A → Prop) (profile : A → Prop) :=
  ∃ family : A → Prop, (∀ a, family a → profile a) ∧
    ∀ prior : List A, (∀ b ∈ prior, family b) →
      ∃ a x, family a ∧ e x a ∧ ∀ b ∈ prior, ¬ e x b

theorem exactCost (e : X → A → Prop) (profile : A → Prop) :
    ManyWays e profile ↔ Unbounded e profile := by
  constructor
  · rintro ⟨a,x,_,_,yes,later⟩
    refine ⟨fun b => ∃ n, a n = b,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact (yes n).1
    intro prior inside
    have bound : ∃ n, ∀ b ∈ prior, ∃ j, j < n ∧ a j = b := by
      induction prior with
      | nil => exact ⟨0,by simp⟩
      | cons b l ih =>
        obtain ⟨i,rfl⟩ := inside b (by simp)
        obtain ⟨n,h⟩ := ih (fun z mem => inside z (List.mem_cons_of_mem _ mem))
        refine ⟨n+i+1,fun z mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨i,by omega,rfl⟩
        obtain ⟨j,lt,eq⟩ := h z tail
        exact ⟨j,by omega,eq⟩
    obtain ⟨n,h⟩ := bound
    refine ⟨a n,x n,⟨_,rfl⟩,(yes n).2,fun b mem => ?_⟩
    obtain ⟨j,lt,rfl⟩ := h b mem
    exact later j n lt
  rintro ⟨family,within,more⟩
  let L := {l : List A // ∀ b ∈ l, family b}
  have step (l : L) : ∃ p : A × X, family p.1 ∧ e p.2 p.1 ∧ ∀ b ∈ l.val, ¬ e p.2 b := by
    obtain ⟨a,x,spec⟩ := more l.val l.property
    exact ⟨(a,x),spec⟩
  let pick (l : L) := Classical.choose (step l)
  have spec (l : L) := Classical.choose_spec (step l)
  let next (l : L) : L := ⟨(pick l).1 :: l.val,by
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (spec l).1
    exact l.property b tail⟩
  let history : Nat → L := Nat.rec ⟨[],by simp⟩ (fun _ l => next l)
  let a (n) := (pick (history n)).1
  let x (n) := (pick (history n)).2
  have old (i j : Nat) (lt : i < j) : a i ∈ (history j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      change a i ∈ a j :: (history j).val
      by_cases same : i = j
      · rw [same]; exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (ih (by omega))
  have later (i j : Nat) (lt : i < j) : ¬ e (x j) (a i) :=
    (spec (history j)).2.2 _ (old i j lt)
  have yes (i) : e (x i) (a i) := (spec (history i)).2.1
  refine ⟨a,x,?_,?_,fun i => ⟨within _ (spec (history i)).1,yes i⟩,later⟩
  · intro i j eq
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · exact (later i j lt (eq.symm ▸ yes j)).elim
    · exact same
    exact (later j i gt (eq ▸ yes i)).elim
  intro i j eq
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · exact (later i j lt (eq ▸ yes i)).elim
  · exact same
  exact (later j i gt (eq.symm ▸ yes j)).elim

theorem plenitude (h : Ground f) (e : X → A → Prop) :
    ∃ g, Root f g ∧ Necessary f g ∧
      (Plenitude e (f.has g) ↔ Articulate f e ∧ Unbounded e (f.has g)) := by
  obtain ⟨g,r,always,coverage,_⟩ := p16 h e
  exact ⟨g,r,always,and_congr coverage.symm (exactCost _ _)⟩

/-- The whole profile can have a singleton cover while a subfamily
admits none. Literal identity makes thought such a cover. -/
theorem literalLimit (r : II.ModeIdentity.Reading f) (same : ∀ x, r.idea x = x)
    (e : X → A → Prop) (thinks : ∀ x, e (r.idea x) r.thought) :
    ¬ FiniteGrowth e ∧
    (∀ g, Root f g → ∀ x, Effects e (fun a => a = r.thought ∧ f.has g a) x) := by
  have all (x) : e x r.thought := same x ▸ thinks x
  refine ⟨fun growth => ?_,fun g rt x => ⟨_,⟨rfl,rt.1.1.2.1 _⟩,all x⟩⟩
  obtain ⟨x,_,no⟩ := (freshIff _).mp growth [r.thought] r.extension
    (by simp [Ne.symm r.distinct])
  exact no _ (by simp) (all x)

open II II.JointFoundation II.IdentitySynthesis in
theorem realized :
    Unbounded shared.express (F.has 0) ∧ ¬ FiniteGrowth shared.express :=
  ⟨(exactCost _ _).mp abundance.1.2,
    (literalLimit literal (fun _ => rfl) shared.express (fun _ => .inr rfl)).1⟩

end Ethica.Proofs.I.ProductiveFamily
