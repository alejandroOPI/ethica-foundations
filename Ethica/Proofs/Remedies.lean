import Ethica.Proofs.Arrangement

namespace Ethica.Proofs.V

variable {X A W : Type} {f : I.Frame X A W}

theorem p7 (reason distraction : Nat → Nat) (gain : ∀ t, reason t < reason (t+1))
    (limit : Nat) (bounded : ∀ t, distraction t ≤ limit) :
    ∃ n, ∀ t, n ≤ t → distraction t < reason t := by
  have lower (t : Nat) : t ≤ reason t := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (gain n)
  exact ⟨limit+1, fun t after =>
    Nat.lt_of_le_of_lt (bounded t) (Nat.lt_of_lt_of_le after (lower t))⟩

theorem p8 (causes extra : List Nat) (fresh : ∃ n, n ∈ extra ∧ 0 < n) :
    causes.sum < (extra ++ causes).sum := by
  have added : 0 < extra.sum := by
    induction extra with
    | nil => simp at fresh
    | cons n ns ih =>
      obtain ⟨k, mem, pos⟩ := fresh
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with eq | tail
      · omega
      · have := ih ⟨k, tail, pos⟩
        omega
  rw [List.sum_append]
  omega

theorem p9 (few many small large : Nat) (more : few < many)
    (positive : 0 < few * large) (same : few * large = many * small) :
    small < large ∧ many * small * small < few * large * large := by
  have lt := PartV.e5p9 few many large small more (Nat.pos_of_mul_pos_left positive) same
  rw [← same]
  exact ⟨lt, Nat.mul_lt_mul_of_pos_left lt positive⟩

theorem preimage (i : II.Ideas f) (plan : List X)
    (clear : ∀ y, y ∈ plan → i.idea (i.object y) = y) :
    ∃ bodies : List X, bodies.map i.idea = plan := by
  refine ⟨plan.map i.object, ?_⟩
  induction plan with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons]
    rw [clear y List.mem_cons_self, ih (fun z hz => clear z (List.mem_cons_of_mem y hz))]

theorem commonGround (h : I.Ground f) (i : II.Ideas f) :
    ∃ g, I.Root f g ∧ ∀ x, f.inside (i.idea x) g ∧ (x = g ∨ f.needs x g) := by
  obtain ⟨g, r, _, _, all⟩ := II.groundReport h i
  refine ⟨g, r, fun x => ⟨(r.2 _).1, ?_⟩⟩
  simpa only [i.faithful] using all x

end Ethica.Proofs.V
