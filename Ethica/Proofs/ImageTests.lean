import Ethica.Proofs.ImageTrials
import Ethica.Proofs.AssociatedImages

namespace Ethica.Proofs.II.ImageTests

open ImageTrials DispositionTests Imagery Coactivation

def quiet (_ _ : Nat) := False

theorem clear (n x) : ¬ veto d 3 quiet n x := by
  rintro ⟨_,_,bad⟩
  exact bad

def stripe (z : Nat) (_ : Unit) := z = 6 ∨ z = 9

def exchange : Balance d 3 stripe where
  count _ _ := 1
  incoming _ _ := 1
  outgoing _ _ := 1
  book _ _ := rfl
  visible n _ := by
    refine ⟨fun _ => by decide,fun _ => ?_⟩
    cases n with
    | zero => exact ⟨6,(eventIff _ _).mpr rfl,.inl rfl⟩
    | succ n => exact ⟨9,(eventIff _ _).mpr rfl,.inr rfl⟩

theorem changedToken (n : Nat) (pos : 0 < n) :
    presents d 3 stripe quiet 0 6 n 4 ∧ ¬ d.event n 3 6 ∧ ¬ frame.holds (d.date n) 4 := by
  have all := untilExcluded d ground reg (hit 4 (.inl rfl)) ⟨(),Or.inl rfl⟩ exchange n
    (fun _ _ _ _ _ _ => Nat.le_refl _) (fun j _ _ => clear j 4)
  exact ⟨all n (Nat.zero_le _) (by omega),by simp [eventIff,Nat.ne_of_gt pos],
    gone n pos 4 (.inl rfl)⟩

theorem fading :
    presents d 3 Eq quiet 0 6 0 4 ∧ (∀ n, ¬ veto d 3 quiet n 4) ∧
    ∀ n, 0 < n → ¬ presents d 3 Eq quiet 0 6 n 4 := by
  have iff := fun n => p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl)
    (marks := Eq) ⟨6,rfl⟩ (Nat.zero_le n) (clear n 4)
  refine ⟨(iff 0).mpr (fun _ eq => ⟨6,(eventIff _ _).mpr rfl,eq⟩),fun _ => clear _ _,?_⟩
  intro n pos appears
  obtain ⟨z,ev,rfl⟩ := (iff n).mp appears 6 rfl
  simp [eventIff,Nat.ne_of_gt pos] at ev

theorem contrary :
    covered d 3 stripe 6 1 ∧ ¬ presents d 3 stripe (fun z x => z = 9 ∧ x = 4) 0 6 1 4 :=
  ⟨fun _ _ => ⟨9,(eventIff _ _).mpr rfl,.inr rfl⟩,
   defeated d ground reg ⟨9,(eventIff _ _).mpr rfl,rfl,rfl⟩⟩

/-- The new event supplies the cue directly. Its other marks are
the physical output of the archive. Only their original sources
are candidates for recall from this encounter. -/
def meeting (t x : Nat) := t = 0 ∧ (x = 4 ∨ x = 10)

def ink (strength x z k : Nat) :=
  x = k ∧ (z = 6 ∨ (z = 9 ∧ (k = 4 ∨ (imprint meeting strength).active 1 4 k)))

theorem trigger (s : Nat) : presents d 3 (ink s 4) quiet 0 6 1 4 := by
  apply (p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl)
    ⟨4,rfl,Or.inl rfl⟩ (by decide) (clear 1 4)).mpr
  rintro _ ⟨rfl,_⟩
  exact ⟨9,(eventIff _ _).mpr rfl,rfl,.inr ⟨rfl,.inl rfl⟩⟩

theorem together :
    ¬ frame.holds (d.date 1) 4 ∧ ¬ frame.holds (d.date 1) 10 ∧
    presents d 3 (ink 2 4) quiet 0 6 1 4 ∧ presents d 3 (ink 2 10) quiet 0 6 1 10 := by
  have input : recorded d account 3 (imprint meeting 2) (ink 2) 0 :=
    fun x met => ⟨6,hit x met.2,fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩⟩
  have link : coupled d 3 (imprint meeting 2) (ink 2) 1 4 :=
    fun _ _ _ key out => ⟨9,(eventIff _ _).mpr rfl,key,.inr ⟨rfl,.inr out⟩⟩
  obtain ⟨z,original,appears⟩ := p18 d ground reg (imprint meeting 2)
    (by decide : 0 < 1) ⟨rfl,.inl rfl⟩ input
    (fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => id) link (trigger 2) 10 ⟨rfl,.inr rfl⟩ (clear 1 10)
  have eq : z = 6 := (eventIff 0 z).mp original.1
  exact ⟨gone 1 (by decide) 4 (.inl rfl),gone 1 (by decide) 10 (.inr rfl),trigger 2,eq ▸ appears⟩

theorem weak :
    presents d 3 (ink 1 4) quiet 0 6 1 4 ∧ ¬ presents d 3 (ink 1 10) quiet 0 6 1 10 := by
  refine ⟨trigger 1,fun appears => ?_⟩
  obtain ⟨z,ev,_,_,response⟩ := appears.2.2.2.2.2.2.2.1 10 ⟨rfl,.inl rfl⟩
  have eq : z = 9 := (eventIff 1 z).mp ev
  subst z
  have active := (response.resolve_left (by decide)).2.resolve_left (by decide)
  have im : (imprint meeting 1).imaged 1 4 10 := by
    intro k h
    change 10 = k at h
    exact h ▸ active
  exact (by decide : ¬ 2 ≤ 1) ((imprintIff meeting 1 1 4 10).mp im).1

end Ethica.Proofs.II.ImageTests
