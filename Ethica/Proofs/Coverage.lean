import Ethica.Proofs.Independence

namespace Ethica.Proofs.I

variable {X A W : Type} (f : Frame X A W)

def Universal := ∃ s, Substance f s ∧ ∀ a, f.has s a

def FiniteCoverage := ∀ attrs : List A, ∃ s,
  Substance f s ∧ ∀ a, a ∈ attrs → f.has s a

def Hub (a : A) := ∀ b, ∃ s, Substance f s ∧ f.has s a ∧ f.has s b

theorem coverage (unity : AttributeUnity f) (anchor : A) :
    Universal f ↔ Hub f anchor := by
  constructor
  · rintro ⟨s, sub, all⟩ b
    exact ⟨s, sub, all anchor, all b⟩
  · intro joint
    obtain ⟨s, sub, has, _⟩ := joint anchor
    refine ⟨s, sub, fun b => ?_⟩
    obtain ⟨t, st, link, other⟩ := joint b
    exact (unity t s st sub ⟨anchor, link, has⟩ b).mp other

theorem hub_iff_pairwise (unity : AttributeUnity f) (anchor : A) :
    Hub f anchor ↔ Pairwise f := by
  constructor
  · intro hub
    obtain ⟨s, sub, all⟩ := (coverage f unity anchor).mpr hub
    exact fun a b => ⟨s, sub, all a, all b⟩
  · exact fun joint => joint anchor

theorem equivalences (unity : AttributeUnity f) (anchor : A) :
    (Universal f ↔ Hub f anchor) ∧ (Hub f anchor ↔ Pairwise f) ∧
    (Pairwise f ↔ FiniteCoverage f) := by
  refine ⟨coverage f unity anchor, hub_iff_pairwise f unity anchor, ?_, ?_⟩
  · intro joint
    obtain ⟨s, sub, all⟩ := (coverage f unity anchor).mpr (joint anchor)
    exact fun _ => ⟨s, sub, fun a _ => all a⟩
  · intro finite a b
    obtain ⟨s, sub, has⟩ := finite [a,b]
    exact ⟨s, sub, has a (by simp), has b (by simp)⟩

theorem Models.finiteInsufficient :
    FiniteCoverage Models.overlapping ∧ ¬ Universal Models.overlapping := by
  constructor
  · intro attrs
    refine ⟨attrs.sum+1, Models.sub _ _ _, fun a mem => ?_⟩
    change attrs.sum+1 ≠ a
    have bound : a ≤ attrs.sum := by
      induction attrs with
      | nil => cases mem
      | cons b rest ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp mem with same | tail
        · exact same ▸ Nat.le_add_right _ _
        · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)
    omega
  · rintro ⟨s, _, all⟩
    exact all s rfl

theorem Models.isolated :
    ¬ ∃ a, Hub Models.islands a := by
  rintro ⟨a, hub⟩
  obtain ⟨s, _, h, k⟩ := hub (a+1)
  exact (Nat.ne_of_lt (Nat.lt_succ_self a)) (Eq.trans (Eq.symm h) k)

namespace Twins

abbrev T := Bool × Bool

def bearer (x : T) : T := (x.1, true)

def frame : Frame T Nat Unit where
  inside x s := bearer x = s
  needs x s := bearer x = s
  cause s x := bearer x = s
  common _ _ := True
  holds _ _ := True
  has x a := x.2 = true ∨ (a == 0) = x.1
  limitedBy _ _ := False

theorem sub (b : Bool) : Substance frame (b, true) :=
  ⟨rfl, fun _ eq => Eq.symm eq⟩

theorem all {x} (s : Substance frame x) (a) : frame.has x a :=
  Or.inl (congrArg Prod.snd s.1).symm

theorem apart : Discernible frame := by
  rintro ⟨b, c⟩ ⟨d, e⟩ ne
  cases c <;> cases e
  · cases b <;> cases d
    · exact (ne rfl).elim
    · exact ⟨.feature 1, Or.inr rfl, by simp [evaluate, frame]⟩
    · exact ⟨.feature 0, Or.inr rfl, by simp [evaluate, frame]⟩
    · exact (ne rfl).elim
  · exact ⟨.negate (.affection (d, false)), fun h => Bool.noConfusion (congrArg Prod.snd h.1),
      fun h => h ⟨rfl, by simp⟩⟩
  · exact ⟨.affection (b, false), ⟨rfl, by simp⟩, fun h => Bool.noConfusion (congrArg Prod.snd h.1)⟩
  · exact ⟨.affection (b, false), ⟨rfl, by simp⟩, fun h => ne h.1⟩

theorem duplicate :
    Models.Laws frame ∧ Discernible frame ∧ AttributeUnity frame ∧ Explanation frame ∧
    Abundant Nat ∧ Pairwise frame ∧ Universal frame ∧ ¬ FixedModes frame ∧
    ¬ ∃ g, ∀ s, Substance frame s → s = g := by
  have unity : AttributeUnity frame :=
    fun _ _ sx sy _ a => ⟨fun _ => all sy a, fun _ => all sx a⟩
  have both : Pairwise frame := fun a b => ⟨_, sub true, all (sub true) a, all (sub true) b⟩
  have ne : (false, true) ≠ (true, true) := by decide
  refine ⟨⟨?_, fun _ _ h => h, fun _ _ h => (h trivial).elim, fun _ => ⟨(), trivial⟩,
    fun _ s => ⟨0, all s 0⟩, fun _ _ sx sy _ => ⟨0, all sx 0, all sy 0⟩⟩,
    apart, unity, fun _ _ _ _ no => (no trivial).elim, Models.many, both,
    (coverage frame unity 0).mpr (both 0), ?_, ?_⟩
  · rintro ⟨b, c⟩
    cases c
    · exact Or.inr ⟨_, sub b, by simp, rfl, rfl⟩
    · exact Or.inl (sub b)
  · intro fx
    exact ne (p5 frame apart.substances unity fx (sub false) (sub true)
      ⟨0, all (sub false) 0, all (sub true) 0⟩)
  · rintro ⟨g, only⟩
    exact ne ((only _ (sub false)).trans (only _ (sub true)).symm)

end Twins
end Ethica.Proofs.I
