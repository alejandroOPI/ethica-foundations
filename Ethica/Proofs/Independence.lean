import Ethica.Proofs.Divinity

namespace Ethica.Proofs.I.Models

def bare {X : Type} (profile : X → Nat → Prop) (present : Bool → X → Prop) :
    Frame X Nat Bool where
  inside := Eq
  needs := Eq
  cause := Eq
  common := Eq
  holds := present
  has := profile
  limitedBy := fun _ _ => False

variable {X : Type} (profile : X → Nat → Prop) (present : Bool → X → Prop)

theorem sub (x : X) : Substance (bare profile present) x :=
  ⟨rfl, fun _ same => Eq.symm same⟩

theorem fixed : FixedModes (bare profile present) :=
  fun _ _ _ _ _ _ => ⟨fun h => (h.2 h.1).elim, fun h => (h.2 h.1).elim⟩

theorem many : Abundant Nat := ⟨id, fun _ _ same => same⟩

def Laws {A W : Type} (f : Frame X A W) :=
  A1 f ∧ A4 f ∧ A5 f ∧ Possible f ∧ Endowed f ∧ CommonGround f

theorem laws (possible : ∀ x, ∃ w, present w x) (endowed : ∀ x, ∃ a, profile x a) :
    Laws (bare profile present) := by
  refine ⟨fun x => Or.inl (sub _ _ x), fun _ _ same => Eq.symm same,
    fun _ _ ne eq => ne (Eq.symm eq), possible, fun x _ => endowed x, ?_⟩
  intro x y _ _ same
  change x = y at same
  subst y
  obtain ⟨a, h⟩ := endowed x
  exact ⟨a, h, h⟩

def changing := bare (fun (_ : Unit) _ => True) (fun w _ => w = true)

theorem withoutExplanation :
    Laws changing ∧ Discernible changing ∧ AttributeUnity changing ∧ FixedModes changing ∧
    Abundant Nat ∧ Pairwise changing ∧ ¬ Explanation changing ∧
    (∃ s, Substance changing s ∧ ¬ Necessary changing s) ∧ ¬ ∃ g, Divine changing g ∧ Necessary changing g := by
  refine ⟨laws _ _ (fun _ => ⟨true, rfl⟩) (fun _ => ⟨0, trivial⟩),
    fun _ _ ne => (ne rfl).elim, fun _ _ _ _ _ _ => Iff.rfl, fixed _ _, many,
    fun _ _ => ⟨(), sub _ _ _, trivial, trivial⟩, ?_, ⟨(), sub _ _ _, ?_⟩, ?_⟩
  · intro explain
    obtain ⟨y, cause, ne⟩ := explain () true false rfl (by change false ≠ true; decide)
    exact ne cause
  · intro all
    exact Bool.noConfusion (all false)
  · rintro ⟨_,_,always⟩
    exact Bool.noConfusion (always false)

def islands := bare (fun x a : Nat => x = a) (fun _ _ => True)

theorem withoutPairwise :
    Laws islands ∧ Discernible islands ∧ AttributeUnity islands ∧ FixedModes islands ∧
    Abundant Nat ∧ Explanation islands ∧ ¬ Pairwise islands ∧
    ¬ (∃ g, Divine islands g) ∧ ¬ (∃ g, ∀ s, Substance islands s → s = g) := by
  refine ⟨laws _ _ (fun _ => ⟨true, trivial⟩) (fun x => ⟨x, rfl⟩),
    fun x _ ne => ⟨.feature x, rfl, fun same => ne (Eq.symm same)⟩,
    ?_, fixed _ _, many, fun _ _ _ _ absent => (absent trivial).elim, ?_, ?_, ?_⟩
  · rintro x y _ _ ⟨a, h, k⟩
    have same : x = y := Eq.trans h (Eq.symm k)
    rw [same]
    exact fun _ => Iff.rfl
  · intro joint
    obtain ⟨_, _, h, k⟩ := joint 0 1
    exact Nat.zero_ne_one (Eq.trans (Eq.symm h) k)
  · rintro ⟨g, god⟩
    exact Nat.zero_ne_one (Eq.trans (Eq.symm (god.2.1 0)) (god.2.1 1))
  · rintro ⟨g, unique⟩
    exact Nat.zero_ne_one ((unique 0 (sub _ _ _)).trans (unique 1 (sub _ _ _)).symm)

def overlapping := bare (fun x a : Nat => x ≠ a) (fun _ _ => True)

theorem withoutUnity :
    Laws overlapping ∧ Discernible overlapping ∧ FixedModes overlapping ∧
    Abundant Nat ∧ Explanation overlapping ∧ Pairwise overlapping ∧
    ¬ AttributeUnity overlapping ∧
    (∃ x y, Substance overlapping x ∧ Substance overlapping y ∧ x ≠ y ∧
      PartI.Shares overlapping.has x y) ∧ ¬ ∃ g, Divine overlapping g := by
  have share : PartI.Shares overlapping.has 0 1 :=
    ⟨2, by change 0 ≠ 2; decide, by change 1 ≠ 2; decide⟩
  refine ⟨laws _ _ (fun _ => ⟨true, trivial⟩) (fun x => ⟨x+1, Nat.ne_of_lt (Nat.lt_succ_self x)⟩),
    fun _ y ne => ⟨.feature y, ne, fun h => h rfl⟩, fixed _ _, many,
    fun _ _ _ _ absent => (absent trivial).elim, ?_, ?_,
    ⟨0, 1, sub _ _ _, sub _ _ _, Nat.zero_ne_one, share⟩, ?_⟩
  · intro a b
    refine ⟨a+b+1, sub _ _ _, ?_, ?_⟩
    · change a+b+1 ≠ a
      omega
    · change a+b+1 ≠ b
      omega
  · intro unity
    exact (unity 0 1 (sub _ _ _) (sub _ _ _) share 1).mp Nat.zero_ne_one rfl
  · rintro ⟨g, god⟩
    exact god.2.1 g rfl

def inhabited : Frame Bool Nat Bool where
  inside := fun x s => x = s ∨ s = true
  needs := fun x s => x = s ∨ s = true
  cause := fun s _ => s = true
  common := fun _ _ => True
  holds := fun _ _ => True
  has := fun x _ => x = true
  limitedBy := fun _ _ => False

theorem model :
    Laws inhabited ∧ Discernible inhabited ∧ AttributeUnity inhabited ∧
    FixedModes inhabited ∧ Abundant Nat ∧ Explanation inhabited ∧ Pairwise inhabited ∧
    ModeOf inhabited false true ∧ (∃ g, Sole inhabited g ∧ Necessary inhabited g) := by
  have sg : Substance inhabited true := ⟨Or.inl rfl, fun _ h => h.elim Eq.symm id⟩
  have sm : ModeOf inhabited false true := ⟨sg, by decide, Or.inr rfl, Or.inr rfl⟩
  have only (x : Bool) (h : Substance inhabited x) : x = true :=
    (h.2 true (Or.inr rfl)).symm
  have law : Laws inhabited :=
    ⟨fun x => by cases x; exact Or.inr ⟨true, sm⟩; exact Or.inl sg,
     fun _ _ h => Or.inr h, fun _ _ ne => (ne trivial).elim, fun _ => ⟨true, trivial⟩,
     fun x s => ⟨0, only x s⟩, fun x y sx sy _ => ⟨0, only x sx, only y sy⟩⟩
  have sep : Discernible inhabited := by
    intro x y ne
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact ⟨.negate (.feature 0), by simp [evaluate, inhabited], fun h => h rfl⟩
    · exact ⟨.feature 0, rfl, by simp [evaluate, inhabited]⟩
    · exact (ne rfl).elim
  have unity : AttributeUnity inhabited :=
    fun x y sx sy _ _ => ⟨fun _ => only y sy, fun _ => only x sx⟩
  have fx : FixedModes inhabited := by
    intro x y sx sy _
    rw [only x sx, only y sy]
    exact fun _ => Iff.rfl
  have psr : Explanation inhabited := fun _ _ _ _ no => (no trivial).elim
  have pair : Pairwise inhabited := fun _ _ => ⟨true, sg, rfl, rfl⟩
  exact ⟨law, sep, unity, fx, many, psr, pair, sm,
    p14 inhabited law.1 law.2.1 ⟨true,true,trivial,fun _ _ => trivial⟩
      (sourceAccount inhabited true (fun _ _ => True) (fun _ => rfl)
        (fun _ _ => ⟨fun _ => Or.inr trivial,fun _ => trivial⟩)).reasons.substances
      sep.substances unity fx many pair law.2.2.2.2.1⟩

end Ethica.Proofs.I.Models
