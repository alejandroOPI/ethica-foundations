import Ethica.Proofs.Variation
import Ethica.Proofs.Social

namespace Ethica.Proofs.III

open PartIII Affect

variable {B P O T V D Person Time : Type} {c : II.Channel B P O}

/-- Compare natures by their responses to a family of tests. No
individual identifier or decoder is included in the affect. -/
structure Expression (c : II.Channel B P O) (T : Type) where
  nature : B → T → Nat
  intensity : O → T → Nat
  combine : T → Nat → Nat → Nat
  law : ∀ b x t, intensity (c.mix b x) t = combine t (nature b t) (nature x t)
  rising : ∀ t b x y, x < y → combine t b x < combine t b y

/-- Operations on the two affect components. Reversal includes
reactions with the opposite sign. A compound preserves both
contributions even when its net preference vanishes. -/
inductive Form where
  | joy | pain
  | opposite (f : Form)
  | weighted (k : Nat) (f : Form)
  | compound (f g : Form)

def Form.realize : Form → Nat → Affect
  | joy, n => positive n
  | pain, n => negative n
  | opposite f, n => (f.realize n).reverse
  | weighted k f, n => scale (k+1) (f.realize n)
  | compound f g, n => (f.realize n).add (g.realize n)

theorem Form.increases (f : Form) {x y : Nat} (more : x < y) :
    (f.realize x).desire < (f.realize y).desire := by
  induction f with
  | joy => simpa [realize, positive, desire] using more
  | pain => simpa [realize, negative, desire] using more
  | opposite f ih =>
    simp only [realize, reverse, desire] at *
    omega
  | weighted k f ih => exact scaledDesire (Nat.succ_pos k) _ _ ih
  | compound f g ih ig =>
    simp only [realize, add, desire] at *
    omega

def Matching (nature : B → T) (response : B → V) :=
  ∀ x y, response x = response y ↔ nature x = nature y

/-- An actual bijection of realized kinds. This does not require
every logically possible response to occur. -/
def Realized (f : B → T) := {t : T // ∃ b, f b = t}

theorem matchBijection {nature : B → T} {response : B → V}
    (same : Matching nature response) :
    ∃ f : Realized nature → Realized response, ∃ g : Realized response → Realized nature,
      (∀ b, (f ⟨nature b, b, rfl⟩).val = response b) ∧
      (∀ u, g (f u) = u) ∧ (∀ v, f (g v) = v) := by
  let rep {D : Type} {h : B → D} (u : Realized h) := Classical.choose u.property
  have atRep {D : Type} {h : B → D} (u : Realized h) : h (rep u) = u.val :=
    Classical.choose_spec u.property
  let f : Realized nature → Realized response := fun u => ⟨_, rep u, rfl⟩
  let g : Realized response → Realized nature := fun v => ⟨_, rep v, rfl⟩
  refine ⟨f,g,fun b => (same _ _).mpr (atRep ⟨nature b,b,rfl⟩), ?_, ?_⟩
  · intro u
    exact Subtype.ext (((same _ (rep u)).mp (atRep (f u))).trans (atRep u))
  · intro v
    exact Subtype.ext (((same _ (rep v)).mpr (atRep (g v))).trans (atRep v))

/-- A derived affect retains its underlying feeling and adds a
circumstance, such as credited cause or an uncertain prospect.
Characterize exactly when the additional detail splits a species. -/
theorem enrichIff {nature : B → T} {core : B → V}
    (same : Matching nature core) (detail : B → D) :
    Matching nature (fun x => (core x,detail x)) ↔ PartII.Determines nature detail := by
  constructor
  · intro enriched x y eq
    exact congrArg Prod.snd ((enriched x y).mpr eq)
  · intro determined x y
    exact ⟨fun eq => (same x y).mp (congrArg Prod.fst eq),
      fun eq => Prod.ext ((same x y).mpr eq) (determined x y eq)⟩

namespace Expression

variable (e : Expression c T)

def feeling (f : Form) (b x : B) := fun t => f.realize (e.intensity (c.mix b x) t)
def appetite (f : Form) (b x : B) := fun t => (e.feeling f b x t).desire

theorem discrimination (f : Form) (b : B) (x y : B) :
    e.appetite f b x = e.appetite f b y → e.nature x = e.nature y := by
  intro same
  funext t
  have rise (u v) (lt : e.nature u t < e.nature v t) :
      e.appetite f b u t < e.appetite f b v t := by
    apply f.increases
    rw [e.law,e.law]
    exact e.rising _ _ _ _ lt
  rcases Nat.lt_trichotomy (e.nature x t) (e.nature y t) with lt | eq | gt
  · exact (Nat.ne_of_lt (rise x y lt) (congrFun same t)).elim
  · exact eq
  · exact (Nat.ne_of_lt (rise y x gt) (congrFun same.symm t)).elim

theorem kinds (f : Form) (b : B) :
    Matching e.nature (e.feeling f b) ∧ Matching e.nature (e.appetite f b) := by
  have respects (x y) (same : e.nature x = e.nature y) :
      e.feeling f b x = e.feeling f b y := by
    funext t
    simp only [feeling, e.law, same]
  have follows (x y) (eq : e.feeling f b x = e.feeling f b y) :
      e.appetite f b x = e.appetite f b y := funext fun t => congrArg desire (congrFun eq t)
  exact ⟨fun x y => ⟨fun eq => e.discrimination f b x y (follows x y eq), respects x y⟩,
    fun x y => ⟨e.discrimination f b x y, fun eq => follows x y (respects x y eq)⟩⟩

end Expression

/-- The classification holds with the recipient fixed. It can coexist
with an inadequate judgment of the external cause from the signal alone. -/
theorem numericalKinds (e : Expression c T) (f : Form) (b : B)
    (j : II.Judgment (II.Encounter B P) O B)
    (signal : j.signal = II.observe c) (issue : j.reality = II.Encounter.other) :
    Passive j ∧ ¬ Active j ∧ Matching e.nature (e.feeling f b) ∧
      Matching e.nature (e.appetite f b) ∧
      ∀ detail : B → D, Matching e.nature (fun x => (e.feeling f b x,detail x)) ↔
        PartII.Determines e.nature detail := by
  have lack : ¬ II.Adequate j := by
    rw [II.Adequate, signal, issue]
    exact II.otherReport c
  obtain ⟨feels,wants⟩ := e.kinds f b
  exact ⟨(fromReport j).2 lack, fun act => lack ((reportIff j).1.mp act), feels, wants, enrichIff feels⟩

theorem numericalIndividuals (e : Expression c T) (f : Form) (x : B) :
    Matching e.nature (fun b => e.feeling f b x) ∧
    Matching e.nature (fun b => e.appetite f b x) := by
  have swap (b : B) : e.feeling f b x = e.feeling f x b := by
    unfold Expression.feeling
    rw [c.symmetric b x]
  constructor
  · intro b d
    simp only [swap b, swap d]
    exact (e.kinds f x).1 b d
  · intro b d
    unfold Expression.appetite
    simp only [swap b, swap d]
    exact (e.kinds f x).2 b d

theorem everyObject (e : Expression c T) (f : Form)
    (r : Repertoire B Person Time) (different : ∃ b d, e.nature b ≠ e.nature d) (x : B) :
    variation c (fun o t => f.realize (e.intensity o t)) r x := by
  obtain ⟨b,d,ne⟩ := different
  exact (variationIff _ _ _ x).mpr ⟨b,d,fun same => ne (((numericalIndividuals e f x).1 b d).mp same)⟩

end Ethica.Proofs.III
