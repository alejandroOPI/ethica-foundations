import Ethica.Proofs.Reasons
import Ethica.Proofs.Coverage
namespace Ethica.Proofs.I.GroundAudit
open Models

/-- A1, A4 and at least one state are held fixed as in monismCost. -/
inductive Field where
  | existing | reasons | distinction | unity | fixed | abundant | joint | endowed
  deriving DecidableEq

variable {X A W : Type} (f : Frame X A W)

def holds : Field → Prop
  | .existing => ExistingThing f
  | .reasons => Nonempty (SubstanceReasons f)
  | .distinction => DiscernibleOn f (Substance f)
  | .unity => AttributeUnity f
  | .fixed => FixedModes f
  | .abundant => Abundant A
  | .joint => Pairwise f
  | .endowed => Endowed f

def Row (drop : Field) :=
  Nonempty W ∧ A1 f ∧ A4 f ∧ ∀ c, holds f c ↔ c ≠ drop

theorem fails {drop : Field} (row : Row f drop) :
    ¬ ∃ g, Sole f g ∧ Necessary f g := by
  intro one
  obtain ⟨⟨w⟩,a1,a4,tests⟩ := row
  obtain ⟨a,b,c,d,e,k,l,n⟩ := (monismCost f w a1 a4).mp one
  apply (tests drop).mp _ rfl
  cases drop <;> assumption

variable {f}
theorem record [Nonempty W] (drop : Field) (a1 : A1 f) (a4 : A4 f)
    (a : ExistingThing f ↔ Field.existing ≠ drop)
    (b : Nonempty (SubstanceReasons f) ↔ Field.reasons ≠ drop)
    (c : DiscernibleOn f (Substance f) ↔ Field.distinction ≠ drop)
    (d : AttributeUnity f ↔ Field.unity ≠ drop)
    (e : FixedModes f ↔ Field.fixed ≠ drop)
    (k : Abundant A ↔ Field.abundant ≠ drop)
    (l : Pairwise f ↔ Field.joint ≠ drop)
    (n : Endowed f ↔ Field.endowed ≠ drop) :
    Row f drop := by
  refine ⟨inferInstance,a1,a4,?_⟩
  intro test
  cases test <;> assumption

theorem vacant : Row ReasonTests.vacant .existing := by
  obtain ⟨a1,a4,j,n,c,d,e,k,⟨account⟩,no,_⟩ := ReasonTests.neverPresent
  exact record _ a1 a4 (iff_of_false no (by decide))
    (iff_of_true ⟨account.reasons.substances⟩ (by decide)) (iff_of_true c.substances (by decide))
    (iff_of_true d (by decide)) (iff_of_true e (by decide)) (iff_of_true k (by decide))
    (iff_of_true j (by decide)) (iff_of_true n (by decide))

theorem changingOnly : Row changing .reasons := by
  obtain ⟨laws,c,d,e,k,j,_,⟨s,sub,no⟩,_⟩ := withoutExplanation
  have bad : ¬ Nonempty (SubstanceReasons changing) := fun yes =>
    no ((substanceReasonCost _ laws.2.1).mp yes _ sub (laws.2.2.2.1 s))
  exact record _ laws.1 laws.2.1 (iff_of_true ⟨true,(),rfl,fun _ _ => rfl⟩ (by decide))
    (iff_of_false bad (by decide)) (iff_of_true c.substances (by decide))
    (iff_of_true d (by decide)) (iff_of_true e (by decide)) (iff_of_true k (by decide))
    (iff_of_true j (by decide)) (iff_of_true laws.2.2.2.2.1 (by decide))

theorem constant [Nonempty X] [Nonempty W] (a4 : A4 f)
    (all : ∀ w x, f.holds w x) : ExistingThing f ∧ Nonempty (SubstanceReasons f) := by
  obtain ⟨w⟩ : Nonempty W := inferInstance
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact ⟨⟨w,x,all _ _,fun _ _ => all _ _⟩,
    (substanceReasonCost f a4).mpr (fun _ _ _ _ => all _ _)⟩

theorem same : Row indiscernibles .distinction := by
  obtain ⟨laws,e,d,j,_,_,no⟩ := withoutDiscernibility
  have bad : ¬ DiscernibleOn indiscernibles (Substance indiscernibles) :=
    fun yes => no (fun x y => yes x y (sub _ _ _) (sub _ _ _))
  obtain ⟨a,b⟩ := constant laws.2.1 (fun _ _ => trivial)
  exact record _ laws.1 laws.2.1 (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_false bad (by decide)) (iff_of_true d (by decide)) (iff_of_true e (by decide))
    (iff_of_true many (by decide)) (iff_of_true j (by decide))
    (iff_of_true laws.2.2.2.2.1 (by decide))

theorem shared : Row overlapping .unity := by
  obtain ⟨laws,c,e,k,_,j,no,_⟩ := withoutUnity
  obtain ⟨a,b⟩ := constant laws.2.1 (fun _ _ => trivial)
  exact record _ laws.1 laws.2.1 (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_true c.substances (by decide)) (iff_of_false no (by decide))
    (iff_of_true e (by decide)) (iff_of_true k (by decide)) (iff_of_true j (by decide))
    (iff_of_true laws.2.2.2.2.1 (by decide))

theorem twins : Row Twins.frame .fixed := by
  obtain ⟨laws,c,d,_,k,j,_,no,_⟩ := Twins.duplicate
  obtain ⟨a,b⟩ := constant laws.2.1 (fun _ _ => trivial)
  exact record _ laws.1 laws.2.1 (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_true c.substances (by decide)) (iff_of_true d (by decide))
    (iff_of_false no (by decide)) (iff_of_true k (by decide)) (iff_of_true j (by decide))
    (iff_of_true laws.2.2.2.2.1 (by decide))

def singleton : Frame Unit Unit Unit where
  inside := Eq
  needs := Eq
  cause := Eq
  common := Eq
  holds _ _ := True
  has _ _ := True
  limitedBy _ _ := False

theorem finite : Row singleton .abundant := by
  have only : Substance singleton () := ⟨rfl,fun _ _ => rfl⟩
  have a4 : A4 singleton := fun _ _ _ => rfl
  obtain ⟨a,b⟩ := constant a4 (fun _ _ => trivial)
  have no : ¬ Abundant Unit := fun ⟨_,inj⟩ => Nat.zero_ne_one (inj 0 1 rfl)
  exact record _ (fun _ => .inl only) a4 (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_true (fun _ _ _ _ ne => (ne rfl).elim) (by decide))
    (iff_of_true (fun _ _ _ _ _ _ => Iff.rfl) (by decide))
    (iff_of_true (fun _ _ _ _ _ _ => Iff.rfl) (by decide)) (iff_of_false no (by decide))
    (iff_of_true (fun _ _ => ⟨(),only,trivial,trivial⟩) (by decide))
    (iff_of_true (fun _ _ => ⟨(),trivial⟩) (by decide))

theorem separate : Row islands .joint := by
  obtain ⟨laws,c,d,e,k,_,no,_⟩ := withoutPairwise
  obtain ⟨a,b⟩ := constant laws.2.1 (fun _ _ => trivial)
  exact record _ laws.1 laws.2.1 (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_true c.substances (by decide)) (iff_of_true d (by decide))
    (iff_of_true e (by decide)) (iff_of_true k (by decide)) (iff_of_false no (by decide))
    (iff_of_true laws.2.2.2.2.1 (by decide))

def emptyProfile := bare (fun b : Bool => fun _ => b = true) (fun _ _ => True)

theorem extra : Row emptyProfile .endowed := by
  have a4 : A4 emptyProfile := fun _ _ e => Eq.symm e
  obtain ⟨a,b⟩ := constant a4 (fun _ _ => trivial)
  have bad : ¬ Endowed emptyProfile := fun all => by
    obtain ⟨_,no⟩ := all false (sub _ _ _)
    exact Bool.false_ne_true no
  have disc : DiscernibleOn emptyProfile (Substance emptyProfile) := by
    intro x y _ _ ne
    cases x <;> cases y
    · exact (ne rfl).elim
    · exact ⟨.negate (.feature 0),Bool.false_ne_true,fun h => h rfl⟩
    · exact ⟨.feature 0,rfl,Bool.false_ne_true⟩
    exact (ne rfl).elim
  have unity : AttributeUnity emptyProfile := by
    rintro x y _ _ ⟨_,hx,hy⟩ _
    exact iff_of_true hx hy
  exact record _ (fun _ => .inl (sub _ _ _)) a4
    (iff_of_true a (by decide)) (iff_of_true b (by decide))
    (iff_of_true disc (by decide)) (iff_of_true unity (by decide))
    (iff_of_true (fixed _ _) (by decide)) (iff_of_true many (by decide))
    (iff_of_true (fun _ _ => ⟨true,sub _ _ _,rfl,rfl⟩) (by decide)) (iff_of_false bad (by decide))

theorem independent (drop : Field) :
    ∃ X A W : Type, ∃ f : Frame X A W, Row f drop ∧ ¬ ∃ g, Sole f g ∧ Necessary f g := by
  have showRow {X A W : Type} {f : Frame X A W} {d : Field} (r : Row f d) :
      ∃ Y B V : Type, ∃ t : Frame Y B V, Row t d ∧ ¬ ∃ g, Sole t g ∧ Necessary t g :=
    ⟨X,A,W,f,r,fails f r⟩
  cases drop
  · exact showRow vacant
  · exact showRow changingOnly
  · exact showRow same
  · exact showRow shared
  · exact showRow twins
  · exact showRow finite
  · exact showRow separate
  · exact showRow extra

end Ethica.Proofs.I.GroundAudit
