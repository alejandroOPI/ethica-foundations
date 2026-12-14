import Ethica.Proofs.JointContact

namespace Ethica.Proofs.II.LastingImage
open I AnswerOrder AnswerParts ConstitutiveActs ConstituentBody III.EssentialInputs
  InTheObject PerceptualRange JointContact
variable {X A W T Act K D : Type} {f : Frame X A W}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {body x e z : X} {now v w : W} {clock : Clock i q part}
  {atBody : X → X → Prop} {σ : X → X}

/-- Compare the distinctions an affection makes under every pair
of interventions. The second experiment can exchange input roles.
Identity keeps all the individual suppliers fixed. -/
def Matches (m : Mechanism f Act K D) (e z : X) (σ : X → X) :=
  ∀ g, Root f g → ∀ k u v,
    m.answer g e k u = m.answer g e k v ↔
    m.answer g z k (pull σ u) = m.answer g z k (pull σ v)

theorem transfer (swap : ∀ y, σ (σ y) = y) (same : Matches m e z σ)
    {j k} (src : sensitive m (x,j) (e,k)) : sensitive m (σ x,j) (z,k) := by
  obtain ⟨g,r,u,v,agree,diff⟩ := src
  refine ⟨g,r,pull σ u,pull σ v,?_,mt (same _ r k u v).mpr diff⟩
  intro y l ne
  apply agree
  rintro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ne (Prod.ext (swap y).symm rfl)

/-- With a fixed input role, even a different event making all the
same distinctions requires the original contributor. -/
theorem displaced (ex : Exercises i q t m) (hit : Contact clock m atBody v body x e)
    (away : ¬ clock.occurs w x) (here : clock.occurs w z)
    (swap : ∀ y, σ (σ y) = y) (same : Matches m e z σ) :
    σ x ≠ x := by
  obtain ⟨_,_,_,_,_,_,j,k,src⟩ := hit
  have need := requires ex.dates ex.positive (transfer swap same src) w _ here
  intro fixed
  rw [fixed] at need
  exact away need

/-- A recurring bodily response can be perceived during the absence
of a former contributor. Identify the new supplier and derive its
current involvement. No identification of this perception as a
representation of the old supplier is presupposed or inferred. -/
theorem recurrence (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (hit : Contact clock m atBody v body x e) (away : ¬ clock.occurs w x)
    (here : clock.occurs w z) (loc : atBody body z)
    (kind : i.aspect z = i.extension) (ext : i.aspect (σ x) = i.extension)
    (swap : ∀ y, σ (σ y) = y) (fixed : σ body = body) (same : Matches m e z σ) :
    σ x ≠ x ∧ z ≠ e ∧ Contact clock m atBody w body (σ x) z ∧
    clock.occurs w (σ x) ∧ IncludesNature f z (σ x) ∧
    Perceived clock m now v (i.idea e) ∧ ¬ Perceived clock m now w (i.idea e) ∧
    Perceived clock m now w (i.idea z) ∧
    (∀ stock, Relative m (i.idea z) stock → stock (i.idea (σ x))) := by
  have change := displaced ex hit away here swap same
  have no := cannotReplay ex hit away
  have old := (jointly a4 ex law hit).1
  obtain ⟨_,_,⟨_,j,k,left⟩,ne,_,_,l,d,right⟩ := hit
  have bodyInput := transfer swap same left
  rw [fixed] at bodyInput
  have other : σ x ≠ body := by
    intro eq
    exact ne ((swap x).symm.trans ((congrArg σ eq).trans fixed))
  have current : Contact clock m atBody w body (σ x) z :=
    ⟨loc,kind,⟨here,j,k,bodyInput⟩,other,ext,here,l,d,transfer swap same right⟩
  obtain ⟨seen,_,nature,_,_,_,active,_⟩ := jointly a4 ex law current
  exact ⟨change,fun eq => no.1 (eq ▸ here),current,active,nature,old,no.2.2 now,
    seen,fun _ ok => (bothNeeded ex.reflects current ok).2.1⟩

/-- Compare answers on corresponding idea inputs at every common
setting of the source. This does not test arbitrary extra inputs. -/
def Agree (i : Ideas f) (m : Mechanism f Act K D) (g e : X) (k : K)
    (u v : Table X K D) :=
  ∀ row, m.answer g (i.idea e) k (setSource g row (push i.idea i.object u)) =
    m.answer g (i.idea e) k (setSource g row (push i.idea i.object v))

theorem copied (law : IdeaInputs.Reflects i m) (copy : Copies i m e)
    {g} (r : Root f g) (k u v) :
    Agree i m g e k u v ↔ m.answer g e k u = m.answer g e k v := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro diff
    obtain ⟨row,no⟩ := law _ r e k u v diff
    exact no (all row)
  intro eq
  apply copy g r
  rwa [cancel i.faithful,cancel i.faithful]

theorem mental (law : IdeaInputs.Reflects i m) (old : Copies i m e)
    (current : Copies i m z) (same : Matches m e z σ) :
    ∀ g, Root f g → ∀ k u v,
      Agree i m g e k u v ↔ Agree i m g z k (pull σ u) (pull σ v) := by
  intro g r k u v
  rw [copied law old r,copied law current r]
  exact same g r k u v

end Ethica.Proofs.II.LastingImage
