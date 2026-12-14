import Ethica.Proofs.AnswerParts
import Ethica.Proofs.PerceptualRange

namespace Ethica.Proofs.II.JointContact
open I EssenceProduction Contribution ConstitutiveActs ConstituentBody InTheObject
  III.EssentialInputs PerceptualRange AnswerParts
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body x e : X} {now v : W} {clock : Clock i q part}
  {atBody : X → X → Prop} {stock : X → Prop}

/-- Keep track of a named external contributor. Several bodies can
contribute to the same event at a single instant. -/
def Contact (clock : Clock i q part) (m : Mechanism f Act K D)
    (atBody : X → X → Prop) (v : W) (body x e : X) :=
  atBody body e ∧ i.aspect e = i.extension ∧ Happens q m v (clock.time v) body e ∧
    x ≠ body ∧ i.aspect x = i.extension ∧ Happens q m v (clock.time v) x e

theorem received : Received clock m atBody body v e ↔
    ∃ x, Contact clock m atBody v body x e := by
  constructor
  · rintro ⟨loc,ext,hit,x,other⟩
    exact ⟨x,loc,ext,hit,other⟩
  rintro ⟨x,loc,ext,hit,other⟩
  exact ⟨loc,ext,hit,x,other⟩

theorem physical : PhysicalAxiom f (Contact clock m atBody v) := by
  rintro b y z ⟨_,_,⟨_,j,k,left⟩,_,_,_,a,c,right⟩ w (rfl|rfl)
  · exact m.causal _ _ (necessary left)
  exact m.causal _ _ (necessary right)

/-- The II.14 answer to Postulate III gives the perception as well
as the two exercised contributors to the very same idea. -/
theorem jointly (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (hit : Contact clock m atBody v body x e) :
    Perceived clock m now v (i.idea e) ∧ IncludesNature f e body ∧ IncludesNature f e x ∧
    Happens q m v (clock.time v) (i.idea body) (i.idea e) ∧
    Happens q m v (clock.time v) (i.idea x) (i.idea e) ∧
    clock.occurs v body ∧ clock.occurs v x ∧
    clock.occurs v (i.idea body) ∧ clock.occurs v (i.idea x) := by
  obtain ⟨left,right,_⟩ := II.p16 a4 physical hit
  have here := received.mpr ⟨x,hit⟩
  have mental := (law _ ⟨v,here⟩ v).mp here
  have active : clock.occurs v (i.idea e) := mental.2.elim (fun _ h => h.2.1)
  obtain ⟨_,_,⟨yes,j,k,src⟩,_,_,_,a,c,other⟩ := hit
  have first := reflection ex.reflects src
  have second := reflection ex.reflects other
  exact ⟨mental,left,right,⟨active,j,k,first⟩,⟨active,a,c,second⟩,
    requires ex.dates ex.positive src v _ yes,requires ex.dates ex.positive other v _ yes,
    requires ex.dates ex.positive first v _ active,requires ex.dates ex.positive second v _ active⟩

/-- A later presentation during the contributor's absence cannot be
an exercise of this same event idea. The input law alone forces the
event to be absent, and the resulting gap makes II.8 applicable. -/
theorem cannotReplay (ex : Exercises i q t m)
    (hit : Contact clock m atBody v body x e)
    {w} (away : ¬ clock.occurs w x) :
    ¬ clock.occurs w e ∧ ¬ clock.occurs w (i.idea e) ∧
    ∀ z, ¬ Perceived clock m z w (i.idea e) := by
  obtain ⟨_,_,_,_,_,_,j,k,src⟩ := hit
  have no := mt (requires ex.dates ex.positive src w (clock.time w)) away
  have gap : Apart q e := ⟨w,clock.time w,no,fun g s => clock.sources g s w⟩
  have absent := mt (clock.dates.agreement gap.limited w (clock.time w)).mpr no
  exact ⟨no,absent,fun z ⟨_,_,_,yes,_⟩ => absent yes⟩

theorem essential {j k} (change : sensitive m (x,j) (e,k))
    (enough : Suffices m e stock) : stock x := by
  obtain ⟨g,r,u,w,same,diff⟩ := change
  apply Classical.byContradiction
  intro miss
  apply diff
  apply enough _ r
  intro z yes
  funext l
  exact same z l fun eq => miss ((show z = x from congrArg Prod.fst eq) ▸ yes)

/-- Even if the mental tests include extra inputs, removing either
represented contributor leaves the answer undetermined at some
common source setting. -/
theorem bothNeeded (law : IdeaInputs.Reflects i m)
    (hit : Contact clock m atBody v body x e)
    (ok : Relative m (i.idea e) stock) :
    stock (i.idea body) ∧ stock (i.idea x) ∧ i.idea body ≠ i.idea x := by
  obtain ⟨_,_,⟨_,_,_,left⟩,ne,_,_,_,_,right⟩ := hit
  have physical := down law ok
  exact ⟨essential (stock := fun z => stock (i.idea z)) left physical,
    essential (stock := fun z => stock (i.idea z)) right physical,
    fun eq => ne (by simpa only [i.faithful] using congrArg i.object eq.symm)⟩

/-- Corollary at one concrete encounter. The contact itself supplies
the singleton family. No tracking or perception premise. -/
theorem encounter (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ z, Object clock person z → domain z)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (hit : Contact clock m atBody v body x e) :
    f.holds v person ∧ Perceived clock m now v (i.idea e) ∧
    IncludesNature f e body ∧ IncludesNature f e x ∧
    Happens q m v (clock.time v) (i.idea body) (i.idea e) ∧
    Happens q m v (clock.time v) (i.idea x) (i.idea e) ∧
    clock.occurs v body ∧ clock.occurs v x ∧
    clock.occurs v (i.idea body) ∧ clock.occurs v (i.idea x) ∧
    ∀ stock, Relative m (i.idea e) stock →
      stock (i.idea body) ∧ stock (i.idea x) ∧ i.idea body ≠ i.idea x := by
  have one : III.Fits (possible (Received clock m atBody body) (· = v)) 1 :=
    ⟨fun _ => e,fun _ => ⟨v,rfl,received.mpr ⟨x,hit⟩⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨_,track,_,_,_,alive⟩ := II.p14 h book minimal read ex life typed eligible extended
    a4 a5 free atBody one
  obtain ⟨seen,left,right,first,second,both,other,mental,external⟩ := jointly h.cognition ex track hit
  exact ⟨alive _ _ seen,seen,left,right,first,second,both,other,mental,external,
    fun _ => bothNeeded ex.reflects hit⟩

end Ethica.Proofs.II.JointContact
