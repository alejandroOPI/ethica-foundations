import Ethica.Proofs.TraceBoundary
import Ethica.Proofs.LastingImage

namespace Ethica.Proofs.II.CueDependence
open I PartII AnswerOrder AnswerParts ConstituentBody ConstitutiveActs III.EssentialInputs
  PerceptualRange JointContact LastingImage
variable {X A W T Act K D : Type} {f : Frame X A W}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {x e y z body : X} {v w now : W} {clock : Clock i q part}
  {σ : X → X} {atBody : X → X → Prop}

def ExceptAt (x : X) (j : K) (u v : Table X K D) :=
  ∀ a k, (a,k) ≠ (x,j) → u a k = v a k

/-- Test the cue alone against varying backgrounds. The responses
to changes in other inputs are left unspecified. -/
def Restores (m : Mechanism f Act K D) (e z x : X) (σ : X → X) :=
  ∀ g, Root f g → ∀ k j u v, ExceptAt x j u v →
    (m.answer g e k u = m.answer g e k v ↔
      m.answer g z k (pull σ u) = m.answer g z k (pull σ v))

/-- One change of the companion row turns off a difference made
by the cue. All four comparisons concern the original event. -/
def Gates (m : Mechanism f Act K D) (e x y : X) :=
  ∃ g, Root f g ∧ ∃ k j l u v s r,
    ExceptAt x j u v ∧ ExceptAt x j s r ∧ ExceptAt y l u s ∧ ExceptAt y l v r ∧
    m.answer g e k u ≠ m.answer g e k v ∧ m.answer g e k s = m.answer g e k r

/-- Which inputs must we consult to predict whether changing just
the cue makes any difference? The two trials are compared in pairs,
at a common source and a common output question. -/
def Predicts (m : Mechanism f Act K D) (e x : X) (keep : X × K → Prop) :=
  ∀ g, Root f g → ∀ k j u v s r, ExceptAt x j u v → ExceptAt x j s r →
    (∀ a l, keep (a,l) → u a l = s a l ∧ v a l = r a l) →
    (m.answer g e k u = m.answer g e k v ↔ m.answer g e k s = m.answer g e k r)

theorem indispensable :
    Gates m e x y ↔ ∃ l, ∀ keep, Predicts m e x keep → keep (y,l) := by
  constructor
  · rintro ⟨g,h,k,j,l,u,v,s,r,a,b,c,d,on,off⟩
    refine ⟨l,fun keep test => ?_⟩
    apply Classical.byContradiction
    intro no
    apply on
    apply (test g h k j u v s r a b ?_).mpr off
    intro z i kept
    have ne : (z,i) ≠ (y,l) := fun eq => no (eq ▸ kept)
    exact ⟨c z i ne,d z i ne⟩
  rintro ⟨l,every⟩
  apply Classical.byContradiction
  intro no
  have ok : Predicts m e x (· ≠ (y,l)) := by
    intro g h k j u v s r a b same
    constructor
    · intro off
      apply Classical.byContradiction
      intro on
      exact no ⟨g,h,k,j,l,s,r,u,v,b,a,fun z i ne => (same z i ne).1.symm,
        fun z i ne => (same z i ne).2.symm,on,off⟩
    intro off
    apply Classical.byContradiction
    intro on
    exact no ⟨g,h,k,j,l,u,v,s,r,a,b,fun z i ne => (same z i ne).1,
      fun z i ne => (same z i ne).2,on,off⟩
  exact (every _ ok) rfl

/-- A physical restriction at the original event alone. For each
supplier there is a row whose silence leaves every answer constant
at a fixed source. Different questions can have different defaults. -/
def Joint (m : Mechanism f Act K D) (e : X) :=
  ∀ y l d, m.uses (y,l) (e,d) → ∃ p, ∀ g, Root f g → ∀ k u v,
    (∀ b, ¬ u y p b) → (∀ b, ¬ v y p b) → m.answer g e k u = m.answer g e k v

open Classical in
noncomputable def mute (y : X) (p : K) (u : Table X K D) : Table X K D :=
  fun a k => if (a,k) = (y,p) then fun _ => False else u a k

/-- The old cue has some contrast. Repeat both trials without
the companion. The same question can no longer distinguish them. -/
theorem ofJoint (law : Joint m e) {j k l d}
    (cue : sensitive m (x,j) (e,k)) (companion : m.uses (y,l) (e,d)) :
    Gates m e x y := by
  obtain ⟨g,h,u,v,change,diff⟩ := cue
  obtain ⟨p,stop⟩ := law y l d companion
  refine ⟨g,h,k,j,p,u,v,mute y p u,mute y p v,change,?_,?_,?_,diff,?_⟩
  · intro a b ne
    simp only [mute,change a b ne]
  · intro a b ne
    simp [mute,ne]
  · intro a b ne
    simp [mute,ne]
  exact stop g h k _ _ (by simp [mute]) (by simp [mute])

theorem atContact (law : Joint m e)
    (first : Contact clock m atBody v body x e)
    (other : Contact clock m atBody v body y e) :
    Gates m e x y := by
  obtain ⟨_,_,_,_,_,_,_,_,left⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,right⟩ := other
  exact ofJoint law left (necessary right)

theorem renameRow (swap : ∀ a, σ (σ a) = a) {j : K} {u v : Table X K D}
    (h : ExceptAt y j u v) : ExceptAt (σ y) j (pull σ u) (pull σ v) := by
  intro a k ne
  apply h
  intro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ne (Prod.ext (swap a).symm rfl)

theorem transported (swap : ∀ a, σ (σ a) = a) (restore : Restores m e z x σ)
    (gate : Gates m e x y) : Gates m z (σ x) (σ y) := by
  obtain ⟨g,h,k,j,l,u,v,s,r,left,right,top,base,on,off⟩ := gate
  exact ⟨g,h,k,j,l,_,_,_,_,renameRow swap left,renameRow swap right,
    renameRow swap top,renameRow swap base,mt (restore g h k j u v left).mpr on,
    (restore g h k j s r right).mp off⟩

theorem restoresBack (swap : ∀ a, σ (σ a) = a) (restore : Restores m e z x σ) :
    Restores m z e (σ x) σ := by
  intro g h k j u v a
  have back (s : Table X K D) : pull σ (pull σ s) = s := by
    funext y
    simp [pull,swap]
  have b := renameRow swap a
  rw [swap] at b
  simpa only [back] using (restore g h k j _ _ b).symm

/-- The entire dependence of the cue is recovered in both directions.
Only tests that vary the cue are required to match. -/
theorem exactRoles (swap : ∀ a, σ (σ a) = a) (restore : Restores m e z x σ) :
    Gates m e x y ↔ Gates m z (σ x) (σ y) := by
  refine ⟨transported swap restore,fun later => ?_⟩
  simpa only [swap] using transported swap (restoresBack swap restore) later

theorem sensitivePair (gate : Gates m e x y) :
    ∃ k j l, sensitive m (x,j) (e,k) ∧ sensitive m (y,l) (e,k) := by
  obtain ⟨g,h,k,j,l,u,v,s,r,left,_,top,base,on,off⟩ := gate
  refine ⟨k,j,l,⟨g,h,u,v,left,on⟩,?_⟩
  by_cases equal : m.answer g e k u = m.answer g e k s
  · exact ⟨g,h,v,r,base,fun eq => on (equal.trans (off.trans eq.symm))⟩
  exact ⟨g,h,u,s,top,equal⟩

theorem paired (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (current : Received clock m atBody body w z)
    (swap : ∀ a, σ (σ a) = a) (restore : Restores m e z x σ)
    (gate : Gates m e x y) :
    Perceived clock m now w (i.idea z) ∧
    clock.occurs w (σ x) ∧ clock.occurs w (σ y) ∧
    IncludesNature f z (σ x) ∧ IncludesNature f z (σ y) ∧
    (∀ stock, Relative m (i.idea z) stock → stock (i.idea (σ x)) ∧ stock (i.idea (σ y))) := by
  obtain ⟨k,j,l,cue,other⟩ := sensitivePair ((exactRoles swap restore).mp gate)
  have active := current.2.2.1.1
  refine ⟨(law _ ⟨w,current⟩ w).mp current,
    InTheObject.requires ex.dates ex.positive cue _ _ active,
    InTheObject.requires ex.dates ex.positive other _ _ active,
    natureOfCause a4 (m.causal _ _ (necessary cue)),
    natureOfCause a4 (m.causal _ _ (necessary other)),?_⟩
  intro stock ok
  have orig := down ex.reflects ok
  exact ⟨essential (stock := fun z => stock (i.idea z)) cue orig,
    essential (stock := fun z => stock (i.idea z)) other orig⟩

/-- Limit the comparison at the ideas to interventions on the cue.
No comparison of the other rows in isolation is required. -/
def CueTest (i : Ideas f) (m : Mechanism f Act K D) (e z x : X) (σ : X → X) :=
  ∀ g, Root f g → ∀ k j u v, ExceptAt x j u v →
    (Agree i m g e k u v ↔ Agree i m g z k (pull σ u) (pull σ v))

theorem criterion (law : IdeaInputs.Reflects i m) (old : Copies i m e)
    (current : Copies i m z) :
    CueTest i m e z x σ ↔ Restores m e z x σ := by
  unfold CueTest Restores
  refine forall_congr' fun g => forall_congr' fun r => ?_
  simp only [copied law old r,copied law current r]

theorem cueOnly (same : Matches m e z σ) (x : X) : Restores m e z x σ :=
  fun g h k _ u v _ => same g h k u v

/-- Preserve the differences due to a cue at one later event.
All companions in one jointly produced affection are represented
by active roles together. The conceptual link to the particular
individual is separately obtained from the causal history. -/
theorem together (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (first : Contact clock m atBody v body x e)
    (current : Received clock m atBody body w z)
    (history : Path f.cause e z) (swap : ∀ a, σ (σ a) = a)
    (restore : Restores m e z x σ) (joint : Joint m e) :
    Perceived clock m now v (i.idea e) ∧ Perceived clock m now w (i.idea z) ∧
    Path (IdeaOrder f i) (i.idea x) (i.idea z) ∧
    ∀ y, y ≠ x → Contact clock m atBody v body y e →
      σ y ≠ σ x ∧ (∃ l, ∀ keep, Predicts m z (σ x) keep → keep (σ y,l)) ∧
      Path (IdeaOrder f i) (i.idea y) (i.idea z) ∧
      (∀ c, Content f y c → Content f z c) ∧
      clock.occurs w (σ y) ∧ IncludesNature f z (σ y) ∧
      (∀ stock, Relative m (i.idea z) stock → stock (i.idea (σ x)) ∧ stock (i.idea (σ y))) := by
  obtain ⟨see,path,_⟩ := TraceBoundary.transmitted a4 law first current history
  refine ⟨(jointly a4 ex law first).1,see,path,?_⟩
  intro y ne contact
  have gate := atContact joint first contact
  have moved := (exactRoles swap restore).mp gate
  obtain ⟨_,route,contents⟩ := TraceBoundary.transmitted a4 law contact current history
  obtain ⟨_,_,active,_,inc,needed⟩ :=
    paired a4 ex law current swap restore gate
  have diff : σ y ≠ σ x := fun eq => ne (by simpa only [swap] using congrArg σ eq)
  exact ⟨diff,CueDependence.indispensable.mp moved,route,contents,active,inc,needed⟩

/-- The information needed to determine whether the current idea
distinguishes two interventions on the cue. Only tests at the
current event occur here. No list of old companions is given. -/
def PredictsIdea (i : Ideas f) (m : Mechanism f Act K D) (z x : X)
    (keep : X × K → Prop) :=
  ∀ g, Root f g → ∀ k j u v s r, ExceptAt x j u v → ExceptAt x j s r →
    (∀ a l, keep (a,l) → u a l = s a l ∧ v a l = r a l) →
    (Agree i m g z k u v ↔ Agree i m g z k s r)

def DetectedRole (i : Ideas f) (m : Mechanism f Act K D) (z x y : X) :=
  ∃ l, ∀ keep, PredictsIdea i m z x keep → keep (y,l)

theorem detected (law : IdeaInputs.Reflects i m) (copy : Copies i m z) :
    DetectedRole i m z x y ↔ Gates m z x y := by
  have eq (keep) : PredictsIdea i m z x keep ↔ Predicts m z x keep := by
    unfold PredictsIdea Predicts
    refine forall_congr' fun g => forall_congr' fun r => ?_
    simp only [copied law copy r]
  simp only [DetectedRole,eq,CueDependence.indispensable]

/-- For a specified exchange and original event, recover exactly
its external contributors from current cue contrasts. Even the
converse needs no hypothesis of a contact with the candidate. -/
theorem companions (law : IdeaInputs.Reflects i m)
    (old : Copies i m e) (current : Copies i m z)
    (first : Contact clock m atBody v body x e) (joint : Joint m e)
    (swap : ∀ a, σ (σ a) = a) (matchCue : CueTest i m e z x σ)
    (other : y ≠ body) (ext : i.aspect y = i.extension) :
    Contact clock m atBody v body y e ↔ DetectedRole i m z (σ x) (σ y) := by
  have restore := (criterion law old current).mp matchCue
  rw [detected law current,← exactRoles swap restore]
  refine ⟨atContact joint first,fun gate => ?_⟩
  obtain ⟨k,_,l,_,hit⟩ := sensitivePair gate
  exact ⟨first.1,first.2.1,first.2.2.1,other,ext,first.2.2.1.1,l,k,hit⟩

/-- At the very occasion of the cue, recover all and only the other
external contributors to the original event. The same exchange
applies to every candidate. The perceived idea carries the conceptual
content of each detected companion, even when its role has changed
hands. Whether the mind recognizes that person remains open. -/
theorem immediate (a4 : A4 f) (ex : Exercises i q t m)
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (first : Contact clock m atBody v body x e)
    (current : Received clock m atBody body w z)
    (history : Path f.cause e z) (joint : Joint m e)
    (old : Copies i m e) (later : Copies i m z)
    (swap : ∀ a, σ (σ a) = a) (matchCue : CueTest i m e z x σ) :
    Perceived clock m now v (i.idea e) ∧ Perceived clock m now w (i.idea z) ∧
    Path (IdeaOrder f i) (i.idea x) (i.idea z) ∧
    ∀ y, y ≠ body → y ≠ x → i.aspect y = i.extension →
      (Contact clock m atBody v body y e ↔ DetectedRole i m z (σ x) (σ y)) ∧
      (DetectedRole i m z (σ x) (σ y) →
        Path (IdeaOrder f i) (i.idea y) (i.idea z) ∧
        (∀ c, Content f y c → Content f z c) ∧
        clock.occurs w (σ y) ∧ IncludesNature f z (σ y) ∧
        (∀ stock, Relative m (i.idea z) stock → stock (i.idea (σ x)) ∧ stock (i.idea (σ y)))) := by
  have restore := (criterion ex.reflects old later).mp matchCue
  obtain ⟨before,seen,path,each⟩ := together a4 ex law first current history swap restore joint
  refine ⟨before,seen,path,?_⟩
  intro candidate ext other kind
  have detects := companions ex.reflects old later first joint swap matchCue ext kind
  exact ⟨detects,fun yes => (each candidate other (detects.mpr yes)).2.2⟩

end Ethica.Proofs.II.CueDependence
