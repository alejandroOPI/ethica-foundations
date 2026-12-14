import Ethica.Proofs.MissingPremises
import Ethica.Proofs.Privation

namespace Ethica.Proofs.II.EncounterJudgment

open I Profiles

variable {X A W S K V : Type} {f : Frame X A W} {i : Ideas f}
  (b : EvidenceBook i S K) (can : (K → Prop) → Prop) (s : S)

/-- Only entries consulted together in some usable stock need
to be correct at this case. II.32 supplies one route to this. -/
def sound := ∀ stock, can stock → ∀ k, stock k → b.correct s k

theorem ofParallel (h : Ground f) (law : b.Parallel) : sound b can s :=
  fun _ _ k _ => b.positiveTruth h law s k

/-- A single accessible collection settles this question here.
The rest of the record can remain unknown. -/
def decisive (target : S → V) :=
  ∃ stock, can stock ∧ ∀ t, b.agrees s t stock → target s = target t

theorem exclusionAt (ok : sound b can s) (claim : S → Prop) :
    b.excluded can claim s ↔
      ∃ stock, can stock ∧ ∀ t, b.agrees s t stock → ¬ claim t := by
  constructor
  · rintro ⟨stock,use,rule⟩
    exact ⟨stock,use,fun t same => rule t (fun k mem => (ok stock use k mem).trans (same k mem))⟩
  · rintro ⟨stock,use,rule⟩
    exact ⟨stock,use,fun t same => rule t (fun k mem =>
      (ok stock use k mem).symm.trans (same k mem))⟩

/-- II.34 locally. An unrefuted answer to a question settled
by accessible evidence need not come with any support witness. -/
theorem answerAt (ok : sound b can s) {target : S → V}
    (clear : decisive b can s target) {answer : V}
    (accepted : ¬ b.excluded can (fun t => target t = answer) s) :
    answer = target s := by
  obtain ⟨stock,use,rule⟩ := clear
  apply Classical.byContradiction
  intro bad
  exact accepted ((exclusionAt b can s ok _).mpr
    ⟨stock,use,fun t same eq => bad ((rule t same).trans eq).symm⟩)

/-- The local criterion is exact for a yes/no question. If no
collection settles it, the opposite answer survives every test. -/
theorem answerIff (ok : sound b can s) (q : S → Prop) :
    decisive b can s q ↔
      ∀ p : Prop, ¬ b.excluded can (fun t => q t = p) s → p = q s := by
  refine ⟨fun clear _ => answerAt b can s ok clear,fun all => ?_⟩
  have ex : b.excluded can (fun t => q t = (¬ q s)) s := by
    apply Classical.byContradiction
    intro no
    have impossible := (all _ no).to_iff
    exact (fun bad => bad (impossible.mp bad)) (fun yes => impossible.mpr yes yes)
  obtain ⟨stock,use,rule⟩ := (exclusionAt b can s ok _).mp ex
  refine ⟨stock,use,fun t same => propext ?_⟩
  have diff := rule t same
  constructor
  · intro yes
    exact Classical.byContradiction fun no => diff (propext (iff_of_false no (fun h => h yes)))
  · intro yes
    exact Classical.byContradiction fun no => diff (propext (iff_of_true yes no))

/-- II.35. The failure must concern the very judgment at issue.
An unasked question alone supplies neither an image nor a falsehood. -/
theorem mistakeAt (ok : sound b can s) (prompt : X → Prop) (image : K) (q : S → Prop) :
    b.mistaken can prompt image q s ↔
      prompt (b.idea s image) ∧ ¬ q s ∧ ¬ decisive b can s q := by
  constructor
  · rintro ⟨⟨shown,no⟩,wrong⟩
    refine ⟨shown,wrong,?_⟩
    rintro ⟨stock,use,fixed⟩
    exact no ((exclusionAt b can s ok _).mpr
      ⟨stock,use,fun t same yes => wrong (Eq.mpr (fixed t same) yes)⟩)
  · rintro ⟨shown,wrong,openQ⟩
    refine ⟨⟨shown,fun refute => ?_⟩,wrong⟩
    obtain ⟨stock,use,rule⟩ := (exclusionAt b can s ok _).mp refute
    exact openQ ⟨stock,use,fun t same => propext (iff_of_false wrong (rule t same))⟩

section Encounter

variable {C J L M T O : Type} {r : CausalAccount f} {x body : X}
  (i : Ideas f) (a : Panel r x body C T)

/-- An entry is the response in a test of the external body.
Only the selected entries are available, even though the table
specifies what every further test would reveal. -/
def ledger : EvidenceBook i W C :=
  ⟨fun v k => i.idea (a.profile v k),a.profile⟩

theorem faithful (use : (C → Prop) → Prop) (w : W) : sound (ledger i a) use w :=
  fun _ _ _ _ => i.faithful _

def alone (c : C) (stock : C → Prop) := ∀ j, stock j → j = c

def together (c k : C) (stock : C → Prop) := ∀ j, stock j → j = c ∨ j = k

/-- The conjecture is about the untested response. Keep the same
image and the same suggested answer throughout. An error is removed
by consulting k and at the alternative case the answer was true. -/
def corrected (w v : W) (c k : C) (prompt : X → Prop) :=
  let book := ledger i a
  let claim := fun u => a.profile u k = a.profile v k
  book.idea w c = book.idea v c ∧
  book.mistaken (alone c) prompt c claim w ∧
  book.assents (alone c) prompt c claim v ∧ ¬ book.mistaken (alone c) prompt c claim v ∧
  (¬ book.assents (together c k) prompt c claim w) ∧
  decisive book (together c k) w claim ∧
  ∃ stock, together c k stock ∧ ¬ alone c stock ∧ book.licenses w stock (fun t => ¬ claim t)

theorem byPair {w v : W} {c k : C} (same : a.profile w c = a.profile v c)
    (diff : a.profile w k ≠ a.profile v k)
    {prompt : X → Prop} (shown : prompt (i.idea (a.profile w c))) :
    corrected i a w v c k prompt := by
  let book := ledger i a
  let claim := fun u => a.profile u k = a.profile v k
  have display : book.idea w c = book.idea v c := congrArg i.idea same
  have err : book.mistaken (alone c) prompt c claim w := by
    apply (mistakeAt book _ w (faithful i a _ _) _ _ _).mpr
    refine ⟨shown,diff,?_⟩
    rintro ⟨stock,use,fix⟩
    have agree : book.agrees w v stock := by
      intro j hj
      rw [use j hj]
      exact same
    exact diff (Eq.mpr (fix v agree) rfl)
  have decision : decisive book (together c k) w claim := by
    refine ⟨(· = k),fun _ eq => Or.inr eq,fun t agree => ?_⟩
    exact congrArg (fun z => z = a.profile v k) (agree k rfl)
  have ex : book.excluded (together c k) claim w := by
    obtain ⟨stock,use,fix⟩ := decision
    exact (exclusionAt book _ _ (faithful i a _ _) _).mpr
      ⟨stock,use,fun t agree yes => diff (Eq.mpr (fix t agree) yes)⟩
  refine ⟨display,err,⟨display ▸ err.1.1,?_⟩,fun wrong => wrong.2 rfl,
    fun assent => assent.2 ex,decision,?_⟩
  · rintro ⟨stock,use,contra⟩
    exact contra v (faithful i a _ v stock use) rfl
  · exact (book.correction _ _ _ _ _ err).mp (fun wrong => wrong.1.2 ex)

/-- II.28 supplies the pair, including an actual contributing
input in each test. The prompt remains conditional. No error or
belief in an unobserved response follows from confusion alone. -/
theorem fromConfusion {pieces : J → X} {part : J → W → L → M} {full : W → V}
    {signal : W → O} {w : W} {c : C} {e : X}
    (gap : Confused i a pieces part full signal w c e) :
    ∃ v k, k ≠ c ∧ signal w = signal v ∧
      IdeaEvents.input r (a.test w k) x (a.profile w k) ∧
      IdeaEvents.input r (a.test v k) x (a.profile v k) ∧
      ∀ prompt : X → Prop, prompt (i.idea e) → corrected i a w v c k prompt := by
  obtain ⟨v,k,apart,equal,same,diff,_,_,left,right⟩ := gap.other.variation
  refine ⟨v,k,apart,equal,left,right,fun prompt shown => byPair i a same diff ?_⟩
  rwa [gap.other.tested]

end Encounter


section Freedom

variable {Act L D : Type} (t : History f S Act) (x : X)

/-- Restrict the question to action. Did any distinct thing
determine an actual act of this agent? -/
def determinesAt (y : X) (w : S) :=
  y ≠ x ∧ ∃ a, Determines t w y x a

def independent (w : S) := ¬ ∃ y, determinesAt t x y w

/-- II.35 scholium, an obstruction. On a semantics that licenses
*every* consequence true throughout all compatible histories, even
an empty usable stock refutes an impossible claim. The view need
not reveal any cause. I.29 (total) supplies the same distinct determinant
throughout the histories. -/
theorem freedomBlocked {p : Production f} {m : Mechanism f Act L D}
    (h : Ground f) (op : Operation p t m) (mode : ¬ Substance f x)
    (available : ∃ stock, can stock) :
    (∃ y, ∀ u, determinesAt t x y u) ∧
    b.excluded can (independent t x) s ∧
    ∀ prompt image, ¬ b.assents can prompt image (independent t x) s := by
  obtain ⟨g,rooted,fixed⟩ := I.totalOperation h p op
  have other : g ≠ x := fun eq => mode (eq ▸ rooted.1.1.1)
  have cause (u) : determinesAt t x g u := by
    obtain ⟨a,act,_⟩ := (fixed u x).2
    exact ⟨other,a,act⟩
  obtain ⟨stock,use⟩ := available
  have no : b.excluded can (independent t x) s :=
    ⟨stock,use,fun u _ claim => claim ⟨g,cause u⟩⟩
  exact ⟨⟨g,cause⟩,no,fun _ _ yes => yes.2 no⟩

/-- An alternative reading of consciousness of an act. The report
includes its event and fixes which act occurred. -/
def conscious :=
  ∃ stock, can stock ∧ ∃ k a, stock k ∧ i.object (b.idea s k) = t.event x a ∧
    t.acts s x a ∧ b.licenses s stock (fun u => t.acts u x a)

/-- For recognition of a cause, require a particular causal
referent to occur in the consulted stock. Knowing an existential
claim need not provide that entry. -/
def recognizes :=
  ∃ stock, can stock ∧ ∃ k, stock k ∧
    b.licenses s stock (determinesAt t x (i.object (b.idea s k)))

/-- The scholium identifies the *opinion* of freedom with
consciousness of action and ignorance of causes. This is an
interpretive rule for attribution, distinct from EvidenceBook.assents. -/
def seemsFree := conscious b can s t x ∧ ¬ recognizes b can s t x

/-- Under this reading, expanding the stock while preserving
consciousness removes the opinion exactly when the new material
lets the observer identify a determinant. -/
theorem reviseFreedom (more : (K → Prop) → Prop)
    (kept : ∀ stock, can stock → more stock) (initial : seemsFree b can s t x) :
    ¬ seemsFree b more s t x ↔
    ∃ stock, more stock ∧ ¬ can stock ∧ ∃ k, stock k ∧
      b.licenses s stock (determinesAt t x (i.object (b.idea s k))) := by
  obtain ⟨⟨stock,use,act⟩,absent⟩ := initial
  constructor
  · intro changed
    have newCause : recognizes b more s t x := Classical.byContradiction fun no =>
      changed ⟨⟨stock,kept stock use,act⟩,no⟩
    obtain ⟨items,ok,named⟩ := newCause
    exact ⟨items,ok,fun old => absent ⟨items,old,named⟩,named⟩
  · rintro ⟨items,ok,_,named⟩ still
    exact still.2 ⟨items,ok,named⟩

end Freedom
end Ethica.Proofs.II.EncounterJudgment
