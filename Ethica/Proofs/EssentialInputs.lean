import Ethica.Proofs.OriginOfAction
import Ethica.Proofs.BodilyDetermination

namespace Ethica.Proofs.III.EssentialInputs

open I II BodilyDetermination OriginOfAction

variable {X A W O Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f W Act} {p : Production f} {m : Mechanism f Act K D}
  {x y g : X} {k j : K} {s e : X × K}

/-- The single test version of III.2's intervention. Change the
entire row at one source key, holding even unused rows fixed.
Assignments need not be jointly realized histories. -/
def sensitive (m : Mechanism f Act K D) (s e : X × K) :=
  ∃ g, Root f g ∧ ∃ u v : X → K → D → Prop,
    (∀ x k, (x,k) ≠ s → u x k = v x k) ∧
    m.answer g e.1 e.2 u ≠ m.answer g e.1 e.2 v

/-- Only the laws at a genuine source enter the comparison. -/
def supports (m : Mechanism f Act K D) (links : X × K → X × K → Prop) :=
  ∀ g, Root f g → ∀ y j u v, (∀ x k, links (x,k) (y,j) → u x k = v x k) →
    m.answer g y j u = m.answer g y j v

theorem declared (m : Mechanism f Act K D) : supports m m.uses :=
  fun g _ y j u v agree => m.localAnswer g y j u v (fun x k used d =>
    (congrFun (agree x k used) d).to_iff)

/-- Even without finiteness the intersection of all sufficient
input lists is exactly the relation of single-test sensitivity. -/
theorem indispensable :
    sensitive m s e ↔ ∀ links, supports m links → links s e := by
  constructor
  · rintro ⟨root,rt,u,v,same,ne⟩ links ok
    apply Classical.byContradiction
    intro no
    exact ne (ok root rt _ _ u v (fun x k edge =>
      same x k (fun eq => no (eq ▸ edge))))
  · intro every
    apply Classical.byContradiction
    intro none
    let links := fun a b => b ≠ e ∨ a ≠ s
    have enough : supports m links := by
      intro z rt y j u v agree
      by_cases eq : (y,j) = e
      · subst e
        exact Classical.byContradiction fun diff =>
          none ⟨z,rt,u,v,fun x k ne => agree x k (.inr ne),diff⟩
      · exact declared m z rt _ _ u v (fun x k _ => agree x k (.inl eq))
    exact (every links enough).elim (fun no => no rfl) (fun no => no rfl)

theorem necessary (yes : sensitive m s e) : m.uses s e :=
  indispensable.mp yes _ (declared m)

theorem leastIff :
    supports m (sensitive m) ↔
    ∃ links, supports m links ∧ ∀ other, supports m other →
      ∀ s e, links s e → other s e := by
  refine ⟨fun ok => ⟨_,ok,fun _ all _ _ yes => indispensable.mp yes _ all⟩,?_⟩
  rintro ⟨links,ok,least⟩ root rt y j u v agree
  exact ok root rt _ _ u v (fun x k edge =>
    agree x k (indispensable.mpr (fun _ all => least _ all _ _ edge)))

/-- A finite list suffices at each assignment. There need be no
uniform finite bound and the list can depend on the input values. -/
def witnessed (m : Mechanism f Act K D) :=
  ∀ g, Root f g → ∀ y j u, ∃ keys : List (X × K),
    ∀ v, (∀ x k, (x,k) ∈ keys → u x k = v x k) →
      m.answer g y j u = m.answer g y j v

theorem ofFinite (bound : ∀ e, ∃ keys : List (X × K), ∀ s, m.uses s e → s ∈ keys) :
    witnessed m := by
  intro z rt y j u
  obtain ⟨keys,all⟩ := bound (y,j)
  exact ⟨keys,fun v agree => declared m z rt y j u v (fun x k use => agree x k (all _ use))⟩

/-- Remove dispensable entries one at a time by splicing two
assignments. The last step uses the finite witness for the first
assignment, so no limiting argument is required. -/
theorem sufficient (finite : witnessed m) : supports m (sensitive m) := by
  classical
  intro z rt y j u v agree
  obtain ⟨keys,fixes⟩ := finite z rt y j u
  have cert : ∀ w, (∀ x k, sensitive m (x,k) (y,j) → u x k = w x k) →
      (∀ x k, (x,k) ∈ keys → u x k = w x k) → m.answer z y j u = m.answer z y j w :=
    fun w _ => fixes w
  clear fixes
  induction keys with
  | nil => exact cert v agree (by simp)
  | cons a rest ih =>
    apply ih
    intro w kept same
    by_cases key : sensitive m a (y,j)
    · apply cert w kept
      intro x k mem
      rcases List.mem_cons.mp mem with eq|old
      · subst a
        -- This row must be left in the certificate.
        exact kept x k key
      · exact same x k old
    · let row := fun x k => if (x,k) = a then u x k else w x k
      have left : m.answer z y j u = m.answer z y j row := by
        apply cert
        · intro x k use
          by_cases eq : (x,k) = a
          · simp [row,eq]
          · simpa [row,eq] using kept x k use
        intro x k mem
        by_cases eq : (x,k) = a
        · simp [row,eq]
        · simpa [row,eq] using same x k ((List.mem_cons.mp mem).resolve_left eq)
      exact left.trans (Classical.byContradiction fun diff => key
        ⟨z,rt,row,w,fun x k ne => by simp [row,ne],diff⟩)

/-- III.2 tests a whole class of sources at once. When the least
relation suffices, any such variation is witnessed by one source
and one key, possibly at a different pair of assignments. -/
theorem changesIff (ok : supports m (sensitive m)) (group : X → Prop) (y : X) :
    changes m group y ↔ ∃ x k j, group x ∧ sensitive m (x,k) (y,j) := by
  constructor
  · rintro ⟨z,rt,j,u,v,same,ne⟩
    apply Classical.byContradiction
    intro none
    exact ne (ok z rt y j u v (fun x k edge => funext fun d =>
      propext (same x k (necessary edge) (fun mem => none ⟨x,k,j,mem,edge⟩) d)))
  · rintro ⟨x,k,j,mem,z,rt,u,v,same,ne⟩
    refine ⟨z,rt,j,u,v,?_,ne⟩
    intro a l _ outside d
    exact (congrFun (same a l (fun eq => outside ((show x = a from (congrArg Prod.fst eq).symm) ▸ mem))) d).to_iff

/-- I.36's successful one-key comparison to silence already
witnesses sensitivity, even for an infinite law. -/
theorem detected (rt : Root f g) (hit : produces m g x k y j) :
    sensitive m (x,k) (y,j) := by
  obtain ⟨a,b,diff⟩ := hit
  refine ⟨g,rt,(fun z l d => z = x ∧ l = k ∧ d = a),
    (fun _ l d => False ∧ l = k ∧ d = a),?_,?_⟩
  · intro z l ne
    funext d
    apply propext
    exact ⟨fun yes => (ne (Prod.ext yes.1 yes.2.1)).elim,fun no => no.1.elim⟩
  · intro eq
    exact diff (iff_of_eq (congrArg (· = b) eq))

/-- Use the law at the unique root for every source argument.
Mechanism.localAnswer also tests non-roots, whereas III.2 and
all governed histories only use genuine roots. -/
def canonical (rt : Root f g) (ok : supports m (sensitive m)) : Mechanism f Act K D :=
  { m with
    uses := sensitive m
    causal := fun _ _ edge => m.causal _ _ (necessary edge)
    answer := fun _ => m.answer g
    localAnswer := fun _ y j u v agree =>
      ok g rt y j u v (fun x k edge => funext fun d => propext (agree x k edge d)) }

/-- Replacing the input list this way leaves the history and all
answers on that history intact. I.16 supplies enabledness at the
chosen root even when constructing a response for another name. -/
theorem preserved (h : Ground f) (op : Operation p t m)
    (rt : Root f g) (ok : supports m (sensitive m)) :
    Operation p t (canonical rt ok) ∧
    ∀ x k, value t (canonical rt ok) x k = value t m x k := by
  have same (w) := rt.1.2 _ (t.divine w).1
  obtain ⟨u,rooted,_,range,_⟩ := I.p16 h p.express
  rw [rt.1.2 u rooted.1.1.1] at range
  constructor
  · refine ⟨?_,op.realizes,fun _ x _ row =>
      op.represent g x (op.realizes g x (range.mp p.articulate x)) row,
      op.separate,op.manifest⟩
    intro w z a
    rw [op.law]
    unfold I.Fits
    rw [same w]
    rfl
  · intro z l
    funext w
    unfold value
    rw [same w]
    rfl

/-- III.3 for the least sufficient law. A passion exposes an
unsettled input that can actually affect the answer in a test.
A gratuitous entry in the original list no longer suffices. -/
theorem classification (h : Ground f) (op : Operation p t m)
    (rt : Root f g) (ok : supports m (sensitive m)) (o : Observer i O) (y : X) (j : K) :
    (action o t (canonical rt ok) y j ↔
      ∀ x k, sensitive m (x,k) (y,j) → clear o t m x k) ∧
    (passion o t (canonical rt ok) y j ↔
      ∃ x k, sensitive m (x,k) (y,j) ∧ ¬ clear o t m x k) := by
  obtain ⟨law,equal⟩ := preserved h op rt ok
  have same (x k) : clear o t (canonical rt ok) x k = clear o t m x k := by
    unfold clear
    rw [equal]
  simpa only [same,show (canonical rt ok).uses = sensitive m from rfl] using origins h law o y j

/-- III.1. The original I.36 probe suffices for a genuine effect
in the reduced law. No premise about recovery from the outcome
or the size of the original list is required here. -/
theorem agency (h : Ground f) (op : Operation p t m)
    (rt : Root f g) (ok : supports m (sensitive m)) (o : Observer i O)
    {domain : X → Prop} (held : o.sees x) (relevant : domain x)
    (visible : ReadsPower p (fun z => o.sees z ∧ domain z)
      (OriginOfAction.probe m (t.source o.now) k)) :
    ∃ y j, produces m (t.source o.now) x k y j ∧ sensitive m (x,k) (y,j) ∧
      (¬ clear o t m x k → passion o t (canonical rt ok) y j) ∧
      (clear o t m x k → (∀ z l, sensitive m (z,l) (y,j) →
        (z,l) ≠ (x,k) → clear o t m z l) → action o t (canonical rt ok) y j) := by
  obtain ⟨⟨y,j,hit,_⟩,_⟩ := III.p1 h op o held relevant visible
  have root : Root f (t.source o.now) := (rt.1.2 _ (t.divine o.now).1).symm ▸ rt
  have edge := detected root hit
  obtain ⟨act,pass⟩ := classification h op rt ok o y j
  refine ⟨y,j,hit,edge,fun no => pass.mpr ⟨_,_,edge,no⟩,fun yes rest => act.mpr ?_⟩
  intro z l use
  by_cases eq : (z,l) = (x,k)
  · cases eq
    exact yes
  · exact rest _ _ use eq

end Ethica.Proofs.III.EssentialInputs
