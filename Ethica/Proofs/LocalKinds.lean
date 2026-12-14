import Ethica.Proofs.Kinds
import Ethica.Proofs.ConsequentIdeas
import Ethica.Proofs.PositiveContent

namespace Ethica.Proofs.II

open I PartII EncounterJudgment ConsequentIdeas ConstitutiveAnswer

variable {X A W S K U V : Type} {f : Frame X A W} {i : Ideas f}

namespace LocalKinds

/-- II.40S2. Retain the earlier examples, including the merchant's
intuitive grasp of a scaling law. Also admit a deduction from actual
perceptions of common features. Here the case must be the observer's
own world and the stock must recover that mind's view there. -/
inductive Origin : {S : Type} → EvidenceBook i S K → (K → Prop) →
    (U → S → Prop) → S → Kind → {D : Type} → (S → D) → Prop where
  | prior {S D : Type} {b : EvidenceBook i S K} {stock domains kind} {target : S → D}
      (s : S) (route : Provenance b stock domains kind target) :
      Origin b stock domains s kind target
  | observed {O D : Type} {o : Observer i O} {b : EvidenceBook i W K}
      {stock domains} {target : W → D}
      (route : ConsequentIdeas.Reason o target)
      (readView : ∀ v, b.agrees o.now v stock →
        o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
      Origin b stock domains o.now .reason target

  | consequence {O Act L D E : Type} {o : Observer i O} {b : EvidenceBook i W K}
      {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
      {e : X} {key : L} {visible : L → Prop} {premise : X → L → Prop}
      {stock domains} {target : W → E} (op : Operation p t l)
      (meaning : expresses t l (i.idea e) key target)
      (realized : ∀ k, visible k → ∃ value : W → D, Reason o value ∧
        ∀ v a, t.acts v (i.idea o.subject) a → l.test a k = value v)
      (adequate : ∀ x k, premise x k → covered o l visible (i.idea x) k)
      (fromThese : follows i l premise e key)
      (readView : ∀ v, b.agrees o.now v stock →
        o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
      Origin b stock domains o.now .reason target

variable {b : EvidenceBook i S K} {stock : K → Prop} {domains : U → S → Prop}
  {s : S} {kind : Kind} {target : S → V} {can : (K → Prop) → Prop}

theorem Origin.fixed (h : Ground f) (route : Origin b stock domains s kind target)
    (higher : kind ≠ .imagination) :
    ∀ t, b.agrees s t stock → target s = target t := by
  cases route with
  | prior _ path =>
    exact fun t same =>
      path.clear higher s t ((b.viewIff _ _ _).mpr same)
  | observed proof readView => exact fun v same => proof.settled v (readView v same)
  | consequence op meaning realized adequate fromThese readView =>
    have access := Reason.access h op realized
    have known := (answerFromPremises _ h op meaning access adequate fromThese).2.2.1
    exact fun v same => known v (readView v same)

/-- II.34 applied to the value reached by a higher route, without
an image, a prior successful case or isolation of the entire book. -/
theorem Origin.unrefuted (route : Origin b stock domains s kind target) (h : Ground f)
    (fit : FullAccount.Fit b can s) (use : can stock) (higher : kind ≠ .imagination)
    {a : V} (accepted : ¬ b.excluded can (fun t => target t = a) s) :
    a = target s :=
  answerAt b can s (FullAccount.consulted b can s h fit)
    ⟨stock,use,route.fixed h higher⟩ accepted

/-- Canonical entries need only decoding. Unused parts of the book
can misidentify their objects without affecting this judgment. -/
theorem codedHere (code : ∀ ks, can ks → ∀ k, ks k →
    b.idea s k = i.idea (b.about s k)) : sound b can s := by
  intro ks use k member
  unfold EvidenceBook.correct
  rw [code ks use k member,i.faithful]

/-- II.41 at the level of assent. II.34 and II.35 need correctness
of consulted entries here. Identification by the entire causal past
and an effects panel is just one way to obtain that correctness. -/
theorem Origin.judgment (route : Origin b stock domains s kind target)
    (h : Ground f) (ok : sound b can s) (use : can stock)
    (P : V → Prop) (prompt : X → Prop) (image : K) :
    let q := fun t => P (target t)
    (kind ≠ .imagination → ∀ a : Prop,
      ¬ b.excluded can (fun t => q t = a) s → a = q s) ∧
    (b.mistaken can prompt image q s ↔ kind = .imagination ∧
      prompt (b.idea s image) ∧ ¬ q s ∧ ¬ decisive b can s q) := by
  intro q
  have clear (higher : kind ≠ .imagination) : decisive b can s q :=
    ⟨stock,use,fun t same => congrArg P (route.fixed h higher t same)⟩
  have err := mistakeAt b can s ok prompt image q
  refine ⟨fun high _ => answerAt b can s ok (clear high),
    ⟨fun bad => ?_,fun bad => err.mpr bad.2⟩⟩
  have parts := err.mp bad
  exact ⟨Classical.byContradiction fun high => parts.2.2 (clear high),parts⟩

/-- Reusing the same route does not require a fresh perception
for every candidate answer. -/
theorem Origin.transform {D : Type} (route : Origin b stock domains s kind target)
    (higher : kind ≠ .imagination) (op : V → D) :
    Origin b stock domains s kind (fun u => op (target u)) := by
  cases route with
  | prior _ path => exact .prior s (path.transform higher op)
  | observed proof readView =>
    exact .observed (.infer (fun _ : Unit => target) (fun row => op (row ()))
      (fun _ => proof)) readView
  | consequence operation meaning realized adequate fromThese readView =>
    refine .consequence operation ?_ realized adequate fromThese readView
    obtain ⟨read,rule⟩ := meaning
    exact ⟨op ∘ read,fun v a acted => congrArg op (rule v a acted)⟩

/-- One route to the truth values of all proposed answers recovers
the value by the same kind of knowledge. No such claim is made for
an assortment of unrelated intuitive acts. -/
theorem Origin.tableIff (higher : kind ≠ .imagination) :
    Origin b stock domains s kind target ↔
    Origin b stock domains s kind (fun t v => target t = v) := by
  classical
  refine ⟨fun route => route.transform higher (fun a v => a = v),fun test => ?_⟩
  let pick (p : V → Prop) := if h : ∃ v, p v then Classical.choose h else target s
  have recover (a : V) : pick (fun v => a = v) = a := by
    have yes : ∃ v, a = v := ⟨a,rfl⟩
    unfold pick
    rw [dite_eq_left yes]
    exact (Classical.choose_spec yes).symm
  simpa only [recover] using test.transform higher pick

/-- Every question about the value can be answered in both
directions by consulting one and the same collection. -/
def distinguishesAt (b : EvidenceBook i S K) (can : (K → Prop) → Prop) (s : S)
    (target : S → V) :=
  ∃ ks, can ks ∧ ∀ P : V → Prop,
    (b.licenses s ks (fun t => P (target t)) ↔ P (target s)) ∧
    (b.licenses s ks (fun t => ¬ P (target t)) ↔ ¬ P (target s))

theorem distinctionIff (ok : sound b can s) :
    distinguishesAt b can s target ↔ decisive b can s target := by
  constructor
  · rintro ⟨ks,use,test⟩
    have yes := (test (target s = ·)).1.mpr rfl
    exact ⟨ks,use,fun t same => yes t (fun k hk => (ok ks use k hk).trans (same k hk))⟩
  · rintro ⟨ks,use,fixed⟩
    have law (P : V → Prop) : b.licenses s ks (fun t => P (target t)) ↔ P (target s) := by
      refine ⟨fun yes => yes s (ok ks use),fun here t test => ?_⟩
      change P (target t)
      rwa [← fixed t (fun k hk => (ok ks use k hk).symm.trans (test k hk))]
    exact ⟨ks,use,fun P => ⟨law P,law (fun v => ¬ P v)⟩⟩

/-- When no stock settles the question, even a single fixed prompt
could sustain an error, namely the denial of the actual answer.
This is a test of vulnerability, not a prediction of that denial. -/
theorem vulnerableIff (ok : sound b can s) {prompt : X → Prop} {image : K}
    (shown : prompt (b.idea s image)) :
    ¬ distinguishesAt b can s target ↔
    b.mistaken can prompt image (fun t => target t ≠ target s) s := by
  rw [distinctionIff ok,mistakeAt b can s ok]
  constructor
  · intro no
    refine ⟨shown,fun ne => ne rfl,?_⟩
    rintro ⟨ks,use,fixed⟩
    exact no ⟨ks,use,fun t same => Eq.symm (Classical.byContradiction fun diff =>
      (Eq.mpr (fixed t same) diff) rfl)⟩
  · rintro ⟨_,_,no⟩ ⟨ks,use,fixed⟩
    exact no ⟨ks,use,fun t same => congrArg (· ≠ target s) (fixed t same)⟩

/-- II.42 via II.41. On a higher route, the very denial that
would witness failure of discrimination would have to be an
error of imagination. A first-kind route may still distinguish
the answers if independent evidence defeats this denial. -/
theorem Origin.discriminate (route : Origin b stock domains s kind target)
    (h : Ground f) (ok : sound b can s) (use : can stock)
    {prompt : X → Prop} {image : K} (shown : prompt (b.idea s image)) :
    (kind ≠ .imagination → distinguishesAt b can s target) ∧
    ((distinguishesAt b can s target ↔ kind ≠ .imagination) ↔
      (kind = .imagination → b.mistaken can prompt image (fun t => target t ≠ target s) s)) := by
  have vulnerability := vulnerableIff (target := target) ok shown
  have yes (high : kind ≠ .imagination) : distinguishesAt b can s target := by
    apply Classical.byContradiction
    intro failure
    have verdict := route.judgment h ok use (· ≠ target s) prompt image
    exact high (verdict.2.mp (vulnerability.mp failure)).1
  exact ⟨yes,fun iff first => vulnerability.mp (fun all => iff.mp all first),
    fun gap => ⟨fun all first => vulnerability.mpr (gap first) all,yes⟩⟩

end LocalKinds

open LocalKinds

variable {b : EvidenceBook i S K} {stock : K → Prop} {domains : U → S → Prop}
  {s : S} {kind : Kind} {target : S → V} {can : (K → Prop) → Prop}

/-- II.41. For a claim about the value reached by this route, use
II.34's local answer lemma on the claim itself. By II.35, any actual
mistake requires a prompted but undecided falsehood. Its positive
content supplies no sufficient ground of refutation. -/
theorem p41 (h : Ground f) (fit : FullAccount.Fit b can s)
    (route : Origin b stock domains s kind target) (use : can stock)
    (P : V → Prop) (prompt : X → Prop) (image : K)
    (available : ∃ ks, can ks ∧ ks image)
    (mental : i.aspect (b.idea s image) = i.thought)
    (mode : ¬ Substance f (b.idea s image)) :
    let q := fun t => P (target t)
    (kind ≠ .imagination → ∀ a : Prop,
      ¬ b.excluded can (fun t => q t = a) s → a = q s) ∧
    (b.mistaken can prompt image q s ↔ kind = .imagination ∧
      prompt (b.idea s image) ∧ ¬ q s ∧ ¬ decisive b can s q) ∧
    (b.mistaken can prompt image q s → ¬ FullAccount.feature b can s q ∧ b.missing can q s) := by
  intro q
  obtain ⟨correct,err⟩ := route.judgment h (FullAccount.consulted b can s h fit) use P prompt image
  obtain ⟨_,_,gap⟩ := byPromptedJudgment b can s h fit prompt image q available mental mode
  exact ⟨correct,err,gap⟩

/-- II.42. An account of the value by reason or intuition supplies
an account of all the verdicts by that very method. Operationally,
exclusion of the first kind requires a further gap. It is exactly
the possibility of an unopposed denial of the actual answer. -/
theorem p42 (h : Ground f) (fit : FullAccount.Fit b can s)
    (route : Origin b stock domains s kind target) (use : can stock)
    {prompt : X → Prop} {image : K} (shown : prompt (b.idea s image)) :
    (kind ≠ .imagination →
      Origin b stock domains s kind (fun t v => target t = v) ∧
      distinguishesAt b can s target) ∧
    ((distinguishesAt b can s target ↔ kind ≠ .imagination) ↔
      (kind = .imagination → b.mistaken can prompt image (fun t => target t ≠ target s) s)) := by
  obtain ⟨yes,only⟩ := route.discriminate h (FullAccount.consulted b can s h fit) use shown
  exact ⟨fun high => ⟨(Origin.tableIff high).mp route,yes high⟩,only⟩

end Ethica.Proofs.II
