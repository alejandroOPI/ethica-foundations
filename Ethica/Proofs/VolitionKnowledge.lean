import Ethica.Proofs.JudgmentActs
import Ethica.Proofs.LocalKinds
import Ethica.Proofs.Certainty

namespace Ethica.Proofs.II.VolitionKnowledge

open I PartII EncounterJudgment Certainty

variable {X A W K S T U O : Type} {f : Frame X A W} {i : Ideas f}
  {b : EvidenceBook i S K} {stock : K → Prop} {can : (K → Prop) → Prop}
  {s : S} {issue : S → Bool} {kind : Kind} {domains : U → S → Prop}
  {notice : Prop} {a : Acts i T S}

/-- II.41 applied at the place where an answer was issued. Only
the consulted entries need to fit. A denial is an exclusion, and an
affirmation survives every exclusion. This implication says nothing
about whether the answer was issued. -/
theorem correctSign (h : Ground f) (fit : FullAccount.Fit b can s)
    (route : LocalKinds.Origin b stock domains s kind issue) (use : can stock)
    (higher : kind ≠ .imagination) {sign : Bool}
    (said : b.verdict can issue s notice sign) : issue s = sign := by
  cases sign with
  | false =>
    obtain ⟨_,ok,rule⟩ := said
    exact Bool.eq_false_iff.mpr (rule s (FullAccount.consulted _ _ _ h fit _ ok))
  | true => exact (route.unrefuted h fit use higher said.1).symm

/-- Information about the internal question of an idea. A local
derivation is required only where a volition actually occurs.
There is no rule producing a volition from a verdict. -/
structure Reading (a : Acts i T S) (b : EvidenceBook i S K) (U : Type) where
  core : X → K → Prop
  sample : W ⊕ T → X → S
  fits : ∀ d x, a.present d (i.idea x) → a.meaning x (sample d x)
  same : ∀ x u v, a.meaning x u → a.meaning x v → b.agrees u v (core x)
  issued : ∀ d v, a.will v → a.present d v →
    let x := a.topic v
    let s := sample d x
    ∃ (can : (K → Prop) → Prop) (domains : U → S → Prop) (kind : Kind) (notice : Prop),
      FullAccount.Fit b can s ∧ can (core x) ∧ kind ≠ .imagination ∧
      LocalKinds.Origin b (core x) domains s kind (a.question x) ∧
      b.verdict can (a.question x) s notice (a.affirms v)

def answers (a : Acts i T S) (d : W ⊕ T) (x : X) :=
  ∃ u, a.will u ∧ a.topic u = x ∧ a.present d u

/-- An occurrence of some answer to an already treated topic
depends only on its intrinsic readings when the idea is present.
There is no polarity, token name or demand for a positive answer
in the definition. Topics never treated may remain silent. -/
def Reading.replay (r : Reading a b U) :=
  ∀ v, a.will v → ∀ c d, a.present c (i.idea (a.topic v)) →
    a.present d (i.idea (a.topic v)) →
    b.agrees (r.sample c (a.topic v)) (r.sample d (a.topic v)) (r.core (a.topic v)) →
    answers a c (a.topic v) → answers a d (a.topic v)

theorem Reading.byTrigger (r : Reading a b U)
    (on : (x : X) → ({k // r.core x k} → X) → Prop)
    (law : ∀ d x, a.present d (i.idea x) →
      (answers a d x ↔ on x (b.view (r.core x) (r.sample d x)))) : r.replay := by
  intro v _ c d left right same existsHere
  apply (law d _ right).mpr
  rw [← (b.viewIff _ _ _).mpr same]
  exact (law c _ left).mp existsHere

theorem Reading.coherent (r : Reading a b U) (h : Ground f) (a3 : a.RequiresIdea)
    (possible : ∀ v, a.will v → ∃ t, a.conceived t v) : a.Coherent := by
  constructor
  · intro v will
    obtain ⟨t,here⟩ := possible v will
    exact ⟨_,r.fits _ _ (a3 v will (.inr t) here)⟩
  intro v will s valid
  obtain ⟨t,here⟩ := possible v will
  obtain ⟨_,_,_,_,fit,use,high,route,said⟩ := r.issued (.inr t) v will here
  have same := r.same _ _ s (r.fits _ _ (a3 v will (.inr t) here)) valid
  exact (route.fixed h high s same).symm.trans (correctSign h fit route use high said)

/-- Conceivability supplies a seed for each actual type of volition.
Transport the existence of an answer, then recover its identity by
the internal question and individuation. -/
theorem Reading.decidesIff (r : Reading a b U) (a3 : a.RequiresIdea)
    (possible : ∀ v, a.will v → ∃ t, a.conceived t v) : a.Decides ↔ r.replay := by
  constructor
  · exact fun total v will _ d _ live _ _ => total v will d live
  intro again v will d live
  obtain ⟨t,here⟩ := possible v will
  have present := a3 v will (.inr t) here
  exact again v will _ d present live (r.same _ _ _ (r.fits _ _ present) (r.fits _ _ live))
    ⟨v,will,rfl,here⟩

variable {H Act : Type} {t : History f H Act}

/-- II.48 and II.49. Nonfreedom and the internal content of an
issued answer precede the extra requirement for reciprocal dependence.
The resulting corollary by topic ranges over topics ever answered. -/
theorem reciprocalIff (h : Ground f) (m : Mind i) (located : a.requiresSubject m)
    (r : Reading a b U) (a3 : a.RequiresIdea)
    (unique : a.IndividuatesActs) (possible : ∀ v, a.will v → ∃ d, a.conceived d v) :
    (∀ v, a.will v → ¬ FreeCause t v ∧
      ∀ s, a.meaning (a.topic v) s → a.question (a.topic v) s = a.affirms v) ∧
    ((∀ v, a.will v → a.Constitutive v (i.idea (a.topic v))) ↔ r.replay) ∧
    (r.replay → ∀ d x, answers a d x ↔
      (∃ v, a.represents v x) ∧ a.present d (i.idea x)) := by
  have right := r.coherent h a3 possible
  have sufficient := r.decidesIff a3 possible
  refine ⟨fun v will => ⟨(volitionGap m a located will).2 t,right.2 v will⟩,
    (a.essenceIff a3 right unique).trans sufficient,?_⟩
  intro replay d x
  constructor
  · rintro ⟨u,will,rfl,live⟩
    exact ⟨⟨u,will,rfl⟩,a3 u will _ live⟩
  · rintro ⟨⟨v,will,rfl⟩,here⟩
    exact sufficient.mpr replay v will d here

section Scholium

variable {o : Observer i O} {book : EvidenceBook i W K} {q : W → Bool}
  {e : X} {report : O → Prop} {question : W → Prop}

/-- II.49 scholium. Certainty in II.43's positive sense settles
assent or denial. An actual notice of opposition must have a ground
in the available view. A bare absence of notice supplies no proof. -/
theorem certainVerdict (h : Ground f) (fit : FullAccount.Fit book can o.now)
    (proof : Certain o e book can report question)
    (about : ∀ w, q w = true ↔ question w)
    (aware : notice → doubt o report question o.now) (sign : Bool) :
    book.verdict can q o.now notice sign ↔ q o.now = sign := by
  have quiet : ¬ notice := fun yes => proof.undoubted (aware yes)
  have denies : book.excluded can (fun v => q v = true) o.now ↔ q o.now = false := by
    constructor
    · rintro ⟨_,ok,no⟩
      exact Bool.eq_false_iff.mpr (no _ (FullAccount.consulted _ _ _ h fit _ ok))
    intro negative
    have ne : True ≠ report (o.view (i.idea o.subject) o.now) := by
      intro eq
      exact Bool.false_ne_true (negative.symm.trans
        ((about _).mpr (Eq.mp (eq.trans proof.correct) trivial)))
    obtain ⟨keys,use,no⟩ := proof.rejects True ne
    exact ⟨keys,use,fun v same yes => no v same (eq_true ((about v).mp yes))⟩
  cases sign <;> simp [EvidenceBook.verdict,denies,quiet]

/-- The other direction fails even at a single episode. A false
affirmation can be unopposed. II.41 gives both its kind and the
missing distinction. No report can meet II.43 for that question. -/
theorem falseAssent (h : Ground f) (fit : FullAccount.Fit book can o.now)
    {domains : U → W → Prop} (route : LocalKinds.Origin book stock domains o.now kind q)
    (use : can stock) {image : K} (available : ∃ ks, can ks ∧ ks image)
    (mental : i.aspect (book.idea o.now image) = i.thought)
    (mode : ¬ Substance f (book.idea o.now image))
    (yes : book.verdict can q o.now notice true) (wrong : q o.now = false) :
    ¬ notice ∧ kind = .imagination ∧
    book.missing can (fun w => q w = true) o.now ∧
    (∀ z (read : O → Prop), ¬ Certain o z book can read (fun w => q w = true)) ∧
    (∀ (a : Form.Display o) n, ¬ a.knowsAgain
      (right o (fun _ => True) (fun w => q w = true)) n o.now) := by
  obtain ⟨_,iff,gap⟩ := p41 h fit route use (· = true) (· = book.idea o.now image)
    image available mental mode
  have error : book.mistaken can (· = book.idea o.now image) image
      (fun w => q w = true) o.now := ⟨⟨rfl,yes.1⟩,fun eq => Bool.false_ne_true (wrong.symm.trans eq)⟩
  obtain ⟨first,_,wrong,no⟩ := iff.mp error
  exact ⟨yes.2,first,(gap error).2,fun _ _ certain => no certain.evidence,
    fun _ _ reflects => wrong (Eq.mp ((Certainty.reflectionIff _ _ _ _ _).mp reflects).1 trivial)⟩

/-- A failure to know either answer by reflection is equivalent to
a live conflict, when the stock and the first view distinguish
exactly the same alternatives. No supported interpreter is needed. -/
theorem conflictIff (a : Form.Display o) (n : Nat)
    (same : ∀ w, book.agrees o.now w stock ↔
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) w) :
    book.conflict q o.now stock ↔
      ¬ ∃ sign, a.knowsAgain (right o (fun _ => sign) q) n o.now := by
  constructor
  · rintro ⟨u,v,left,other,ne⟩ ⟨sign,reflection⟩
    have clear := ((Certainty.reflectionIff _ _ _ _ _).mp reflection).2
    exact ne ((clear _ ((same _).mp left)).symm.trans (clear _ ((same _).mp other)))
  intro none
  have openQ : ¬ Profiles.Settled (o.view (i.idea o.subject)) q o.now :=
    fun clear => none ⟨q o.now,(Certainty.reflectionIff _ _ _ _ _).mpr ⟨rfl,clear⟩⟩
  obtain ⟨v,eq,ne⟩ := Profiles.unsettled.mp openQ
  exact ⟨o.now,v,fun _ _ => rfl,(same _).mpr eq,ne⟩

end Scholium
end Ethica.Proofs.II.VolitionKnowledge
