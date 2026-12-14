import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.Kinds
import Ethica.Proofs.Volition

namespace Ethica.Proofs.II

open I
variable {X A W S K T U H Act Key D Point : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f H Act} {l : Mechanism f Act Key D} {p : Production f}
  (h : Ground f) (op : Operation p t l) (m : Mind i) (a : Acts i T S)

/-- A particular act belongs to this mind. A dated occurrence
implies existence at the corresponding state. -/
structure Situated (m : Mind i) (a : Acts i T S) (q : Scope f Point) : Prop where
  tracks : ∀ w, f.holds w m.mind → f.holds w m.subject
  mental : ∀ v, a.will v → ∀ w, f.holds w v → f.holds w m.mind
  dated : ∀ v, a.will v → ∀ w d, q.present v w d → f.holds w v

/-- The part of mental dependence used in the negative argument.
It speaks only about presence in states, with no calendar of events. -/
def Acts.requiresSubject (a : Acts i T S) (m : Mind i) :=
  ∀ v, a.will v → ∀ w, f.holds w v → f.holds w m.subject

theorem Situated.subject {m : Mind i} {a : Acts i T S} {q : Scope f Point}
    (s : Situated m a q) : a.requiresSubject m :=
  fun v will w here => s.tracks w (s.mental v will w here)

/-- The same absence excludes a free volition under D7 for every
history. It says nothing yet about who determines an actual act. -/
theorem volitionGap (located : a.requiresSubject m) {v : X} (will : a.will v) :
    (∃ w, ¬ f.holds w v) ∧ ∀ {H Act : Type} (t : History f H Act), ¬ FreeCause t v := by
  obtain ⟨w,absent⟩ := m.transient
  have gap : ¬ f.holds w v := fun here => absent (located v will w here)
  exact ⟨⟨w,gap⟩,fun _ free => gap (((intrinsicIff w).mp free.1).1 w)⟩

/-- Start at a volition and follow the dated links backwards.
The domain is fixed before any sequence of causes is selected. -/
inductive Acts.ancestry (a : Acts i T S) (q : Scope f Point) : X → Prop where
  | act {v} : a.will v → a.ancestry q v
  | prior {y x} : Link q y x → a.ancestry q x → a.ancestry q y

theorem Acts.origins {q : Scope f Point} (all : Origin q) :
    OriginOn q (a.ancestry q) :=
  fun x ns here => (all x ns).imp_right fun ⟨y,link⟩ => ⟨y,link,.prior link here⟩

variable (q : Scope f Point) (situated : Situated m a q)
  (dates : DatedLaws q) (origin : OriginOn q (a.ancestry q))
  (causes : ∀ x, a.ancestry q x → ActingAt t x)

include h situated dates in
/-- A dated predecessor need not itself be a volition. Its presence
would transmit to the volition, so the original gap persists. -/
theorem ancestryGap [Nonempty Point] {v : X} (past : a.ancestry q v) :
    ModeWithGap q v := by
  induction past with
  | act will =>
    obtain ⟨gap,_⟩ := volitionGap m a situated.subject will
    refine ⟨(otherConceptIff h.classification _).mp (otherConceptOfGap h gap),?_⟩
    obtain ⟨w,miss⟩ := gap
    obtain ⟨d⟩ := ‹Nonempty Point›
    exact fun all => miss (situated.dated _ will w d (all w d))
  | prior edge _ ih =>
    exact ⟨edge.2.1,fun all => ih.2 fun w d =>
      dates.transmits _ _ edge.2.2.1 w d (all w d)⟩

include h op dates in
/-- The I.32 argument is independent of how the first idea is
identified. With literal identity the tracking premise is automatic.
The domain of predecessors and its action laws must still be given. -/
theorem subjectSeries (reading : ModeIdentity.Reading f) {subject : X}
    (away : ∃ w, ¬ f.holds w subject)
    (tracks : ∀ w, f.holds w (reading.idea subject) → f.holds w subject)
    {keep : X → Prop} (bounded : ∀ v, keep v → ModeWithGap q v)
    (origin : OriginOn q keep) (causes : ∀ x, keep x → ActingAt t x) :
    ∃ g, Root f g ∧
      ConstrainedBy t (reading.idea subject) g ∧ ¬ FreeCause t (reading.idea subject) ∧
      ∀ v, keep v → ConstrainedBy t v g ∧ ¬ FreeCause t v ∧
        ∃ seq : Nat → X, seq 0 = v ∧
          (∀ w b, t.acts w (reading.idea subject) b → t.event (reading.idea subject) b = v →
            Determines t w (seq 1) (reading.idea subject) b) ∧
          ∀ n, ModeWithGap q (seq n) ∧ Link q (seq (n+1)) (seq n) ∧
            ConstrainedBy t (seq n) (seq (n+1)) := by
  have absent : ∃ w, ¬ f.holds w (reading.idea subject) := by
    obtain ⟨w,gap⟩ := away
    exact ⟨w,fun here => gap (tracks w here)⟩
  obtain ⟨g,r,mental,bound,_⟩ :=
    I.willInHistories (Point := Point) h p op (otherConceptOfGap h absent)
  refine ⟨g,r,mental,bound,?_⟩
  intro v past
  have gap := bounded v past
  obtain ⟨y,ry,driven,forced,_,routes⟩ :=
    I.willInHistories (Point := Point) h p op ((otherConceptIff h.classification v).mpr gap.1)
  rw [r.1.2 y ry.1.1.1] at driven
  obtain ⟨seq,start,steps⟩ := (routes q).1 dates origin causes past gap.2
  refine ⟨driven,forced,seq,start,?_,steps⟩
  intro w b does event
  refine ⟨does,?_⟩
  rw [event,← start]
  exact (steps 0).2.1.2.2.2

include h op situated dates origin causes in
/-- II.48. Each volition and every dated predecessor admits a
regress. When one of these is the event of the mind's own action,
the first link determines that very action. -/
theorem p48 [Nonempty Point] :
    ∃ g, Root f g ∧ First m.toActivity m.mind ∧
      ConstrainedBy t m.mind g ∧ ¬ FreeCause t m.mind ∧
      ∀ v, a.ancestry q v → ConstrainedBy t v g ∧ ¬ FreeCause t v ∧
        ∃ seq : Nat → X, seq 0 = v ∧
          (∀ w b, t.acts w m.mind b → t.event m.mind b = v →
            Determines t w (seq 1) m.mind b) ∧
          ∀ n, ModeWithGap q (seq n) ∧ Link q (seq (n+1)) (seq n) ∧
            ConstrainedBy t (seq n) (seq (n+1)) := by
  obtain ⟨_,first,_⟩ := embodiedIdea m h
  obtain ⟨g,r,bound⟩ := subjectSeries h op q dates (ModeIdentity.named i)
    m.transient situated.tracks (fun _ => ancestryGap h m a q situated dates) origin causes
  exact ⟨g,r,first,bound⟩

namespace EvidenceBook

variable (b : EvidenceBook i S K) (can : (K → Prop) → Prop)
  (issue : S → Bool) (s : S)

/-- A conflict actually noticed. The mind need not notice every
alternative compatible with its sensory record. -/
def conflict (stock : K → Prop) :=
  ∃ u v, b.agrees s u stock ∧ b.agrees s v stock ∧ issue u ≠ issue v

/-- The scholium to II.49. Exclusion leads to denial. Awareness
of inadequate perception can suspend assent. Otherwise the content
of a prompted presentation is affirmed by default. -/
def verdict (notices : Prop) (sign : Bool) :=
  if sign then ¬ b.excluded can (fun u => issue u = true) s ∧ ¬ notices
  else b.excluded can (fun u => issue u = true) s

theorem suspends (notices : Prop) :
    (¬ ∃ sign, b.verdict can issue s notices sign) ↔
      notices ∧ ¬ b.excluded can (fun u => issue u = true) s := by
  constructor
  · intro none
    have openQ : ¬ b.excluded can (fun u => issue u = true) s := fun yes => none ⟨false,yes⟩
    exact ⟨Classical.byContradiction fun no => none ⟨true,openQ,no⟩,openQ⟩
  · rintro ⟨yes,openQ⟩ ⟨sign,answer⟩
    cases sign
    · exact openQ answer
    · exact answer.2 yes

variable {b issue can} (law : b.Parallel) {stock : K → Prop}
  {domains : U → S → Prop} {kind : PartII.Kind}

include h law in
theorem settledVerdict (route : Provenance b stock domains kind issue)
    (higher : kind ≠ .imagination) (usable : can stock) {noticed : Prop}
    (sound : noticed → b.conflict issue s stock) (sign : Bool) :
    b.verdict can issue s noticed sign ↔ issue s = sign := by
  have clear := route.clear higher
  have quiet : ¬ noticed := by
    intro yes
    obtain ⟨u,v,left,right,ne⟩ := sound yes
    exact ne ((clear s u ((b.viewIff _ _ _).mpr left)).symm.trans
      (clear s v ((b.viewIff _ _ _).mpr right)))
  have excludes : b.excluded can (fun u => issue u = true) s ↔ issue s = false := by
    constructor
    · rintro ⟨_,_,no⟩
      exact Bool.eq_false_iff.mpr (b.justified h law no)
    · intro no
      have forced := ((globalKinds h law route usable).1 higher s false).mpr no
      exact ⟨stock,usable,fun t same yes => Bool.false_ne_true ((forced t same).symm.trans yes)⟩
  cases sign <;> simp [verdict,excludes,quiet]

/-- The possibility of a contrary report is a feature of the
readings. Awareness of that possibility is a separate event. -/
theorem reflectedGap (j : Judgment S ({k // stock k} → X) Bool)
    (signal : j.signal = b.view stock) :
    b.conflict j.reality s stock ↔ ¬ ∀ n, Reflects j n s := by
  have reflection : ClearAt j s ↔ ∀ n, Reflects j n s :=
    ⟨fun yes => ((certaintyReport j s).mp yes).1,fun all => (localTruth j s).mpr (all 1)⟩
  rw [← reflection]
  constructor
  · rintro ⟨u,v,left,right,ne⟩ clear
    exact ne ((clear u (by rw [signal]; exact (b.viewIff _ _ _).mpr left)).symm.trans
      (clear v (by rw [signal]; exact (b.viewIff _ _ _).mpr right)))
  · intro unclear
    apply Classical.byContradiction
    intro no
    apply unclear
    intro t same
    rw [signal] at same
    exact Classical.byContradiction fun ne =>
      no ⟨s,t,fun _ _ => rfl,(b.viewIff _ _ _).mp same,ne⟩

include h law in
theorem reflectiveSuspension (j : Judgment S ({k // stock k} → X) Bool)
    (signal : j.signal = b.view stock)
    (limited : ∀ ks, can ks → ∀ k, ks k → stock k) (aware : Prop) :
    (¬ ∃ sign, b.verdict can j.reality s (aware ∧ ¬ ∀ n, Reflects j n s) sign) ↔
      aware ∧ b.conflict j.reality s stock := by
  rw [b.suspends,← reflectedGap s j signal]
  refine ⟨And.left,fun known => ⟨known,?_⟩⟩
  apply (b.noExclusion h law can _ s).mpr
  intro ks ok
  obtain ⟨u,v,left,right,ne⟩ := known.2
  by_cases yes : j.reality u = true
  · exact ⟨u,fun k use => left k (limited _ ok k use),yes⟩
  · exact ⟨v,fun k use => right k (limited _ ok k use),by
      cases a : j.reality u <;> cases b : j.reality v <;> simp_all⟩

end EvidenceBook

/-- Each topic has intrinsic readings. Additional evidence and
awareness of ambiguity may vary across existence and conception
tests. The rules for emitting a verdict do not name its token. -/
structure Deliberation (a : Acts i T S) (b : EvidenceBook i S K) (U : Type) where
  studies : X → Prop
  includes : ∀ v, a.will v → studies (a.topic v)
  core : X → K → Prop
  domains : X → U → S → Prop
  kind : X → PartII.Kind
  route : ∀ x, studies x → Provenance b (core x) (domains x) (kind x) (a.question x)
  higher : ∀ x, studies x → kind x ≠ .imagination
  common : ∀ x s t, a.meaning x s → a.meaning x t → b.agrees s t (core x)
  sample : W ⊕ T → X → S
  fits : ∀ d x, a.present d (i.idea x) → a.meaning x (sample d x)
  can : W ⊕ T → X → (K → Prop) → Prop
  usable : ∀ d x, can d x (core x)
  notices : W ⊕ T → X → Prop
  sound : ∀ d x, notices d x → b.conflict (a.question x) (sample d x) (core x)
  response : ∀ d x, studies x → a.present d (i.idea x) → ∀ sign,
    (∃ v, a.will v ∧ a.topic v = x ∧ a.present d v ∧ a.affirms v = sign) ↔
      b.verdict (can d x) (a.question x) (sample d x) (notices d x) sign

variable {a} {b : EvidenceBook i S K} (law : b.Parallel) (r : Deliberation a b U)
  (requiresIdea : a.RequiresIdea)

include h law r in
theorem Deliberation.answers {x} (study : r.studies x) {d} (here : a.present d (i.idea x))
    (sign : Bool) :
    (∃ v, a.will v ∧ a.topic v = x ∧ a.present d v ∧ a.affirms v = sign) ↔
      a.question x (r.sample d x) = sign :=
  (r.response d x study here sign).trans
    (EvidenceBook.settledVerdict h _ law (r.route _ study) (r.higher _ study)
      (r.usable d x) (r.sound d x) sign)

include h law r in
theorem Deliberation.decides : a.Decides := by
  intro v will d here
  obtain ⟨u,act,topic,live,_⟩ := (r.answers h law (r.includes v will) here _).mpr rfl
  exact ⟨u,act,topic,live⟩

/-- Conceptual priority only for acts outside the range of the
idea map. No order is imposed on an idea and itself. -/
structure Stages (a : Acts i T S) where
  earlier : T → T → Prop
  founded : WellFounded earlier
  possible : ∀ v, a.will v → ∃ d, a.conceived d v
  prior : ∀ v, a.will v → i.idea (i.object v) ≠ v →
    ∀ d, a.conceived d v → ∃ c, earlier c d ∧ a.conceived c (i.idea (a.topic v))

variable (stages : Stages a)

include h law r requiresIdea in
theorem Deliberation.coherent (possible : ∀ v, a.will v → ∃ d, a.conceived d v) : a.Coherent := by
  have start (v) (will : a.will v) :
      ∃ s, a.meaning (a.topic v) s ∧ a.question (a.topic v) s = a.affirms v := by
    obtain ⟨d,live⟩ := possible v will
    have here := requiresIdea v will (.inr d) live
    exact ⟨_,r.fits _ _ here,(r.answers h law (r.includes v will) here _).mp ⟨v,will,rfl,live,rfl⟩⟩
  refine ⟨fun v will => (start v will).imp fun _ x => x.1,?_⟩
  intro v will s fits
  obtain ⟨u,other,right⟩ := start v will
  have study := r.includes v will
  have fixed := (r.route _ study).clear (r.higher _ study)
  exact (fixed s u ((b.viewIff _ _ _).mpr (r.common _ _ _ fits other))).trans right

include stages in
/-- Reciprocal dependence would allow indefinite descent through the
stages of conception if this act were an additional non-idea. -/
theorem Stages.canonical {v} (will : a.will v)
    (same : a.Constitutive v (i.idea (a.topic v))) : i.idea (i.object v) = v := by
  apply Classical.byContradiction
  intro extra
  obtain ⟨d,live⟩ := stages.possible v will
  apply stages.founded.induction (C := fun c => ¬ a.conceived c v) d _ live
  intro c prior here
  obtain ⟨e,lt,idea⟩ := stages.prior v will extra c here
  exact prior e lt (same.2 (.inr e) idea)

/-- Once reciprocal dependence is secured, admitting such an order
for conceivable acts costs exactly that each is an idea. It still
takes a separate argument to identify the object of this idea. -/
theorem stagesIff (possible : ∀ v, a.will v → ∃ d, a.conceived d v)
    (paired : ∀ v, a.will v → a.Constitutive v (i.idea (a.topic v))) :
    Nonempty (Stages a) ↔ ∀ v, a.will v → i.idea (i.object v) = v := by
  constructor
  · rintro ⟨order⟩ v acts
    exact order.canonical acts (paired v acts)
  · intro all
    exact ⟨⟨fun _ _ => False,⟨fun x => .intro x fun _ no => no.elim⟩,possible,
      fun v acts extra => (extra (all v acts)).elim⟩⟩

def Acts.represents (a : Acts i T S) (v x : X) := a.will v ∧ a.topic v = x

include h law r requiresIdea in
/-- II.49. Agreement on the topics of actual verdicts is independent
of token individuation. With exact tests and finite analysis the
idea answers its own question. Identify the remaining premise for
every act to be its idea. The stages argument is kept separately. -/
theorem p49 (located : a.requiresSubject m)
    (possible : ∀ v, a.will v → ∃ d, a.conceived d v) :
    (∀ v, a.will v → ¬ FreeCause t v ∧
      ∀ s, a.meaning (a.topic v) s → a.question (a.topic v) s = a.affirms v) ∧
    (∀ d x, (∃ v, a.will v ∧ a.topic v = x ∧ a.present d v) ↔
      r.studies x ∧ a.present d (i.idea x)) ∧
    (a.tested → FiniteAnalysis f a.subjectIdeas →
      (∀ v, a.will v → a.will (i.idea (a.topic v)) ∧
        a.topic (i.idea (a.topic v)) = a.topic v ∧ a.affirms (i.idea (a.topic v)) = a.affirms v) ∧
      (a.IndividuatesActs ↔ ∀ v, a.will v → v = i.idea (a.topic v))) ∧
    (a.IndividuatesActs →
      (∀ v, a.will v → a.Constitutive v (i.idea (a.topic v))) ∧
      ((∀ v, a.will v → ParallelContent i v (a.topic v)) →
        FiniteAnalysis f (decodedTargets i a.represents) →
        (Nonempty (Stages a) ↔ ∀ v, a.will v → v = i.idea (a.topic v)))) := by
  have coherence := r.coherent h law requiresIdea possible
  have decides := r.decides h law
  refine ⟨fun v will => ⟨(volitionGap m a located will).2 t,coherence.2 v will⟩,?_,?_,?_⟩
  · intro d x
    constructor
    · rintro ⟨v,will,rfl,live⟩
      exact ⟨r.includes v will,requiresIdea v will d live⟩
    · rintro ⟨study,here⟩
      obtain ⟨v,will,topic,live,_⟩ := (r.answers h law study here _).mpr rfl
      exact ⟨v,will,topic,live⟩
  · intro tests analysis
    refine ⟨?_,a.identityCost requiresIdea decides coherence law.separate tests analysis⟩
    intro v will
    obtain ⟨act,same⟩ := a.ideaAnswers requiresIdea decides law.separate tests analysis will
    exact ⟨act,same,a.sameVerdict coherence act will same⟩
  · intro unique
    have dependence := (a.essenceIff requiresIdea coherence unique).mpr decides
    refine ⟨dependence,?_⟩
    intro alignment analysis
    obtain ⟨_,_,agrees⟩ := identityReport i h law.separate a.represents analysis
      (by rintro v _ ⟨will,rfl⟩; exact alignment v will)
    rw [stagesIff possible dependence]
    have decode (v) (will : a.will v) := (agrees v _ ⟨will,rfl⟩).2
    exact ⟨fun all v will => (all v will).symm.trans (congrArg i.idea (decode v will)),
      fun all v will => (congrArg i.idea (decode v will)).trans (all v will).symm⟩

end Ethica.Proofs.II
