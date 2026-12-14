import Ethica.Proofs.KnowledgeAudit
import Ethica.Proofs.LocalKindsTests
import Ethica.Proofs.JudgmentTests

namespace Ethica.Proofs.II.NoticeReview
open I PartII EncounterJudgment

section Response
open Merchants

/-- On the merchant's actual scaling natures, *any* nonempty test
family separates. Each response records the value on the unit.
An empty family fails on the two published exercises. -/
theorem scalingCost (tests : Option Nat → Prop) :
    (∀ s t, (∀ k, tests k → scales.response (scales.essence (factor s)) k =
      scales.response (scales.essence (factor t)) k) →
      scales.essence (factor s) = scales.essence (factor t)) ↔
      ∃ k, tests k := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro none
    have eq := all exampleCase other (fun k test => (none ⟨k,test⟩).elim)
    exact (by decide : fourth exampleCase ≠ fourth other) (congrFun eq 3)
  rintro ⟨k,test⟩ s t same
  have units := congrArg Prod.fst (same k test)
  change factor s * 1 = factor t * 1 at units
  rw [Nat.mul_one,Nat.mul_one] at units
  exact congrArg scales.essence units

open ResponseProfileTests in
/-- On the existing II.25 panel the one tested response is itself
a recoverable consequence varying over the whole frame, including
inactive states. Two live possibilities where the same bodies
contribute still defeat identification of the whole profile. -/
theorem partialTest :
    let measure := fun s => external.profile s false
    Ground PartKnowledgeTests.frame ∧
    (d.during 0).sees (PartKnowledgeTests.ideas.idea 3) ∧
    PartII.Determines measure (fun s => external.profile s false = 3) ∧
    measure (true,true) ≠ measure (false,false) ∧
    (∀ c, c = false → external.profile (true,true) c = external.profile (true,false) c) ∧
    external.profile (true,true) ≠ external.profile (true,false) ∧
    (∀ v ∈ [(true,true),(true,false)], ∀ c,
      ∃ req, PartKnowledgeTests.account.rule (external.profile v c) req ∧ req 4 ∧ req 2 ∧
        ∀ z, req z → PartKnowledgeTests.account.exerts (external.test v c) z
          (external.profile v c)) := by
  intro measure
  refine ⟨PartKnowledgeTests.ground,externalResult.1,fun _ _ same => congrArg (· = 3) same,by decide,?_,?_,?_⟩
  · rintro _ rfl
    rfl
  · intro same
    exact (by decide : (3 : Nat) ≠ 20) (congrFun same true)
  intro v mem
  have first : v.1 = true := by simp at mem; rcases mem with rfl|rfl <;> rfl
  exact external.possible v (.inr first) (.inr first)

end Response

section Access
open Merchants Tests PrivationTests

/-- For the one-way II.41 inference only the selected stock needs
correct entries. Extra stocks could exclude even the true answer,
so this does not guarantee that an answer survives. -/
theorem oneStock {X A W S K V U : Type} {f : Frame X A W} {i : Ideas f}
    {b : EvidenceBook i S K} {s : S} {stock : K → Prop} {can : (K → Prop) → Prop}
    {target : S → V} {kind : Kind} {domains : U → S → Prop} (h : Ground f)
    (route : LocalKinds.Origin b stock domains s kind target)
    (high : kind ≠ .imagination) (use : can stock)
    (right : ∀ k, stock k → b.correct s k) {answer : V}
    (survives : ¬ b.excluded can (fun t => target t = answer) s) :
    answer = target s := by
  apply Classical.byContradiction
  intro bad
  refine survives ⟨stock,use,fun t matches' eq => bad ?_⟩
  exact eq.symm.trans (route.fixed h high t
    (fun k mem => (right k mem).symm.trans (matches' k mem))).symm

/-- Keeping the entries correct, even at every trial, does not
make the stock of a higher route available. There is a nonempty
usable stock, and the wrong candidate survives every such stock. -/
theorem restricted :
    Ground (world higher) ∧ sheet.Parallel ∧
    LocalKinds.Origin sheet allTerms groups other .reason fourth ∧
    FullAccount.Fit sheet Merchants.alone other ∧
    Merchants.alone readThird ∧ readThird none ∧ ¬ Merchants.alone allTerms ∧
    ¬ sheet.excluded Merchants.alone (fun s => fourth s = 6) other ∧
    fourth other ≠ 6 ∧ sheet.excluded Merchants.together (fun s => fourth s = 6) other := by
  have h := soundWorld higher
  have law := faithfulBook terms
  have fit : FullAccount.Fit sheet Merchants.alone other :=
    FullAccount.coded _ _ _ ((fullAnalysis (f := world higher)).mpr (explains higher))
      (fun _ => rfl)
  refine ⟨h,law,.prior _ demonstration,fit,fun _ eq => eq,rfl,?_,
    roteSix.2.2.2.1.1.2,by decide,?_⟩
  · intro available
    exact (by decide : some false ≠ (none : Option Bool)) (available _ trivial)
  apply Classical.byContradiction
  intro survives
  exact (by decide : fourth other ≠ 6)
    ((LocalKinds.Origin.unrefuted (.prior _ demonstration) h
      (FullAccount.coded _ Merchants.together other
        ((fullAnalysis (f := world higher)).mpr (explains higher)) (fun _ => rfl))
      trivial (by intro eq; cases eq) survives).symm)

/-- At this very case the denial of nine is mistaken exactly
when the visible token prompts it. A predicate selecting another
actual entry of the same sheet cannot prompt this denial. -/
theorem promptCost :
    LocalKinds.Origin sheet readThird groups other .imagination fourth ∧
    ¬ LocalKinds.distinguishesAt sheet Merchants.alone other fourth ∧
    (∀ prompt, sheet.mistaken Merchants.alone prompt none
      (fun t => fourth t ≠ fourth other) other ↔ prompt 12) ∧
    sheet.idea other (some false) = 6 ∧
    ¬ sheet.mistaken Merchants.alone (· = 6) none
      (fun t => fourth t ≠ fourth other) other := by
  have gap := LocalKindsTests.repeated.2.2.2.2
  refine ⟨.prior _ roteSix.1,gap,fun prompt => ⟨fun err => err.1.1,?_⟩,rfl,
    fun err => (by decide : (12 : Nat) ≠ 6) err.1.1⟩
  intro yes
  exact (LocalKinds.vulnerableIff (ofParallel _ _ _ (soundWorld higher)
    (faithfulBook terms)) (prompt := prompt) (image := none) yes).mp gap

end Access

section Tracking
variable {X A W S T H B K D P : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f H B} {l : Mechanism f B K D} {p : Production f}

/-- The whole II.48 conclusion has an exact cost with the laws
and the origin and action assumptions fixed. Only modal status for
the mind and one missing date per volition are required. A tracking
law for every world was one way of obtaining them. -/
theorem regressCost (h : Ground f) (op : Operation p t l) (m : Mind i)
    (a : Acts i T S) (q : Scope f P) (dates : DatedLaws q)
    (origin : OriginOn q (a.ancestry q)) (causes : ∀ x, a.ancestry q x → ActingAt t x) :
    (∃ g, Root f g ∧ First m.toActivity m.mind ∧
      ConstrainedBy t m.mind g ∧ ¬ FreeCause t m.mind ∧
      ∀ v, a.ancestry q v → ConstrainedBy t v g ∧ ¬ FreeCause t v ∧
        ∃ seq : Nat → X, seq 0 = v ∧
          (∀ w b, t.acts w m.mind b → t.event m.mind b = v →
            I.Determines t w (seq 1) m.mind b) ∧
          ∀ n, ModeWithGap q (seq n) ∧ Link q (seq (n+1)) (seq n) ∧
            ConstrainedBy t (seq n) (seq (n+1))) ↔
      ¬ Substance f m.mind ∧ ∀ v, a.will v → ModeWithGap q v := by
  constructor
  · rintro ⟨_,_,_,other,_,all⟩
    refine ⟨fun sub => I.p6 f h.cognition sub other.1 other.2.1,fun v act => ?_⟩
    obtain ⟨_,_,seq,start,_,steps⟩ := all v (.act act)
    exact start ▸ (steps 0).1
  rintro ⟨mind,gaps⟩
  have bounded (v) (past : a.ancestry q v) : ModeWithGap q v := by
    induction past with
    | act will => exact gaps _ will
    | prior edge _ ih =>
      exact ⟨edge.2.1,fun all => ih.2 fun w d =>
        dates.transmits _ _ edge.2.2.1 w d (all w d)⟩
  obtain ⟨_,first,_⟩ := embodiedIdea m h
  obtain ⟨g,r,mental,bound,_⟩ := I.willInHistories (Point := P) h p op
    ((otherConceptIff h.classification _).mpr mind)
  refine ⟨g,r,first,mental,bound,fun v past => ?_⟩
  have gap := bounded v past
  obtain ⟨y,ry,driven,forced,_,routes⟩ :=
    I.willInHistories (Point := P) h p op ((otherConceptIff h.classification _).mpr gap.1)
  rw [r.1.2 y ry.1.1.1] at driven
  obtain ⟨seq,start,steps⟩ := (routes q).1 dates origin causes past gap.2
  refine ⟨driven,forced,seq,start,?_,steps⟩
  intro w b does event
  refine ⟨does,?_⟩
  rw [event,← start]
  exact (steps 0).2.1.2.2.2

/-- Reuse the named II.7 mode condition and the II.48 dependence
of volitions on the subject. A date test then supplies the right
side of the equivalence without a tracking law for the mind. -/
theorem byModes [Nonempty P] (h : Ground f) (m : Mind i) (a : Acts i T S)
    (q : Scope f P) (modal : ∀ x, ¬ Substance f (i.idea x))
    (located : a.requiresSubject m)
    (dated : ∀ v, a.will v → ∀ w d, q.present v w d → f.holds w v) :
    ¬ Substance f m.mind ∧ ∀ v, a.will v → ModeWithGap q v := by
  refine ⟨modal m.subject,fun v will => ?_⟩
  have gap := (volitionGap m a located will).1
  refine ⟨(otherConceptIff h.classification _).mp (otherConceptOfGap h gap),?_⟩
  obtain ⟨w,miss⟩ := gap
  obtain ⟨d⟩ := ‹Nonempty P›
  exact fun all => miss (dated v will w d (all w d))

end Tracking

open VerdictTests in
/-- Exercise this derivation on an actual volition. The subject
condition is checked directly on the acts. -/
theorem activeRegress :
    (choices 0).will 3 ∧ dates.present 3 true () ∧ ¬ FreeCause order.history thinker.mind ∧
    ∃ seq : Nat → Nat, seq 0 = 3 ∧ ∀ n,
      ModeWithGap dates (seq n) ∧ Link dates (seq (n+1)) (seq n) ∧
      ConstrainedBy order.history (seq n) (seq (n+1)) := by
  have modal (x) : ¬ Substance f (ideas.idea x) := by
    intro sub
    have bad := Tests.sole _ sub
    change 3*x+3 = 0 at bad
    omega
  have depends : (choices 0).requiresSubject thinker := by
    rintro v ⟨x,rfl⟩ w here
    exact Or.inr (here.resolve_left (by omega))
  have h := Tests.soundWorld weak
  have limits := byModes h thinker (choices 0) dates modal depends (fun _ _ _ _ => id)
  obtain ⟨_,_,_,_,mind,all⟩ := (regressCost h op thinker (choices 0) dates calendar
    ((choices 0).origins origin) (fun x _ => effective.atActor x)).mpr limits
  obtain ⟨seq,start,_,steps⟩ := (all 3 (.act ⟨0,rfl⟩)).2.2
  exact ⟨⟨0,rfl⟩,.inr rfl,mind,seq,start,steps⟩

section Notice

/-- At a settled question a notice can spoil a true affirmation.
An excluded claim is denied however many notices arrive. -/
theorem noticeCost {X A W K S : Type} {f : Frame X A W} {i : Ideas f}
    {b : EvidenceBook i S K} {s : S} {stock : K → Prop}
    {can : (K → Prop) → Prop} {issue : S → Bool} {notice : Prop}
    (ok : sound b can s) (use : can stock)
    (fixed : Profiles.Settled (b.view stock) issue s) :
    (∀ sign, b.verdict can issue s notice sign ↔ issue s = sign) ↔
      (issue s = true → ¬ notice) := by
  constructor
  · exact fun all yes => ((all true).mpr yes).2
  intro quiet
  by_cases pos : issue s = true
  · exact KnowledgeAudit.verdict ok use fixed (fun seen => (quiet pos seen).elim)
  have neg := Bool.eq_false_iff.mpr pos
  have denied : b.excluded can (fun u => issue u = true) s :=
    (KnowledgeAudit.verdict ok use fixed (notice := False) False.elim false).mpr neg
  intro sign
  cases sign <;> simp [EvidenceBook.verdict,neg,denied]

open VerdictTests
/-- The child's first question is settled. A false notice suppresses
its true answer. On the same record the second question is genuinely
unsettled and an unnoticed ambiguity allows erroneous affirmation. -/
theorem falseAlarm :
    book.Parallel ∧ Provenance book core domains .reason Prod.fst ∧ visible core ∧
    ¬ book.conflict Prod.fst dream core ∧
    book.verdict visible Prod.fst dream False true ∧
    (¬ ∃ sign, book.verdict visible Prod.fst dream True sign) ∧
    book.conflict Prod.snd dream core ∧
    book.verdict visible Prod.snd dream False true ∧
    ¬ horse.reality dream = true := by
  have clear := reason.clear (by intro eq; cases eq)
  have use : visible core := fun _ yes => yes
  have yes := wingedHorse.1 visible use False False.elim
  exact ⟨parallel,reason,use,fun hit => KnowledgeAudit.conflictIff.mp hit (clear dream),
    yes,(book.suspends visible Prod.fst dream True).mpr ⟨trivial,yes.1⟩,
    alternatives,wingedHorse.2.1,Bool.false_ne_true⟩

end Notice
end Ethica.Proofs.II.NoticeReview
