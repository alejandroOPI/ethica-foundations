import Ethica.Proofs.BodilyJudgment
import Ethica.Proofs.JointEmbodiment
import Ethica.Proofs.UnifiedOrder

namespace Ethica.Proofs.II.IdentitySynthesis
open PartII I I.DatedOrder I.Determination JointFoundation
open PrivationTests (viewer sight sun both)
open BodilyJudgment (series mechanism dates output)
open ConstituentBody ConstitutiveActs

/-- The image of any complete copy on F contains a final segment.
Finite growth would therefore have to draw fresh effects from the
finite complement whenever thought is among the earlier attributes. -/
theorem growthConflict {r : ModeIdentity.Reading F} (copy : SharedSource.Incoming r)
    (p : Production F) (thought : ∀ x, p.express (r.idea x) r.thought) :
    ¬ FiniteGrowth p.express := by
  intro growth
  have has (x : Nat) := p.articulate x 0 rooted.1.1.1 (rooted.2 x).1
  let pick := fun x => Classical.choose (has x)
  let prior := r.thought :: (List.range (r.idea 1)).map pick
  obtain ⟨a,new⟩ : ∃ a, a ∉ prior := by
    have fresh (l : List Nat) : ∃ n, ∀ a ∈ l, a < n := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons x xs ih =>
        obtain ⟨n,bound⟩ := ih
        refine ⟨x+n+1,fun b mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · omega
        have := bound _ tail
        omega
    obtain ⟨n,bound⟩ := fresh prior
    exact ⟨n,fun mem => Nat.lt_irrefl _ (bound n mem)⟩
  obtain ⟨x,_,absent⟩ := (freshIff _).mp growth prior a new
  by_cases small : x < r.idea 1
  · exact absent (pick x) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨x,List.mem_range.mpr small,rfl⟩)) (Classical.choose_spec (has x))
  have eq : r.idea (x - r.idea 1 + 1) = x := by
    rw [(SharedSource.shift copy).2]
    omega
  exact absent r.thought (List.mem_cons_self ..) (eq ▸ thought (x - r.idea 1 + 1))

/-- Least extension retaining every previous expression and giving
every individual the thought aspect of its literal idea. -/
def expresses (x a : Nat) := production.express x a ∨ a = literal.thought

theorem least (other : Nat → Nat → Prop) :
    (∀ x a, expresses x a → other x a) ↔
    (∀ x a, production.express x a → other x a) ∧ ∀ x, other (literal.idea x) literal.thought :=
  ⟨fun all => ⟨fun x a hit => all x a (.inl hit),fun x => all x _ (.inr rfl)⟩,
    fun ⟨keep,think⟩ x a hit => hit.elim (keep x a) fun eq => eq.symm ▸ think x⟩

theorem articulate : Articulate F expresses := by
  exact fun _ _ _ _ => ⟨_,.inr rfl⟩

def shared : Production F :=
  ⟨expresses,articulate,(SourceExpressions.efficacyIff rooted bilateral articulate).mpr (.inl rfl)⟩

def book := SourceExpressions.direct shared rooted (fun _ _ _ => .inl (.inl rfl))

/-- The witnesses for infinitely many ways can avoid thought.
Full finite growth is strictly stronger than the I.16 conclusion. -/
theorem abundance :
    Plenitude shared.express (F.has 0) ∧ ¬ FiniteGrowth shared.express := by
  refine ⟨⟨fun x => ⟨_,.inl rfl,.inr rfl⟩,?_⟩,growthConflict
    (SharedSource.incoming (SharedSource.literalLaw _) BodilyJudgment.effective)
    shared (fun _ => .inr rfl)⟩
  have label (n : Nat) : sight.aspect (3*n+1) = n+1 := by
    change V.channel (3*n+1) = n+1
    unfold V.channel
    split <;> omega
  refine ⟨fun i => i+1,fun i => 3*i+1,fun i j eq => by dsimp at eq; omega,
    fun i j eq => by dsimp at eq; omega,fun i => ⟨.inl rfl,.inl (.inr (label i))⟩,?_⟩
  intro i j lt
  rintro ((zero|eq)|bad)
  · change 3*j+1 = 0 at zero
    omega
  · have same : j+1 = i+1 := (label j).symm.trans eq
    omega
  exact Nat.succ_ne_zero _ bad

theorem productionOrder :
    (∀ x, F.cause 0 x ∧ book.makes 0 x) ∧
    (∀ w v, ProductionOrder series w = ProductionOrder series v) ∧
    ∀ x, ∃ a, ∀ w, ∃ u, Directs series mechanism book.makes (w,u) 0 x a := by
  obtain ⟨g,rt,made⟩ := I.p25 foundation shared book.constitution book.unique
    book.makes book.transfer book.compose book.rules book.actual book.productive book.coverage
  have complete : Complete shared dates := fun _ _ _ _ _ => ⟨true,.inr rfl⟩
  obtain ⟨s,sr,_,all,same,_⟩ := I.p33 foundation shared book BodilyJudgment.work complete
    (coverOfGrounded BodilyJudgment.stop)
  rw [rooted.1.2 _ sr.1.1.1] at all
  refine ⟨rooted.1.2 _ rt.1.1.1 ▸ made,same,fun x => ?_⟩
  obtain ⟨a,yes⟩ := (all x).2
  exact ⟨a,fun w => (yes w).1⟩

/-- Realized name and object coincide in duration at each modal
level. The source has no gap and the realization test omits it. -/
def dating : Dating sight dates where
  dated y w t := dates.present (sight.object y) w t
  sound _ _ _ := id
  complete := by intro x w t; rw [sight.faithful]; exact id
  realized := by
    intro x gap w t
    have ne : x ≠ 0 := fun eq => gap.1 (eq.symm ▸ rooted.1.1.1)
    rw [sight.faithful]
    change ((3*x+3 = 0 ∨ t = true) ↔ (x = 0 ∨ t = true))
    simp [ne]

def clock : Clock sight dates viewer.act where
  dates := dating
  time := id
  objects _ _ _ := Iff.rfl
  entries := by
    intro x yes w
    change 3*x+3 = 15 at yes
    exact (dating.realized x (BodilyJudgment.gap _ (by omega)) w w).mpr
  sources _ sub _ := .inl (Tests.sole _ sub)

theorem life : Life shared clock true viewer.subject where
  live := .inr rfl
  away := viewer.transient
  thinks := by
    intro w
    constructor
    · intro present
      exact ⟨15,rfl,.inr (present.resolve_left (by decide))⟩
    rintro ⟨y,yes,here⟩
    change y = 15 at yes
    subst y
    exact .inr (here.resolve_left (by decide))
  mental := fun _ _ => .inr rfl
  dep := by rintro _ rfl ne; exact (ne rfl).elim
  small := ⟨true,.inr rfl,[15],fun _ eq _ => List.mem_singleton.mpr eq⟩
  reduce := by
    intro u v hu hv
    have l := hu.resolve_left (by decide)
    have r := hv.resolve_left (by decide)
    subst u v
    exact ⟨true,.inr rfl,fun _ _ ok => ⟨ok,ok⟩⟩

theorem body :
    (∀ x, Object clock viewer.subject x ↔ x = viewer.body) ∧
    (∀ x, Essential F F.holds viewer.subject (EmbodimentAudit.carried literal sight viewer.act)
      (literal.idea x) ↔ x = viewer.body) := by
  have only (x) : Object clock viewer.subject x ↔ x = viewer.body := by
    rw [EmbodimentAudit.objectIff clock life.away life.thinks]
    constructor
    · rintro ⟨act,_⟩
      change 3*x+3 = 15 at act
      change x = 4
      omega
    rintro rfl
    exact ⟨rfl,fun _ live => .inr (live.resolve_left (by decide))⟩
  exact ⟨only,fun x => (EmbodimentAudit.transfer literal clock life.away life.thinks
    (fun _ _ _ => Iff.rfl) x).trans (only x)⟩

/-- Unlike the original rule, the common availability check really
does require both contributors and the input to the idea of 2. -/
theorem sensation :
    Sensation clock mechanism viewer.subject viewer.body ∧
    InTheObject.Happens dates mechanism true true viewer.body 2 ∧
    InTheObject.Happens dates mechanism true true 5 2 := by
  have actor := BodilyJudgment.effective 4 2 (.inr ⟨by decide,show 2 < 4 by decide⟩)
  have ext := BodilyJudgment.effective 5 2 (.inr ⟨by decide,show 2 < 5 by decide⟩)
  have idea := BodilyJudgment.effective 15 9 (.inr ⟨by decide,show 9 < 15 by decide⟩)
  exact ⟨fun _ living => ⟨2,15,rfl,⟨.inr (living.resolve_left (by decide)),idea⟩,actor⟩,
    ⟨.inr rfl,actor⟩,⟨.inr rfl,ext⟩⟩

/-- Read the entire production at its common living date. This
retains exactly the old acts and the actor as its event label. -/
def living : History F Bool BodilyJudgment.Act where
  initial := true
  source w := series.source (w,true)
  divine w := series.divine (w,true)
  present w := series.present (w,true)
  acts w := series.acts (w,true)
  event := series.event
  precedes w := series.precedes (w,true)

theorem constraints (x : Nat) (pos : x ≠ 0) :
    ConstrainedBy living x 0 ∧ ¬ FreeCause series x ∧
    ∃ seq : Nat → Nat, seq 0 = x ∧ Function.Injective seq ∧
      ∀ n, ModeWithGap dates (seq n) ∧ Link dates (seq (n+1)) (seq n) ∧
        ConstrainedBy living (seq n) (seq (n+1)) := by
  have each (a b : Nat) (ne : b ≠ a) (edge : F.cause b a) : ConstrainedBy living a b :=
    ⟨ne,edge,fun _ => ⟨.inr rfl,_,⟨⟨.inr rfl,rfl⟩,edge⟩,fun _ hit => hit.2⟩⟩
  obtain ⟨seq,start,inj,_,all⟩ := BodilyJudgment.predecessors x pos true
  refine ⟨each _ _ (Ne.symm pos) (.inl rfl),fun own =>
    extrinsic foundation.cognition (.inl rfl) (Ne.symm pos) ((intrinsicIff false).mp own.1),
    seq,start,inj,fun n => ?_⟩
  obtain ⟨gap,link,_⟩ := all n
  exact ⟨gap,link,each _ _ link.1 link.2.2.2⟩

/-- World presence is knowable from a real exercise on the
diagonal. As in the old case, this does not distinguish co-present
subjects. -/
theorem recognizes :
    let view := fun w => ∃ a, series.acts (w,w) 2 a
    SelfAccess.knowsSelf sight viewer.body view true ∧
    ∀ x, x ≠ 0 → Knows (fun s t => view s = view t) (fun w => F.holds w x) true := by
  intro view
  have any (x : Nat) : Knows (fun s t => view s = view t) (fun w => F.holds w x) true := by
    intro w eq
    have here : view w := eq.mp ⟨_,.inr rfl,rfl⟩
    exact .inr (((BodilyJudgment.work.dates _ _ _).mpr here).resolve_left (by decide))
  exact ⟨any _,fun x _ => any x⟩

/-- An observed answer is the actual report at the body. Index the
question by a trial of the evidence book, not a date of the history. -/
def observe (x : Nat) (s : Bool) : Prop := (output true x).report (sun.about s true)

theorem measured (s : Bool) : observe viewer.body s ↔ s = true := by
  have hit : living.acts true viewer.body (output true viewer.body) := ⟨.inr rfl,rfl⟩
  have edge : F.cause (sight.idea (sun.about s true)) viewer.body :=
    .inr ⟨by decide,show viewer.body < sight.idea (sun.about s true) by cases s <;> decide⟩
  exact (BodilyJudgment.comparison _ _ true hit edge).trans (by cases s <;> decide)

/-- II.43 on the literal reading. Every trial left open at any
reflective depth gives the right answer. The image test alone
cannot distinguish the trials. -/
theorem certainty (s : Bool) (n : Nat) :
    let y := Nat.rec viewer.body (fun _ y => literal.idea y) n
    (∀ t, observe y s = observe y t → (observe viewer.body t ↔ t = true)) ∧
    Profiles.Settled (observe viewer.body) id s ∧
    ¬ Profiles.Settled (fun t => sun.about t false) id s := by
  have fixed : Profiles.Settled (observe viewer.body) id s := by
    intro t eq
    have same := (measured s).symm.trans (eq.to_iff.trans (measured t))
    cases s <;> cases t <;> simp_all
  have sure := (Certainty.fixedReflection literal (x := viewer.body) rfl observe
    id (fun t => t = true) n s).mpr ⟨propext (measured s),fun t eq => by rw [show s = t from fixed t eq]⟩
  refine ⟨fun t same => (sure t same).to_iff,fixed,fun clear => ?_⟩
  have eq : s = !s := clear (!s) rfl
  cases s <;> contradiction

/-- Use II.34's local coding route and the measurement just proved,
without borrowing the earlier propagation law. The realized topic
answers the same question as its named representative. -/
theorem answerAt (s sign : Bool) :
    let x := sun.about s true
    (sun.verdict both id s False sign ↔ ((output true x).reply ↔ sign = true)) ∧
    (sun.verdict both id s False sign ↔
      ∃ v, JointVerdict.acts.will v ∧ JointVerdict.acts.topic v = x ∧
        F.holds true v ∧ JointVerdict.acts.affirms v = sign) := by
  intro x
  have clear := (certainty s 0).2.1
  have measuredStock : Profiles.Settled (sun.view (· = true)) id s := by
    intro t same
    exact clear t (congrArg (output true viewer.body).report (congrFun same ⟨true,rfl⟩))
  have certain : sun.verdict both id s False sign ↔ s = sign :=
    KnowledgeAudit.verdict (LocalKinds.codedHere (fun _ _ _ _ => rfl)) trivial
      measuredStock False.elim sign
  have hit : series.acts (true,true) x (output true x) := ⟨.inr rfl,rfl⟩
  have actual := BodilyJudgment.polarity (show 0 < x by cases s <;> decide) hit
  rw [certain,actual]
  refine ⟨by cases s <;> cases sign <;> decide,?_⟩
  constructor
  · rintro rfl
    exact ⟨_,⟨_,rfl⟩,JointVerdict.topics _,.inr rfl,
      (congrArg JointVerdict.decode (JointVerdict.topics _)).trans (JointVerdict.read _)⟩
  rintro ⟨v,_,eq,_,rfl⟩
  exact (JointVerdict.read s).symm.trans (congrArg JointVerdict.decode eq.symm)

/-- Rebuild the response field from the report in this history.
The topic and its canonical representative still determine the sample.
No response is imported from the earlier copying trials. -/
def deliberation : Deliberation JointVerdict.acts sun Nat where
  studies x := ∃ s, x = sun.about s true
  includes := by rintro _ ⟨s,rfl⟩; exact ⟨s,JointVerdict.topics s⟩
  core _ k := k = true
  domains _ x s := sun.about s true = x
  kind _ := .reason
  route _ _ := JointVerdict.route
  higher _ _ := by intro eq; cases eq
  common := by
    intro x s t a b k _
    exact congrArg (fun v => sun.about v k) (a.symm.trans b)
  sample _ := JointVerdict.decode
  fits _ _ _ := rfl
  can _ _ := both
  usable _ _ := trivial
  notices _ _ := False
  sound _ _ := False.elim
  response := by
    rintro d _ ⟨s,rfl⟩ here sign
    rw [JointVerdict.read]
    refine Iff.trans ?_ (answerAt s sign).2.symm
    constructor
    · rintro ⟨v,act,topic,_,reply⟩
      exact ⟨v,act,topic,.inr rfl,reply⟩
    rintro ⟨v,act,topic,_,reply⟩
    have same : v = sight.idea (sun.about s true) := by
      obtain ⟨t,rfl⟩ := act
      rw [JointVerdict.topics] at topic
      exact congrArg sight.idea topic
    exact ⟨v,act,topic,same.symm ▸ here,reply⟩

/-- The production law fixes the very name read at each comparison.
Numerical identity of the named acts is still a coding choice.
What is checked is the agreement between the causally supplied
name, the body's report, assent, and the represented act. -/
theorem judgment (s : Bool) :
    let x := sun.about s true
    ∃ v a b, JointVerdict.acts.will v ∧ JointVerdict.acts.topic v = x ∧
      living.acts true v a ∧ living.acts true viewer.body b ∧
      (b.report x ↔ a.name = sight.idea 8) ∧
      (b.report x ↔ JointVerdict.acts.affirms v = true) ∧
      (b.report x ↔ (output true x).reply) ∧
      sun.verdict both id s False (JointVerdict.acts.affirms v) ∧
      JointVerdict.acts.Constitutive v (sight.idea x) ∧
      ConstrainedBy living v 0 ∧ ¬ FreeCause series v := by
  intro x
  let v := sun.idea s true
  have act : JointVerdict.acts.will v := ⟨s,rfl⟩
  have topic : JointVerdict.acts.topic v = x := JointVerdict.topics s
  have sign : JointVerdict.acts.affirms v = s :=
    (congrArg JointVerdict.decode topic).trans (JointVerdict.read s)
  have known : sun.verdict both id s False (JointVerdict.acts.affirms v) :=
    (answerAt _ _).2.mpr ⟨v,act,topic,.inr rfl,rfl⟩
  have stable := constraints v (by cases s <;> decide)
  have holder : JointVerdict.acts.requiresSubject viewer := by
    intro y yes w here
    have high := JointVerdict.large yes
    exact .inr (here.resolve_left (by omega))
  have p := II.p49 (t := series) foundation viewer (PrivationTests.faithfulBook _) deliberation
    JointVerdict.canonical.1 holder (KnowledgeAudit.conceivable JointVerdict.canonical.2.1)
  have pair := (p.2.2.2 JointVerdict.canonical.2.2).1 v act
  rw [topic] at pair
  have report : (output true viewer.body).report x ↔ JointVerdict.acts.affirms v = true :=
    (measured s).trans (by rw [sign])
  refine ⟨v,output true v,output true viewer.body,act,topic,⟨.inr rfl,rfl⟩,⟨.inr rfl,rfl⟩,
    (measured s).trans ?_,report,report.trans ((answerAt _ _).1.mp known).symm,
    known,pair,stable.1,stable.2.1⟩
  cases s <;> decide

/-- The very act and report witnessing the judgment are among the
effects directed under I.26 in every world. No second response law
or prior propagation history occurs in this test. -/
theorem directed (s : Bool) :
    let x := sun.about s true
    ∃ v a b, JointVerdict.acts.will v ∧ JointVerdict.acts.topic v = x ∧
      (∀ w, Directs series mechanism book.makes (w,true) 0 v a ∧
        Directs series mechanism book.makes (w,true) 0 viewer.body b) ∧
      (b.report x ↔ a.name = sight.idea 8) ∧
      (b.report x ↔ JointVerdict.acts.affirms v = true) ∧
      (b.report x ↔ (output true x).reply) ∧
      sun.verdict both id s False (JointVerdict.acts.affirms v) ∧
      JointVerdict.acts.Constitutive v (sight.idea x) ∧ ¬ FreeCause series v := by
  obtain ⟨g,r,all⟩ := I.p26 foundation shared book BodilyJudgment.law BodilyJudgment.work.supply
  rw [rooted.1.2 _ r.1.1.1] at all
  have each (y : Nat) (a : BodilyJudgment.Act) (atDay : living.acts true y a) (w : Bool) :
      Directs series mechanism book.makes (w,true) 0 y a := (all _ _ _).1.mp atDay
  obtain ⟨v,a,b,act,topic,ha,hb,report,sign,reply,verdict,pair,_,free⟩ := judgment s
  exact ⟨v,a,b,act,topic,fun w => ⟨each _ _ ha w,each _ _ hb w⟩,
    report,sign,reply,verdict,pair,free⟩

/-- The report comparison itself changes on deleting the affirmative
measurement. This test uses the live input table before deletion.
The deleted table cannot occur under the same positive supply law. -/
theorem lostReport :
    let v := sight.idea 8
    let u := BodilyJudgment.remove v
    BodilyJudgment.report viewer.body 8 BodilyJudgment.live ∧
    ¬ BodilyJudgment.report viewer.body 8 u ∧
    ¬ ∃ i, Readout series mechanism i = u := by
  intro v u
  have causal : F.cause v viewer.body := .inr ⟨by decide,show 4 < 27 by decide⟩
  have yes : BodilyJudgment.report viewer.body 8 BodilyJudgment.live :=
    ⟨causal,(BodilyJudgment.actual _ _ _ _).mpr ⟨.inr rfl,rfl⟩⟩
  refine ⟨yes,fun h => h.2.1 rfl,?_⟩
  rintro ⟨i,eq⟩
  have other : u 24 .name (.inl 24) :=
    ⟨fun hit => (by decide : (24 : Nat) ≠ 27) (congrArg Prod.fst hit),
      (BodilyJudgment.actual _ _ _ _).mpr ⟨.inr rfl,rfl⟩⟩
  rw [← eq] at other
  have day := ((BodilyJudgment.actual _ _ _ _).mp other).1.resolve_left (by decide)
  have seen : Readout series mechanism i v .name (.inl v) :=
    (BodilyJudgment.actual _ _ _ _).mpr ⟨.inr day,rfl⟩
  rw [eq] at seen
  exact seen.1 rfl

/-- An actor's event is its name. Thus the order of consequences
is precisely the old, transitive causal relation. This convention
does not say that each actor causes its own event. -/
theorem order (w : Bool) (x y : Nat) :
    ProductionOrder series w x y ↔ F.cause x y := by
  constructor
  · intro path
    induction path with
    | step _ edge => exact edge
    | @join a b c _ _ ab bc =>
      change a = 0 ∨ (b ≠ 0 ∧ b < a) at ab
      change b = 0 ∨ (c ≠ 0 ∧ c < b) at bc
      change a = 0 ∨ (c ≠ 0 ∧ c < a)
      omega
  intro edge
  exact .step ⟨true,.inr rfl,rfl⟩ edge

/-- The body's report and the reply have common upstream evidence.
No path in this order lets body 4 cause either measured topic. -/
theorem direction (w s : Bool) :
    let x := sun.about s true
    ProductionOrder series w (sight.idea x) viewer.body ∧
    ProductionOrder series w (sight.idea x) viewer.mind ∧
    ProductionOrder series w viewer.mind x ∧
    ¬ ProductionOrder series w viewer.body x := by
  intro x
  simp only [order]
  change (_ ∧ _ ∧ _ ∧ ¬ ((4 : Nat) = 0 ∨ (x ≠ 0 ∧ x < 4)))
  refine ⟨.inr ⟨by decide,show 4 < sight.idea x by cases s <;> decide⟩,
    .inr ⟨by decide,show 15 < sight.idea x by cases s <;> decide⟩,
    .inr ⟨by cases s <;> decide,show x < 15 by cases s <;> decide⟩,by cases s <;> decide⟩

/-- II.44's unrestricted operation would have to answer even
when every supplier is absent. At 1 this makes the two name tests
incompatible. The living slice has fixed answers to each fixed
question, hence cannot read the varying trial index at one key. -/
theorem totality :
    (∀ {T : Type} (t : History F T BodilyJudgment.Act), ¬ Operation shared t mechanism) ∧
    (∀ x k, ¬ ConstitutiveAnswer.expresses living mechanism x k (@id Bool)) := by
  constructor
  · intro T t op
    obtain ⟨a,fit⟩ := op.represent 0 1 trivial (fun _ _ _ => False)
    have ready := ((BodilyJudgment.fit _ _ a).mp fit).1
    obtain ⟨_,bad⟩ := (ready.resolve_left Nat.one_ne_zero) 0 (.inl rfl)
    exact bad
  intro x k read
  obtain ⟨meaning,all⟩ := read
  have each (w : Bool) : living.acts w x (output true x) := ⟨.inr rfl,rfl⟩
  exact Bool.false_ne_true ((all false _ (each false)).trans (all true _ (each true)).symm)

open EssentialKnowledge
/-- II.45–47 read as possession of the source profile. The
measurement and the reply give the same profile without having
to identify the source as the object of the perception. -/
theorem source (r : ModeIdentity.Reading F) (s : Bool) :
    let x := sun.about s true
    (∀ z a, profile sight (sight.idea x) z a ↔ z = 0 ∧ F.has 0 a) ∧
    recover (A := Nat) (sourceGraph r (r.idea x)) =
      (fun z a => ∃ u, (∃ y, viewer.sees y ∧ u = r.idea (sight.object y)) ∧
        sourceProfile r u z a) ∧
    ¬ ∃ y, viewer.sees y ∧ r.idea 0 = r.idea (sight.object y) := by
  intro x
  obtain ⟨g,rt,_,_,_,basic,_⟩ := II.p46 foundation shared sight
  rw [rooted.1.2 g rt.1.1.1] at basic
  have seen := JointFoundation.implicitOnly r
  refine ⟨basic _ ,?_,seen.2⟩
  apply (UniversalKnowledge.possessionIff r rooted (sourceFor foundation shared r rooted) _ _).mpr
  exact ⟨_,_,(perceptionReport viewer foundation 2 rfl).1,rfl⟩

end Ethica.Proofs.II.IdentitySynthesis
