import Ethica.Proofs.CertaintyTests
import Ethica.Proofs.FormTests

namespace Ethica.Proofs.II.PersonalCertainty
open I PartII Form Certainty ReflectiveOrder ConstitutiveAnswer EncounterJudgment

variable {X A W V K B O Act L D T : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {o : Observer i O} {r : CausalAccount f} {body e : X} {q : Scope f T}
  {b : EvidenceBook i W K} {can : (K → Prop) → Prop}
  {stock : K → Prop} {visible : L → Prop}

/-- An individual exercise of this mind at a particular occasion.
The first-order test records its occurrence. The path condition is II.11C for
its occurrence, independently of any specific question it answers. -/
structure Token (o : Observer i O) (t : History f W Act) (l : Mechanism f Act L D)
    (visible : L → Prop) (e : X) : Prop where
  seen : o.sees (i.idea e)
  personal : ∀ v, f.holds v (i.idea e) → f.holds v o.subject
  recorded : ∃ k, expresses t l (i.idea e) k (fun w => f.holds w (i.idea e)) ∧
    covered o l visible (i.idea e) k

private theorem sameDates {v w : W} (h : Ground f)
    (now : f.holds w (i.idea e)) (missing : ¬ f.holds v (i.idea e))
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e)))
    : ∀ u, f.holds u (i.idea e) ↔ f.holds u (i.idea (i.idea e)) := by
  have gap : ModeWithGap q (i.idea e) := by
    obtain ⟨rules⟩ := h.reasons
    exact ⟨fun sub => missing ((I.p7 f h.cognition rules sub ⟨_,now⟩).2 v),
      fun always => missing ((base v).mp (always _ _))⟩
  exact SecondOrder.thoughtDates d gap clock base next

/-- Once the date convention has been fixed, the genuine remaining
obstruction is in the formal order of causes. No variation of
the answer, mechanism, or stock of evidence is presupposed. -/
theorem reflectionCost (h : Ground f)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (personal : ∀ v, f.holds v (i.idea e) → f.holds v o.subject)
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e)))
    (analysis : FiniteAnalysis f (· = i.idea e)) (a : Display o) :
    aware a o.now (i.idea (i.idea e)) ↔ Path f.cause (i.idea o.subject) (i.idea e) := by
  obtain ⟨v,gone⟩ := o.absent
  have missing := mt (personal v) gone
  have now := firstSettlement o seen _ rfl
  have dates := sameDates h now missing d clock base next
  obtain ⟨_,first,_,stands,_,same,_⟩ := p21 o h p ev
  constructor
  · rintro ⟨m,lead,_,_,dep,settled⟩
    have eq := (firstIdea o.toActivity o.a3 o.focus m).mp lead
    subst m
    rw [i.faithful] at dep
    exact ((reflectIff o h seen (o.actual _ first.1) analysis).mp
      ⟨dep,fun u eq => settled u ((a.same 1 _ _).mpr eq)⟩).1
  intro path
  obtain ⟨dep,known⟩ := reflectAlong o h seen (o.actual _ first.1) path
    (fun u _ => (dates u).mp)
  exact ⟨_,first,stands,same,by rw [i.faithful]; exact dep,
    fun u eq => known u ((a.same _ _ _).mp eq)⟩

/-- Only the original thought and the higher thought need alignment
with the common calendar. No gap or even a date for e is required. -/
theorem reflected (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (token : Token o t l visible e)
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e))) :
    Path f.cause (i.idea o.subject) (i.idea e) ∧
    (∀ v, f.holds v (i.idea e) ↔ f.holds v (i.idea (i.idea e))) ∧
    ∀ a : Display o, aware a o.now (i.idea (i.idea e)) := by
  obtain ⟨v,gone⟩ := o.absent
  have missing := mt (token.personal v) gone
  have now := firstSettlement o token.seen _ rfl
  obtain ⟨k,record,cut⟩ := token.recorded
  have path := Certainty.path o h op record cut ⟨v,fun eq => missing (eq.mp now)⟩
  have dates := sameDates h now missing d clock base next
  obtain ⟨_,first,_,stands,_,same,_⟩ := p21 o h p ev
  obtain ⟨dep,known⟩ := reflectAlong o h token.seen (o.actual _ first.1) path
    (fun u _ => (dates u).mp)
  exact ⟨path,dates,fun a => ⟨_,first,stands,same,by rw [i.faithful]; exact dep,
    fun u eq => known u ((a.same _ _ _).mp eq)⟩⟩

/-- Adequacy across a whole family of tests of the act. Select any
public aspect of their JOINT content. Neither the content nor any
one of its components has to be nonconstant. -/
def content (t : History f W Act) (l : Mechanism f Act L D) (e : X)
    (keys : L → Prop) (w : W) (j : {k // keys k}) (z : D) :=
  Readout t l w e j.val z

private theorem readsTest (h : Ground f) (op : Operation p t l)
    (j : L) (z : D) : expresses t l (i.idea e) j
      (fun w => Readout t l w (i.idea e) j z) := by
    obtain ⟨_,_,all⟩ := I.totalOperation h p op
    refine ⟨(· = z),fun w a on => propext ?_⟩
    obtain ⟨_,_,unique⟩ := (all w (i.idea e)).2
    exact ⟨fun ⟨u,active,eq⟩ => (congrArg (fun y => l.test y j)
      ((unique _ on).trans (unique _ active).symm)).trans eq,fun eq => ⟨_,on,eq⟩⟩

theorem fixed (h : Ground f) (op : Operation p t l)
    (access : readable o t l visible) {keys : L → Prop}
    (cut : ∀ k, keys k → covered o l visible (i.idea e) k) :
    Profiles.Settled (o.view (i.idea o.subject)) (content t l (i.idea e) keys) o.now := by
  intro v same
  funext j z
  apply propext
  have link := readsTest (i := i) (e := e) h op j.val z
  exact ((throughFirst o h op link access (cut _ j.property)).2 v same).to_iff

/-- If a personal thought is missing its reflective occurrence,
every covered family of answers has a constant joint profile.
This holds even without the observer's readability premise. -/
theorem collapse (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (personal : ∀ v, f.holds v (i.idea e) → f.holds v o.subject)
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e)))
    (analysis : FiniteAnalysis f (· = i.idea e)) (a : Display o)
    (no : ¬ aware a o.now (i.idea (i.idea e)))
    {keys : L → Prop} (cut : ∀ k, keys k → covered o l visible (i.idea e) k) :
    ∀ u v, content t l (i.idea e) keys u = content t l (i.idea e) keys v := by
  have none := mt (reflectionCost h ev seen personal d clock base next analysis a).mpr no
  have all (u) : content t l (i.idea e) keys o.now = content t l (i.idea e) keys u := by
    funext j z
    have link := readsTest (i := i) (e := e) h op j.val z
    exact Classical.byContradiction fun ne =>
      none (Certainty.path o h op link (cut _ j.property) ⟨u,ne⟩)
  exact fun u v => (all u).symm.trans (all v)

/-- One interpreter for an entire view space. No answer is supplied
by the user. The representative is arbitrary and is chosen BEFORE
interpreting the particular content. -/
noncomputable def sample (o : Observer i O) (s : O) : W := by
  classical
  exact if h : ∃ v, o.view (i.idea o.subject) v = s then Classical.choose h else o.now

theorem representative (o : Observer i O) (w : W) :
    o.view (i.idea o.subject) w =
      o.view (i.idea o.subject) (sample o (o.view (i.idea o.subject) w)) := by
  have yes : ∃ v, o.view (i.idea o.subject) v = o.view (i.idea o.subject) w := ⟨_,rfl⟩
  unfold sample
  rw [dite_eq_left yes]
  exact (Classical.choose_spec yes).symm

/-- The actual reflective occurrence, the undoubted answer, and
the scholium's discrimination for arbitrary rival answers.
The observer need not have a report for every conceivable question. -/
theorem fromToken (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (token : Token o t l visible e)
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e)))
    (access : readable o t l visible) {keys : L → Prop}
    (cut : ∀ k, keys k → covered o l visible (i.idea e) k)
    (fit : FullAccount.Fit b can o.now) (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (read : ({k // keys k} → D → Prop) → V) :
    let target := fun v => read (content t l (i.idea e) keys v)
    let report := target ∘ sample o
    (∀ a : Display o, aware a o.now (i.idea (i.idea e))) ∧
    Certain o e b can report target ∧
    (∀ a : Display o, ∀ n, a.knowsAgain
      (fun v => f.holds v (i.idea (i.idea e)) ∧ grasps o e report target v) n o.now) ∧
    ∀ rival : O → V,
      (¬ b.excluded can (fun v => target v = rival (o.view (i.idea o.subject) o.now)) o.now ↔
        Certain o e b can rival target) := by
  intro target report
  obtain ⟨_,dates,reflect⟩ := reflected h op ev token d clock base next
  have known : Profiles.Settled (o.view (i.idea o.subject)) target o.now :=
    fun v same => congrArg read (fixed h op access cut v same)
  have enough : decisive b can o.now target :=
    ⟨stock,use,fun v eq => known v (readView v eq)⟩
  have ok := FullAccount.consulted b can _ h fit
  have test (rival : O → V) : ¬ b.excluded can
      (fun v => target v = rival (o.view (i.idea o.subject) o.now)) o.now ↔
        Certain o e b can rival target := by
    constructor
    · intro yes
      have correct := answerAt b can _ ok enough yes
      refine ⟨correct,known,enough,?_,?_,?_⟩
      · intro z other
        exact (exclusionAt b can _ ok _).mpr ⟨stock,use,fun v same eq => other
          (correct.trans ((known v (readView v same)).trans eq)).symm⟩
      · rintro ⟨v,same,no⟩
        exact no (correct.trans (known v same))
      intro a n
      apply (a.iterated _ _ _).mpr
      intro v same
      exact ⟨firstSettlement o token.seen _ same,
        (congrArg rival same).symm.trans (correct.trans (known v same)),
        fun u eq => (known v same).symm.trans (known u (same.trans eq))⟩
    rintro sure ⟨ks,canUse,deny⟩
    exact deny o.now (ok ks canUse) sure.correct.symm
  have certain := (test report).mp (by
    rintro ⟨ks,canUse,deny⟩
    exact deny o.now (ok ks canUse) (known _ (representative o o.now)))
  refine ⟨reflect,certain,?_,test⟩
  intro a n
  apply (a.iterated _ _ _).mpr
  intro v same
  have grasp := (a.iterated _ n _).mp (certain.again a n) v same
  exact ⟨(dates v).mp grasp.1,grasp⟩

end Ethica.Proofs.II.PersonalCertainty

namespace Ethica.Proofs.II.PersonalCertainty.Tests
open I PartII Form Certainty ReflectiveOrder ConstitutiveAnswer EncounterJudgment

section
open DurationKnowledgeTests ConstitutiveAnswerTests CertaintyTests

theorem personal : Token observer history mechanism visible 3 := by
  refine ⟨sees,?_,false,?_,selected.1⟩
  · exact fun _ yes => .inr (yes.resolve_left (by decide))
  obtain ⟨decode,ok⟩ := meaning false
  refine ⟨decode,fun w a acted => ?_⟩
  rw [← ok _ _ acted]
  exact propext ⟨fun on => on.resolve_left (by decide),Or.inr⟩

/-- One accessible wire and one genuinely unsettled wire. Every
reading of the former, including the constant ones, works. -/
theorem everyReading {V : Type} (read : ({k // visible k} → Prop → Prop) → V) :
    let truth := fun w => read (content history mechanism 12 visible w)
    (∀ a : Display observer, aware a observer.now 39) ∧
    Certain observer 3 book (alone false) (truth ∘ sample observer) truth ∧
    ¬ Profiles.Settled (observer.view 15) (fun v => question v true) observer.now := by
  have cover : ∀ k, visible k → covered observer mechanism visible 12 k := by
    rintro _ (rfl : _ = false)
    exact selected.1
  have result := fromToken ground operation (evidence _ _) personal dating
    (fun _ => 0) (aligned 12 (by decide)) (aligned 39 (by decide))
    reads cover fit (stock := (· = false)) (fun _ eq => eq) access read
  exact ⟨result.1,result.2.1,selected.2.2⟩

theorem constant :
    Certain observer 3 book (alone false) (fun _ => True) (fun _ => True) ∧
    (∀ a : Display observer, aware a observer.now 39) ∧
    ¬ ∃ v : World, True ≠ (fun _ => True) v :=
  ⟨(everyReading (fun _ => True)).2.1,(everyReading (fun _ => True)).1,
    fun ⟨_,bad⟩ => bad rfl⟩

end

section
open IdeaPartTests CompositeMindTests FormTests

/-- A complete test inventory consisting of a single constant
answer. This mechanism does not encode occurrence of the token. -/
noncomputable def trivialHistory : History world Bool Unit where
  initial := true
  source _ := Classical.choose (root foundation)
  divine _ := (Classical.choose_spec (root foundation)).1.1
  present _ _ := True
  acts _ _ _ := True
  event x _ := x
  precedes _ := world.cause

def trivialTest : Mechanism world Unit Unit Unit where
  test _ _ := ()
  enabled _ _ := True
  uses _ _ := False
  causal _ _ impossible := impossible.elim
  answer _ _ _ _ := ()
  localAnswer _ _ _ _ _ _ := rfl

theorem runs : Operation production trivialHistory trivialTest :=
  ⟨fun _ _ _ => ⟨fun _ => ⟨trivial,fun _ => rfl⟩,fun _ => trivial⟩,
    fun _ _ _ => trivial,fun _ _ _ _ => ⟨(),fun _ => rfl⟩,
    fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => trivial⟩

def dates : Scope world Unit where
  present x w _ := world.holds w x
  direct _ _ := False
  via _ _ := False

def calendar : Dating ideas dates where
  dated z w _ := world.holds w (ideas.object z)
  complete x _ _ := by rw [ideas.faithful]; exact id
  sound _ _ _ := id
  realized := by
    intro x mode w _
    rw [ideas.faithful]
    have ne : x ≠ 0 := fun eq => mode.1 (eq.symm ▸ source)
    change x+10 = 0 ∨ w = true ↔ x = 0 ∨ w = true
    simp [ne]

def evidenceBook : EvidenceBook ideas Bool Unit :=
  ⟨fun w _ => ideas.idea (if w then 3 else 2),fun w _ => if w then 3 else 2⟩

/-- All of II.34's tests, full certainty and the right date for
the higher thought coexist with failure of reflective perception.
Even changing the mechanism cannot give the missing token cut. -/
theorem obstruction :
    (∀ j, covered observer trivialTest (fun _ => True) 13 j) ∧
    Certain observer 3 evidenceBook (fun _ => True) (fun _ => True) (fun _ => True) ∧
    (∀ v, world.holds v 13 ↔ world.holds v 23) ∧
    ¬ aware writing observer.now 23 ∧
    ∀ {Act L D : Type} (t : History world Bool Act) (l : Mechanism world Act L D)
      (visible : L → Prop), Operation production t l → ¬ Token observer t l visible 3 := by
  have cut (j) : covered observer trivialTest (fun _ => True) 13 j :=
    fun _ _ all => False.elim (all 0)
  have ok : FullAccount.Fit evidenceBook (fun _ => True) observer.now :=
    FullAccount.coded _ _ _ (analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)) (fun _ => rfl)
  have known : Certain observer 3 evidenceBook (fun _ => True) (fun _ => True) (fun _ => True) := by
    apply Certainty.fromAnswer observer foundation runs evidence ((seen _).mpr rfl) _ _ ok
      (stock := fun _ => True) trivial _
      (key := ()) (visible := fun _ => True) _ _ (cut ()) _
    · rintro ⟨ks,use,deny⟩
      exact deny observer.now (FullAccount.consulted _ _ _ foundation ok ks use) rfl
    · intro v same
      have eq := same () trivial
      cases v
      · exact (by contradiction)
      rfl
    · exact ⟨fun _ => True,fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ _ _ => Iff.rfl
  have no := noPath.2.2.2.2.1
  refine ⟨cut,known,fun v => by change (13 = 0 ∨ v = true) ↔ (23 = 0 ∨ v = true); simp,no,?_⟩
  intro Act L D t l visible op token
  exact no ((reflected foundation op evidence token calendar
    (fun _ => ()) (fun _ => Iff.rfl) (fun _ => Iff.rfl)).2.2 writing)

end

end Ethica.Proofs.II.PersonalCertainty.Tests
