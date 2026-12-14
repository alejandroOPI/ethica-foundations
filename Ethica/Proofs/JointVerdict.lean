import Ethica.Proofs.KnowledgeAudit
import Ethica.Proofs.EmbodimentAudit
import Ethica.Proofs.ObserverAudit

namespace Ethica.Proofs.II.JointVerdict
open I PartII JointFoundation PrivationTests

/-- The II.35 measurement, unlike the image, distinguishes the two
answers. A topic is the measured content. The same yes/no question
is asked of both topics. -/
def decode (x : Nat) : Bool := decide (x = 8)

theorem read (s : Bool) : decode (sun.about s true) = s := by
  cases s <;> rfl

/-- Only existing measurement entries count as acts. This chooses a
canonical representative for each answer. It does not prove uniqueness
of representatives from the evidence. -/
def acts : Acts sight Nat Bool where
  will v := ∃ s, v = sun.idea s true
  topic := sight.object
  affirms v := decode (sight.object v)
  conceived x y := Involves F x y
  meaning x s := decode x = s
  question _ := id

theorem topics (s : Bool) : acts.topic (sun.idea s true) = sun.about s true :=
  sight.faithful _

theorem route :
    Provenance sun (· = true) (fun x s => sun.about s true = x) .reason id := by
  refine .relative id id (fun s => ⟨sun.about s true,rfl⟩) ?_ ?_
  · intro x s t l r
    exact (read s).symm.trans ((congrArg decode (l.trans r.symm)).trans (read t))
  intro x s t hit same
  exact (congrFun same ⟨true,rfl⟩).symm.trans hit

/-- The response field is proved against the recorded verdict. Its
settlement in sunVerdict uses the II.40 input graph of this frame.
Each measurement picks out one trial. We assume no noticed doubts.
Both acts occur in the same world. Their samples are not calendar dates. -/
def reasoning : Deliberation acts sun Nat where
  studies x := ∃ s, x = sun.about s true
  includes := by rintro _ ⟨s,rfl⟩; exact ⟨s,topics s⟩
  core _ k := k = true
  domains _ x s := sun.about s true = x
  kind _ := .reason
  route _ _ := route
  higher _ _ := by intro eq; cases eq
  common := by
    intro x s t a b k _
    exact congrArg (fun v => sun.about v k) (a.symm.trans b)
  sample _ := decode
  fits _ _ _ := rfl
  can _ _ := both
  usable _ _ := trivial
  notices _ _ := False
  sound _ _ := False.elim
  response := by
    rintro d _ ⟨s,rfl⟩ here sign
    refine Iff.trans ?_ (KnowledgeAudit.sunVerdict.2 _ _).symm
    constructor
    · rintro ⟨v,_,eq,_,rfl⟩
      exact congrArg decode eq.symm
    intro eq
    exact ⟨_,⟨s,rfl⟩,topics s,here,(congrArg decode (topics s)).trans eq⟩

theorem canonical :
    acts.RequiresIdea ∧ acts.tested ∧ acts.IndividuatesActs := by
  refine ⟨?_,fun v _ => ⟨⟨v,fun _ => Iff.rfl⟩,⟨_,fun _ => Iff.rfl⟩⟩,?_⟩
  · rintro _ ⟨s,rfl⟩
    rw [topics]
    exact fun _ h => h
  rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩ same _
  rw [topics,topics] at same
  exact congrArg sight.idea same

/-- Both signs occur on distinct topics. Numerical identity is already
fixed by our coding. The test is whether that choice is compatible
with deliberation and with the II.48 chain below. -/
theorem decideBoth :
    acts.Coherent ∧ acts.Decides ∧
    (∀ v, acts.will v → v = sight.idea (acts.topic v)) ∧
    ∀ s, ∃ v, acts.will v ∧ acts.topic v = sun.about s true ∧
      F.holds true v ∧ acts.affirms v = s ∧ sun.verdict both id s False s := by
  obtain ⟨yes,tests,unique⟩ := canonical
  obtain ⟨consistent,choice,cost⟩ := KnowledgeAudit.identity reasoning yes tests
    (fun _ _ _ _ => LocalKinds.codedHere (fun _ _ _ _ => rfl))
    (fun _ _ _ xy yx => ordered yx xy)
  exact ⟨consistent,choice,cost.mp unique,fun s =>
    ⟨_,⟨s,rfl⟩,topics s,.inr rfl,(congrArg decode (topics s)).trans (read s),
      (KnowledgeAudit.sunVerdict.2 s s).mpr rfl⟩⟩

/-- An unchanged topic cannot support both answers in a scheme
with one idea for each topic and a fixed sign for each act. -/
theorem imageObstruction (r : ModeIdentity.Reading F) (will : Nat → Prop)
    (topic : Nat → Nat) (sign : Nat → Bool)
    (identity : ∀ v, will v → v = r.idea (topic v)) :
    ¬ ∀ s answer, sun.verdict both id s False answer →
      ∃ v, will v ∧ topic v = sun.about s false ∧ sign v = answer := by
  intro all
  obtain ⟨u,a,eq,l⟩ := all false false ((KnowledgeAudit.sunVerdict.2 _ _).mpr rfl)
  obtain ⟨v,b,eq',h⟩ := all true true ((KnowledgeAudit.sunVerdict.2 _ _).mpr rfl)
  have same : u = v := (identity u a).trans ((congrArg r.idea (eq.trans eq'.symm)).trans
    (identity v b).symm)
  exact Bool.false_ne_true (l.symm.trans ((congrArg sign same).trans h))

/-- The fixed-image problem arises even before numerical identity.
One studied topic cannot admit both readings of the distance question
under the higher-kind and agreement requirements of Deliberation. -/
theorem oneQuestion {T U : Type} {a : Acts sight T Bool}
    (d : Deliberation a sun U) {x : Nat} (study : d.studies x)
    (issue : a.question x = id) : ¬ (a.meaning x false ∧ a.meaning x true) := by
  rintro ⟨l,h⟩
  have same := KnowledgeAudit.agreement d study l h
  rw [issue] at same
  exact Bool.false_ne_true same

/-- Use exactly the observation date of each world. The original
off-diagonal dates need not track world presence. -/
def selected : Scope F Unit :=
  { present := fun x w _ => calendar.present x w w
    direct := calendar.direct
    via := calendar.via }

theorem dates : DatedLaws selected :=
  ⟨fun g a x god hit w _ => laws.absolute g a x god hit w w,
   fun y x link w _ => laws.transmits y x link w w⟩

theorem large {v} (act : acts.will v) : 2 ≤ v := by
  obtain ⟨s,rfl⟩ := act
  cases s <;> decide

theorem placement :
    Situated viewer acts selected ∧ ¬ Situated viewer acts calendar := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro w h
    exact .inr (h.resolve_left (by decide))
  · intro v act w h
    have := large act
    exact .inr (h.resolve_left (by omega))
  · intro v act w _ h
    exact (align (large act) w).mpr ((work.dates v w w).mp h)
  intro all
  have fail := all.dated _ ⟨false,rfl⟩ false true (.inr (.inl rfl))
  exact (by decide : ¬ ((24 : Nat) = 0 ∨ false = true)) fail

theorem supply : OriginOn selected (acts.ancestry selected) := by
  intro x _ mem
  have high : 2 ≤ x := by
    cases mem with
    | act hit => exact large hit
    | prior link _ =>
      have hi := link.2.2.1
      change 2 ≤ _ ∧ _ = _ + 1 at hi
      omega
  have link : Link selected (x+1) x :=
    ⟨by omega,(gap (x := x+1) (by omega)).1,⟨high,rfl⟩,
      .inr ⟨by omega,Nat.lt_succ_self x⟩⟩
  exact .inr ⟨_,link,.prior link mem⟩

open I.Unobserved

/-- II.48 and II.49 apply to the very same acts. Each of the two
judgments has a series, is constrained, and is constitutive of the
idea of its measured topic on the selected dates. -/
theorem joint :
    Ground F ∧ First viewer.toActivity viewer.mind ∧
    ¬ FreeCause Private.trials viewer.mind ∧
    ∀ s, ∃ v, acts.will v ∧ acts.affirms v = s ∧ acts.topic v = sun.about s true ∧
      ConstrainedBy Private.trials v 0 ∧ ¬ FreeCause Private.trials v ∧
      acts.Constitutive v (sight.idea (acts.topic v)) ∧
      ∃ seq : Nat → Nat, seq 0 = v ∧ ∀ n,
        ModeWithGap selected (seq n) ∧ Link selected (seq (n+1)) (seq n) ∧
        ConstrainedBy Private.trials (seq n) (seq (n+1)) := by
  have op := operation production Private.links Private.off Private.causal Private.atRoot
  obtain ⟨g,rt,first,_,bound,all⟩ := p48 foundation op viewer acts selected
    placement.1 dates supply (fun _ _ => .inl (fun _ _ _ => rfl))
  have conclusion := p49 (t := Private.trials) foundation viewer (faithfulBook _) reasoning
    canonical.1 placement.1.subject (KnowledgeAudit.conceivable canonical.2.1)
  rw [rooted.1.2 _ rt.1.1.1] at all
  refine ⟨foundation,first,bound,fun s => ?_⟩
  obtain ⟨v,act,topic,_,answer,_⟩ := decideBoth.2.2.2 s
  obtain ⟨forced,away,seq,start,_,steps⟩ := all v (.act act)
  exact ⟨v,act,answer,topic,forced,away,(conclusion.2.2.2 canonical.2.2).1 _ act,seq,start,steps⟩

/-- In both presentations the recoded measurement has the correct
polarity, while the unchanged image cannot do this. The argument
about the dated series needs a separate bound on the chosen names.
The full Deliberation and Constitutive claims use named ideas. -/
theorem transfer (r : ModeIdentity.Reading F)
    (high : ∀ s, 2 ≤ ModeIdentity.recode r sun s true) (s : Bool) :
    let v := ModeIdentity.recode r sun s true
    v = r.idea (sun.about s true) ∧
    (∀ sign, sun.verdict both id s False sign ↔ decode (r.object v) = sign) ∧
    (∀ w, F.holds w v ↔ ∃ a, history.acts (w,w) v a) ∧
    ¬ FreeCause Private.trials v ∧
    ∃ seq : Nat → Nat, seq 0 = v ∧ ∀ n,
      ModeWithGap calendar (seq n) ∧ Link calendar (seq (n+1)) (seq n) ∧
      ConstrainedBy Private.trials (seq n) (seq (n+1)) := by
  let v := ModeIdentity.recode r sun s true
  have coded : v = r.idea (sun.about s true) := congrArg r.idea (sight.faithful _)
  refine ⟨coded,fun sign => ?_,align (high s),?_,(constraints literal (by decide)).2.2 _ (high s)⟩
  · change sun.verdict both id s False sign ↔ decode (r.object v) = sign
    rw [KnowledgeAudit.sunVerdict.2,coded,r.faithful,read]
  intro free
  have present := ((intrinsicIff false).mp free.1).1 false
  have positive := high s
  exact (by omega : ModeIdentity.recode r sun s true ≠ 0) (present.resolve_right Bool.false_ne_true)

theorem names :
    (∀ s, 2 ≤ ModeIdentity.recode (ModeIdentity.named sight) sun s true) ∧
    (∀ s, 2 ≤ ModeIdentity.recode literal sun s true) := by
  constructor <;> intro s <;> cases s <;> decide

/-- Recovering a polarity from a trial is distinct from recovering
it from the isolated activity of a token. The entry at 9 determines
exactly which of the two acts gives the measured answer. -/
theorem recordIff (s : Bool) {a} (entry : Private.trials.acts s 9 a)
    {v} (act : acts.will v) :
    ((a () ↔ acts.affirms v = true) ↔ v = sun.idea s true) ∧
    (sun.verdict both id s False (acts.affirms v) ↔ v = sun.idea s true) := by
  obtain ⟨t,rfl⟩ := act
  have sign : acts.affirms (sun.idea t true) = t :=
    (congrArg decode (topics t)).trans (read t)
  have bitAt : a () ↔ s = true := by
    change a = bit Private.links Private.off s 9 at entry
    rw [entry]
    exact ⟨And.left,fun yes => ⟨yes,Private.chain⟩⟩
  have same : sun.idea t true = sun.idea s true ↔ s = t := by
    refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
    have readAt (w) : decode (acts.topic (sun.idea w true)) = w :=
      (congrArg decode (topics w)).trans (read w)
    exact (readAt s).symm.trans ((congrArg (fun x => decode (acts.topic x)) eq.symm).trans (readAt t))
  rw [sign,bitAt,same,KnowledgeAudit.sunVerdict.2]
  cases s <;> cases t <;> simp

/-- Both tokens have the same activity at any given trial. Even
with the trial supplied, no uniform decoder of that activity alone
can give the sign of every token. -/
theorem noDecoder (s : Bool) :
    ¬ ∃ readAct : (Unit → Prop) → Bool, ∀ v, acts.will v →
      ∀ a, Private.trials.acts s v a → readAct a = acts.affirms v := by
  have same (w : Bool) : Private.trials.acts s (sun.idea w true) (fun _ => s = true) := by
    change (fun _ : Unit => s = true) = bit Private.links Private.off s (sun.idea w true)
    have big : 15 ≤ sun.idea w true := by cases w <;> decide
    funext u
    apply propext
    refine ⟨fun yes => ⟨yes,fun n => (sun.idea w true + 3*n,u),by simp,fun n =>
      ⟨.inr ⟨?_,?_⟩,id⟩⟩,And.left⟩ <;> simp <;> omega
  rintro ⟨reader,law⟩
  have each (w) : reader (fun _ => s = true) = w :=
    (law _ ⟨w,rfl⟩ _ (same w)).trans ((congrArg decode (topics w)).trans (read w))
  exact Bool.false_ne_true ((each false).symm.trans (each true))

end Ethica.Proofs.II.JointVerdict
