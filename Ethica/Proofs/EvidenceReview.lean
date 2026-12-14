import Ethica.Proofs.KnowledgeAudit
import Ethica.Proofs.CommonBearersTests
import Ethica.Proofs.SharedKnowledgeTests
import Ethica.Proofs.NecessityOfReasonTests
import Ethica.Proofs.PositiveContentTests

namespace Ethica.Proofs.II.EvidenceReview
open I PartII EncounterJudgment

section Assignment
open PrivationTests Tests Referral

/-- II.32. Propose 2 for a token whose object is 1. The error survives
forward coverage, individual separation, and full finite analysis.
On the very same token the decoded assignment succeeds. -/
theorem independentAssignment :
    Ground (world higher) ∧ DistinctPasts (world higher) ∧
    FiniteAnalysis (world higher) (fun _ => True) ∧
    sight.aspect 6 = sight.thought ∧ Referral.Covers sight 6 2 ∧
    ParallelContent sight 6 1 ∧ ¬ ParallelContent sight 6 2 := by
  obtain ⟨h,sep,_,thought,cover,_,_,bad,_⟩ := ReferralTests.onlyForward
  refine ⟨h,sep,ReferralTests.analysis,thought,cover,?_,mt agreementIff.mpr bad⟩
  exact decodedPast sight h ReferralTests.analysis 6 trivial

/-- If pasts separate individuals an empty panel of direct effects
already suffices once every consulted entry decodes correctly. -/
theorem fitIff {X A W K S : Type} {f : Frame X A W} {i : Ideas f}
    (h : Ground f) (sep : DistinctPasts f)
    (analysis : FiniteAnalysis f (fun _ => True)) (b : EvidenceBook i S K)
    (can : (K → Prop) → Prop) (s : S) :
    FullAccount.Fit b can s ↔ sound b can s := by
  refine ⟨FullAccount.consulted b can s h,fun ok => ⟨analysis,?_⟩⟩
  intro stock use k mem
  have eq : i.object (b.idea s k) = b.about s k := ok stock use k mem
  have agree : Agreement i (b.idea s k) (b.about s k) := by
    rw [← eq]
    exact agreementIff.mpr (decodedPast i h analysis _ trivial)
  obtain ⟨covers,least⟩ := (minimalIff h analysis trivial).mpr agree
  exact .inr ⟨covers,least,fun _ => False,fun _ bad => bad.elim,fun _ bad => bad.elim,
    (FullAccount.emptyPanel _).mpr fun z same => sep z _ fun u => (congrFun same u).to_iff⟩

/-- Keep the very same image and measurement tokens. Reverse only
the external assignment of far and near in the independent table. -/
def reversed : EvidenceBook sight Bool Bool :=
  { sun with about := fun s => sun.about (!s) }

theorem wrongEntry :
    (∀ s k, reversed.idea s k = sun.idea s k) ∧
    FullAccount.Fit reversed unaided false ∧
    FullAccount.Fit sun both false ∧
    ¬ FullAccount.Fit reversed both false ∧
    reversed.excluded both (· = false) false := by
  have eq := fitIff (soundWorld higher) noTwins ReferralTests.analysis reversed
  have bad : ¬ sound reversed both false := fun ok =>
    (by decide : (7 : Nat) ≠ 8) (ok (· = true) trivial true rfl)
  refine ⟨fun _ _ => rfl,(eq _ _).mpr ?_,FullAccount.coded sun both false
    ReferralTests.analysis (fun _ => rfl),mt (eq _ _).mp bad,
    Classical.byContradiction (fun survives => bad (KnowledgeAudit.soundIff.mpr survives))⟩
  intro stock use k mem
  rw [use k mem]
  exact sight.faithful 2

end Assignment

section Access
open ConstitutiveAnswer ConstitutiveAnswerTests DurationKnowledgeTests

/-- Keep the history, a real infinite path, the test, its coverage,
and the correctness of every entry. Withhold access to the first
column alone. Even the incorrect candidate now survives. -/
theorem inaccessible :
    Ground frame ∧ Operation powers history mechanism ∧
    FullAccount.Fit book (alone true) observer.now ∧
    expresses history mechanism (ideas.idea 3) false target ∧
    readable observer history mechanism visible ∧
    covered observer mechanism visible (ideas.idea 3) false ∧
    (∃ c : Nat → Nat × Bool, c 0 = (12,false) ∧
      ∀ n, mechanism.uses (c (n+1)) (c n)) ∧
    (∃ stock, alone true stock ∧ stock true) ∧
    ¬ (∃ stock, alone true stock ∧ ∀ v, book.agrees observer.now v stock →
      observer.view 15 observer.now = observer.view 15 v) ∧
    ¬ book.excluded (alone true) (fun v => target v = False) observer.now ∧
    target observer.now := by
  obtain ⟨c,start,chain,_⟩ := path false
  have same (stock) (use : alone true stock) : book.agrees observer.now (false,0) stock := by
    intro k mem
    rw [use k mem]
    rfl
  have correct : FullAccount.Fit book (alone true) observer.now :=
    FullAccount.coded book _ _ fit.analysis (fun _ => rfl)
  refine ⟨ground,operation,correct,NecessityOfReasonTests.expressed,reads,selected.1,
    ⟨c,start,chain⟩,⟨(· = true),fun _ eq => eq,rfl⟩,?_,?_,rfl⟩
  · rintro ⟨stock,use,recovers⟩
    exact Bool.false_ne_true (congrArg Prod.fst (recovers _ (same stock use))).symm
  intro denied
  obtain ⟨stock,use,no⟩ := (exclusionAt book _ _
    (FullAccount.consulted book _ _ ground correct) _).mp denied
  exact no (false,0) (same stock use) (eq_false Bool.false_ne_true)

/-- Restore the first column. Agreement now recovers the view and
settles the issue, yet it excludes a false proposed answer. -/
theorem wrongCandidate :
    FullAccount.Fit book (alone false) observer.now ∧
    (∃ stock, alone false stock ∧ ∀ v, book.agrees observer.now v stock →
      observer.view 15 observer.now = observer.view 15 v) ∧
    decisive book (alone false) observer.now target ∧
    (∀ a, ¬ book.excluded (alone false) (fun v => target v = a) observer.now ↔
      a = True) ∧ book.excluded (alone false) (fun v => target v = False) observer.now := by
  obtain ⟨_,_,decision,_,only⟩ := integrated
  have yes : ¬ book.excluded (alone false) (fun v => target v = True) observer.now := by
    rintro ⟨stock,use,no⟩
    exact no _ (FullAccount.consulted book _ _ ground fit stock use) (eq_true rfl)
  refine ⟨fit,⟨(· = false),fun _ eq => eq,?_⟩,decision,
    fun a => ⟨only a,fun eq => eq.symm ▸ yes⟩,Classical.byContradiction
      (fun accept => (only False accept).mpr trivial)⟩
  intro v agree
  have entry := agree false rfl
  change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at entry
  split at entry
  · rename_i valid
    exact Prod.ext valid.1.symm rfl
  contradiction

end Access

section Persistence
open ConstitutiveActs ConstitutiveActsTests HumanEssence

/-- At a specified initial act, joint reduction can be replaced by
a common token between now and each living state. The latter is also
necessary. It imposes no closure on the space of possible states. -/
theorem overlapIff {X A W : Type} {f : Frame X A W} {m : W → X → Prop}
    {person y : X} {now : W} {part : X → Prop}
    (think : Thinking f m person part) (first : Initial m part now y) :
    Essential f m person part y ↔
      ∀ v, f.holds v person → ∃ z, part z ∧ m now z ∧ m v z := by
  refine ⟨fun fixed v live => ⟨y,first.1.1,first.1.2,(fixed.2 v).mpr live⟩,
    fun overlap => ⟨first.1.1,fun w => ⟨fun hit => (think w).mpr ⟨_,first.1.1,hit⟩,?_⟩⟩⟩
  intro live
  obtain ⟨z,mem,here,there⟩ := overlap w live
  rcases first.2 z ⟨mem,here⟩ with eq | order
  · exact eq.symm ▸ there
  exact order.1 w there

/-- Either restriction of the stock is compatible with the original dating. -/
theorem registers (part : Nat → Prop) :
    ∃ c : Clock (ideas true) (schedule true) part, c.occurs = (model true).holds :=
  ⟨{ time := (clock true).time
     dates := (clock true).dates
     objects := fun _ _ _ => Iff.rfl
     entries := by intro x _ w; simp [ideas,schedule,occurs,clock]
     sources := (clock true).sources },rfl⟩

/-- The actual initial act is 16 on the first date. Its disappearance
defeats persistence despite thinking, a finite state and dependence.
Conversely a singleton stock containing just 16 admits reduction at
the second date while failing the life-to-thinking direction. -/
theorem alternatingActs :
    Ground (model true) ∧ Thinking (model true) (model true).holds 2 changes ∧
    Dependence (ideas true) (model true).holds changes ∧
    FiniteState (model true) (model true).holds 2 changes ∧
    Initial (model true).holds changes 1 16 ∧
    ¬ Reduce (model true) (model true).holds 2 changes ∧
    ¬ Essential (model true) (model true).holds 2 changes 16 ∧
    Reduce (model true) (model true).holds 2 (· = 16) ∧
    Dependence (ideas true) (model true).holds (· = 16) ∧
    Initial (model true).holds (· = 16) 1 16 ∧
    ¬ Thinking (model true) (model true).holds 2 (· = 16) ∧
    ¬ Essential (model true) (model true).holds 2 (· = 16) 16 := by
  obtain ⟨think,dep,small,_,bad,none⟩ := alternating
  have gone : ¬ (model true).holds 3 16 := by simp [model,occurs]
  have here : (model true).holds 1 16 := by simp [model,occurs]
  refine ⟨foundation true,think,dep,small,⟨⟨.inl rfl,here⟩,?_⟩,bad,
    fun h => none ⟨_,h⟩,?_,?_,⟨⟨rfl,here⟩,fun _ h => .inl h.1.symm⟩,?_,
    fun h => gone ((h.2 3).mpr (live true))⟩
  · rintro _ ⟨(rfl|rfl|rfl),present⟩
    · exact .inl rfl
    all_goals simp [model,occurs] at present
  · intro _ _ _ _
    exact ⟨3,live true,by rintro _ rfl occurred; exact (gone occurred).elim⟩
  · rintro _ rfl ne
    exact (ne rfl).elim
  intro thinking
  obtain ⟨_,rfl,hit⟩ := (thinking 3).mp (live true)
  exact gone hit

/-- II.37. Every member of the alternating family carries the
person's presence. There is a real seed at 10, yet no choice of
parts can furnish a member in the state where the person is absent.
This witnesses failure of the necessity conclusion itself. -/
theorem lapse :
    Ground (model true) ∧ DatedLaws (schedule true) ∧
    Seeds (products true) (schedule true) ∧
    ConstitutiveActs.Kind (products true) 10 0 ∧ FromAttribute (schedule true) 0 10 ∧
    (∃ z, changes z ∧ (model true).holds 1 z) ∧
    (∀ z, changes z → ∀ w, (model true).holds w z → (model true).holds w 2) ∧
    (∀ parts, ¬ CommonBearers.Manifest (schedule true) (products true) 0 parts changes) ∧
    ¬ Necessary (model true) 2 := by
  have own : ConstitutiveActs.Kind (products true) 10 0 :=
    ⟨fun sub => (by decide : (10 : Nat) ≠ 0) (Witness.only sub),.inr rfl⟩
  have carries (z) (mem : changes z) (w) (hit : (model true).holds w z) :=
    (alternating.1 w).mpr ⟨z,mem,hit⟩
  obtain ⟨w,no⟩ := absence true
  refine ⟨foundation true,laws true,seeds true,own,
    fun _ ok => ok.1 10 ⟨rfl,by decide,by decide,by decide⟩,
    ⟨16,.inl rfl,by simp [model,occurs]⟩,carries,?_,fun all => no (all w)⟩
  intro parts showAt
  exact no ((p37 (foundation true) (laws true) (seeds true) own showAt () carries).1 w)

end Persistence

section Marks
open CommonFeatures CommonFeaturesTests PartKnowledgeTests ResponseProfileTests
open Profiles ExternalPresence BodilyDispositions

/-- II.38. The actual affection at 3 mediates perception of 4.
No choice of response, even changing the carrier of marks, can
distinguish the latent feature there. The obstruction is stronger
than the failure of the particular mixing rule in hiddenCommon. -/
theorem noMediator :
    Ground frame ∧ d.Registered account 2 ∧ Nonempty (ExternalPresence.Test d account 2 0 4) ∧ knows d 0 4 ∧
    contact d.event account d.date 0 2 4 3 ∧ Common frame part allBodies latent ∧
    (∀ T : Type, ¬ ∃ response : Response account 2 4 3 part latent T,
      identifies response) ∧
    ¬ (∀ e, contact d.event account d.date 0 2 4 e →
      ∃ response : Response account 2 4 e part latent Bool, diagonal response.mix) ∧
    ¬ ∃ e, Perceived d account 2 0 4 e latent := by
  obtain ⟨common,_,_,_,unsettled⟩ := hiddenCommon
  have no (T : Type) : ¬ ∃ response : Response account 2 4 3 part latent T,
      identifies response := by
    rintro ⟨response,dist⟩
    exact unsettled (oneMediator d ground rfl rfl reg hit rfl common response dist).1.internal
  refine ⟨ground,reg,⟨PresenceProfileTests.test⟩,PresenceProfileTests.integrated.2.1,hit,
    common,no,?_,fun ⟨_,seen⟩ => unsettled seen.internal⟩
  intro all
  obtain ⟨response,sep⟩ := all 3 hit
  exact no Bool ⟨response,fun _ _ a b => sep (a.trans b.symm)⟩

/-- II.39. The unchanged view occurs both inside and outside the
group. The bodily value agrees on every member of the region,
yet changes at the indistinguishable outsider. -/
theorem regionalLeak :
    let region := fun w => group w 4
    let value := fun w => changing w 2
    let view := (observer false).view 32
    (∀ u v, region u → region v → value u = value v) ∧
    region (d.date 0) ∧ region (false,true) ∧
    ¬ region (true,false) ∧ view (d.date 0) = view (true,false) ∧
    ¬ Settled view value (d.date 0) := by
  intro region value view
  refine ⟨?_,leavesGroup.2.2.2.1,.inr ⟨rfl,rfl⟩,leavesGroup.2.2.2.2.2.1,rfl,
    leavesGroup.2.2.2.2.2.2⟩
  intro u v inside other
  exact ((inside.resolve_left (by decide)).2).trans ((other.resolve_left (by decide)).2).symm

/-- The same encounter gives a sharp distinction. The latent
feature defeats even the weaker local test. The cohort feature
passes that test despite an entirely flat mixing law. -/
theorem collision :
    Common frame part allBodies latent ∧
    (∀ v, Joint account 2 4 3 v → allBodies v 2 ∧ allBodies v 4) ∧
    ¬ identifies erased ∧ ¬ uniqueAt erased (d.date 0) ∧
    ¬ Perceived d account 2 0 4 3 latent ∧
    ¬ identifies SharedKnowledgeTests.flat ∧ uniqueAt SharedKnowledgeTests.flat (d.date 0) ∧
    Perceived d account 2 0 4 3 shared := by
  have collision (f : Bool → Bool → Bool) (off : f false false = true)
      (on : f true true = true) :
      ¬ (∀ a b, f a a = true → f b b = true → a = b) :=
    fun sep => Bool.false_ne_true (sep false true off on)
  refine ⟨hiddenCommon.1,fun _ _ => ⟨rfl,rfl⟩,collision _ rfl rfl,?_,
    fun seen => hiddenCommon.2.2.2.2 seen.internal,collision _ rfl rfl,?_,
    SharedKnowledgeTests.localOnly.2.2⟩
  · intro identified
    exact Bool.false_ne_true (identified (true,false) hiddenCommon.2.2.1 rfl).symm
  rintro w ⟨_,_,body,_,acts⟩ _
  exact Eq.symm (show w.1 = true from acts _ body)

end Marks
end Ethica.Proofs.II.EvidenceReview
