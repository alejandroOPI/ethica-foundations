import Ethica.Proofs.ProductiveNamesTests
import Ethica.Proofs.IdentitySynthesis
import Ethica.Proofs.ObserverAudit
import Ethica.Proofs.ImageTests
import Ethica.Proofs.RegenerationTests
import Ethica.Proofs.ResponseProfileTests
import Ethica.Proofs.ExplanatoryLimitsTests
import Ethica.Proofs.CalendarReflection
import Ethica.Proofs.ReflectiveOrderTests

namespace Ethica.Proofs.II.EntryReview
open I PartII

section Labels
open I.Witness I.ContributionTests.Paired ProductiveNames
open ProductiveNamesTests ProductiveNamesTests.Distinct

/-- 120. Hold production and the separating consequences fixed.
Rule descriptions distinguish the attributes. One common label
still permits presentation and inheritance but destroys coherence. -/
theorem names :
    Ground frame ∧ Separated system rules ∧
    Presentations concept ∧ Inherits concept ∧ (∀ c, Coherent concept rules c) ∧
    Presentations blank ∧ Inherits blank ∧
    Particulars blank (fun x => x = 1 ∨ x = 3) () ∧ ¬ Coherent blank rules () ∧
    ¬ ∃ g a, Common book blank (fun x => x = 1 ∨ x = 3) () g a := by
  obtain ⟨pres,inherit,examples,sep,no,missing⟩ := noCommon
  exact ⟨ground,sep,present _ _,inheritance _ _,byMeaning rfl,pres,inherit,examples,no,missing⟩
end Labels

section Calendar
open JointFoundation ConstitutiveActs
open PrivationTests (sight viewer)
open BodilyJudgment (dates)
open IdentitySynthesis (dating)

/-- 149. The source is always registered. Its named idea is dated
even at the person's absence, but is then inactive. II.8's realization
condition applies only to objects with gaps. -/
theorem sourceEntry :
    let part := fun y => y = sight.idea 0
    Ground F ∧ F.holds true viewer.subject ∧ ¬ F.holds false viewer.subject ∧
    (∀ x, part (sight.idea x) → ∀ w, dates.present x w w ↔ F.holds w x) ∧
    (∀ g, Substance F g → ∀ w, dates.present g w w) ∧
    Thinking F (fun w y => dates.present y w w) viewer.subject part ∧
    dating.dated (sight.idea 0) false false ∧ ¬ dates.present (sight.idea 0) false false ∧
    ¬ (∀ x, part (sight.idea x) → ∀ w,
      dating.dated (sight.idea x) w w → dates.present (sight.idea x) w w) := by
  intro part
  have current : dating.dated (sight.idea 0) false false :=
    dating.complete 0 false false (.inl rfl)
  have inactive : ¬ dates.present (sight.idea 0) false false :=
    fun h => Bool.false_ne_true (h.resolve_left (by decide))
  refine ⟨foundation,.inr rfl,fun h => Bool.false_ne_true (h.resolve_left (by decide)),
    fun _ _ _ => Iff.rfl,fun g sub _ => .inl (Tests.sole _ sub),
    ?_,current,inactive,fun all => inactive (all 0 rfl false current)⟩
  intro w
  constructor
  · exact fun h => ⟨_,rfl,.inr (h.resolve_left (by decide))⟩
  rintro ⟨_,rfl,h⟩
  exact .inr (h.resolve_left (by decide))

/-- Restricting referents to modes with an actual gap discharges
the entry rule directly. On the same dates only 0 is excluded. -/
theorem entryIff (x : Nat) :
    (∀ w, dating.dated (sight.idea x) w w → dates.present (sight.idea x) w w) ↔
      x ≠ 0 := by
  constructor
  · rintro all rfl
    exact Bool.false_ne_true ((all false (dating.complete _ _ _ (.inl rfl))).resolve_left
      (by decide))
  exact fun ne w => (dating.realized x (BodilyJudgment.gap x ne) w w).mpr

/-- 214. There is just one instant selector that aligns any positive
actor of the revised law. It aligns every named level, unlike the
original calendar where no instant can align actor 1 at false. -/
theorem selector (clock : Bool → Bool) (x : Nat) (pos : x ≠ 0) :
    ((∀ w, dates.present x w (clock w) ↔ F.holds w x) ↔ clock = id) ∧
    (∀ n w, dates.present (Form.level sight x n) w w ↔ F.holds w (Form.level sight x n)) ∧
    ¬ (∀ w, calendar.present 1 w (clock w) ↔ F.holds w 1) := by
  refine ⟨⟨fun aligned => ?_,by rintro rfl w; exact Iff.rfl⟩,fun _ _ => Iff.rfl,?_⟩
  · funext w
    have eq := aligned w
    change (x = 0 ∨ clock w = true) ↔ (x = 0 ∨ w = true) at eq
    simp only [pos,false_or] at eq
    cases w with
    | true => exact eq.mpr rfl
    | false => exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (eq.mp h))
  intro all
  exact ObserverAudit.clockBoundary.2.2.2 ((all false).mp (.inl (by decide)))
end Calendar

section Registration
open ImageTrials DispositionTests ImageTests Imagery Coactivation
/-- 195. A real contact survives with no veto. Empty-pattern
coverage and presentation come apart at the later event. -/
theorem unmarked :
    let empty := fun (_ _ : Nat) (_ : Unit) => False
    Ground frame ∧ d.Registered account 3 ∧
    BodilyDispositions.contact d.event account d.date 0 3 4 6 ∧
    ¬ veto d 3 quiet 1 4 ∧ covered d 3 (empty 4) 6 1 ∧
    ¬ presents d 3 (empty 4) quiet 0 6 1 4 ∧ presents d 3 stripe quiet 0 6 1 4 := by
  intro empty
  have contact := hit 4 (.inl rfl)
  refine ⟨ground,reg,contact,clear 1 4,fun _ bad => bad.elim,?_,
    (changedToken 1 (by decide)).1⟩
  intro shown
  obtain ⟨⟨_,bad⟩,_⟩ := (ObserverAudit.markCost d ground reg contact
    (marks := empty) (by decide : 0 ≤ 1) (clear 1 4)).mp shown
  exact bad

/-- 201. Keep a full-strength archive and both contacts. Give its
output the physical marks of the weak trial. All codes at the original
encounter still agree, the cue is presented, and the archive activates
the companion, yet the companion has no current carrier. -/
theorem uncoupled :
    let a := imprint meeting 2
    Ground frame ∧ d.Registered account 3 ∧
    presents d 3 (ink 2 10) quiet 0 6 1 10 ∧
    recorded d account 3 a (ink 1) 0 ∧
    a.met 0 4 ∧ a.met 0 10 ∧
    (∀ k, a.pattern 0 k → a.depth k ≤ a.impacts 0 k) ∧
    (∀ k, a.pattern 0 k → ∀ u, 0 < u → u ≤ 1 → ¬ a.erased 0 u k) ∧
    a.imaged 1 4 10 ∧ presents d 3 (ink 1 4) quiet 0 6 1 4 ∧
    ¬ veto d 3 quiet 1 10 ∧ ¬ coupled d 3 a (ink 1) 1 4 ∧
    ¬ ∃ z, BodilyDispositions.contact d.event account d.date 0 3 10 z ∧
      presents d 3 (ink 1 10) quiet 0 z 1 10 := by
  intro a
  have record : recorded d account 3 a (ink 1) 0 :=
    fun x met => ⟨6,hit x met.2,fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩⟩
  have cue : a.met 0 4 := ⟨rfl,.inl rfl⟩
  have met : a.met 0 10 := ⟨rfl,.inr rfl⟩
  have cut : ∀ k, a.pattern 0 k → a.depth k ≤ a.impacts 0 k := fun _ _ => Nat.le_refl _
  have keep : ∀ k, a.pattern 0 k → ∀ u, 0 < u → u ≤ 1 → ¬ a.erased 0 u k :=
    fun _ _ _ _ _ => id
  have fail : ¬ ∃ z, BodilyDispositions.contact d.event account d.date 0 3 10 z ∧
      presents d 3 (ink 1 10) quiet 0 z 1 10 := by
    rintro ⟨z,contact,seen⟩
    have eq : z = 6 := (eventIff 0 z).mp contact.1
    exact weak.2 (eq ▸ seen)
  refine ⟨ground,reg,together.2.2.2,record,cue,met,cut,keep,replay a (by decide) cue cut keep 10 met,weak.1,
    clear _ _,fun link => fail ?_,fail⟩
  exact II.p18 d ground reg a (by decide : 0 < 1) cue record
    (fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩) cut keep link weak.1 10 met (clear 1 10)
end Registration

section Supplies
open IdeaPartTests Regeneration RegenerationTests

/-- 203. A fuller report preserves the fixed internal inputs and
the sufficiency of pairs. It removes the accessible interruption
of the same two suppliers, so the epistemic conclusion changes. -/
theorem supplyReport :
    let w := (true,true)
    Ground paired ∧ Postulate controls pairIdeas 2 outside ∧ paired.holds w 2 ∧
    Regeneration.internal controls 2 outside readOne ∧ anyPair controls 2 outside readOne w ∧
    Interrupt controls 2 outside readOne w ∧
    (¬ Knows (fun s t => readOne s = readOne t) (fun v => paired.holds v 2) w) ∧
    Regeneration.internal controls 2 outside id ∧ anyPair controls 2 outside id w ∧
    ¬ Interrupt controls 2 outside id w ∧
    Knows (fun s t => id s = id t) (fun v => paired.holds v 2) w := by
  intro w
  have live : paired.holds w 2 := .inr ⟨rfl,rfl⟩
  have known : Knows (fun s t => id s = id t) (fun v => paired.holds v 2) w :=
    fun _ eq => Eq.mp (congrArg (fun v => paired.holds v 2) eq) live
  refine ⟨grounded,independentPost,live,internalFixed,support,interruption,
    (negative grounded independentPost live readOne interruption).2,
    fun s t eq => internalFixed s t (congrArg readOne eq),?_,
    fun cut => (negative grounded independentPost live id cut).2 known,known⟩
  intro x y left right ne
  obtain ⟨req,rule,all⟩ := support x y left right ne
  refine ⟨req,rule,fun z member => ?_⟩
  rcases all z member with rfl|rfl|fixed
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr fun v same => fixed v (congrArg readOne same))
end Supplies

section Levels
open PerceptualRangeTests ConstitutiveActs ConstituentBody

/-- 212. A registered life with synchronized dates at three orders.
Of these three, only the body is absent in the world at the gap. Both higher names
are present there but have no exercise at the only instant. -/
theorem missedLevels :
    Ground frame ∧ Life system clock now 17 ∧
    (∀ w, clock.occurs w 3 ↔ frame.holds w 3) ∧
    (∀ w, clock.occurs w 3 ↔ clock.occurs w (ideas.idea 3)) ∧
    (∀ w, clock.occurs w (ideas.idea 3) ↔ clock.occurs w (ideas.idea (ideas.idea 3))) ∧
    frame.holds none (ideas.idea 3) ∧ ¬clock.occurs none (ideas.idea 3) ∧
    frame.holds none (ideas.idea (ideas.idea 3)) ∧
    ¬clock.occurs none (ideas.idea (ideas.idea 3)) := by
  refine ⟨ground,life,?_⟩
  simp [Clock.occurs,clock,ideas,q,present,frame]
end Levels

section Hidden
open ReflectiveOrderTests.HiddenDate IdeaEvents
open IdeaEventTests (both on)

/-- The obstruction can first appear one order higher. In the
registered switch example, event 2 and thought 10 agree in every
world. The exercise of 10 cannot be synchronized with that of 50
on any selector that records both accurately. -/
theorem secondMismatch :
    Ground scene ∧ Registration observer account PerceptionGapTests.event ∧
    observer.sees (coding.idea 2) ∧ scene.holds observer.now (coding.idea (coding.idea 2)) ∧
    (∀ w, scene.holds w 2 ↔ scene.holds w (coding.idea 2)) ∧
    scene.holds (both,false) (coding.idea 2) ∧
    ¬ scene.holds (both,false) (coding.idea (coding.idea 2)) ∧
    ∀ {T : Type} (q : Scope scene T) (clock : World → T), Form.Aligned coding q clock 2 →
      ¬ (∀ w, q.present (coding.idea 2) w (clock w) ↔
        q.present (coding.idea (coding.idea 2)) w (clock w)) := by
  have first : scene.holds (both,false) (coding.idea 2) := by
    simp [scene,live,coding,IdeaEventTests.ideas,on,both]
  have gap : ¬ scene.holds (both,false) (coding.idea (coding.idea 2)) :=
    fun active => Bool.false_ne_true (active.2 rfl)
  refine ⟨grounded,registered,missingDate.2.2.1,missingDate.2.2.2.2.1,
    ?_,first,gap,?_⟩
  · simp [scene,live,coding,IdeaEventTests.ideas,on]
  intro T q clock aligned same
  exact gap ((aligned.second _).mp ((same _).mp ((aligned.first _).mpr first)))
end Hidden

section Interventions
open Profiles PartKnowledgeTests ResponseProfileTests BodilyDispositions IdeaEvents

/-- 234. Keep the same test, registered contact, and prior singular
contributor. Recording the second movement in the context blocks
the intervention. The report now recovers the entire profile. -/
theorem fixedMovement :
    let w := d.date 0
    Ground frame ∧ d.Registered account 2 ∧ contact d.event account d.date 0 2 4 3 ∧
    external.profile w false = 3 ∧ input account w external.source 4 ∧
    ¬ Substance frame external.source ∧ ¬ Involves frame external.source 4 ∧
    Variation external context w false ∧ external.localizes context signal w false ∧
    ¬ Settled signal external.profile w ∧
    external.localizes Prod.snd signal w false ∧
    external.localizes Prod.snd id w false ∧ ¬ Variation external Prod.snd w false ∧
    Settled id external.profile w := by
  intro w
  refine ⟨ground,reg,hit,testedExternal,varyExternal.prior,varyExternal.singular,
    varyExternal.ordered,varyExternal,localExternal,externalResult.2.incomplete,
    fun _ _ _ _ response => faithful false response,
    fun _ _ _ fixed response => Prod.ext (faithful false response) fixed,?_,
    fun _ eq => congrArg external.profile eq⟩
  intro varied
  obtain ⟨k,other,⟨m,ne⟩,all⟩ := varied.free
  obtain ⟨v,_,_,eq,_,upd,_⟩ := all m
  cases k
  · exact other rfl
  exact ne (upd.symm.trans eq.symm)
/-- The same restriction works on the recipient without exchanging
the participants in the original contact. -/
theorem recipient :
    let w := d.date 0
    own.profile w false = 3 ∧ Variation own context w false ∧
    ¬ Settled signal own.profile w ∧ own.localizes Prod.snd id w false ∧
    ¬ Variation own Prod.snd w false ∧ Settled id own.profile w := by
  intro w
  refine ⟨testedOwn,varyOwn,ownResult.2.incomplete,
    fun _ _ _ fixed response => Prod.ext (faithful false response) fixed,?_,
    fun _ eq => congrArg own.profile eq⟩
  intro varied
  obtain ⟨k,other,⟨m,ne⟩,all⟩ := varied.free
  obtain ⟨v,_,_,eq,_,upd,_⟩ := all m
  cases k
  · exact other rfl
  exact ne (upd.symm.trans eq.symm)
end Interventions

section Participants
open EssenceProduction ConstitutiveActs ConstituentBody InTheObject JointContact AnswerParts
variable {X A W T Act K D : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part domain : X → Prop} {clock : Clock i q part}
  {place : X → X → Prop} {body person x e : X} {v now : W}

/-- 243. When II.13 already separates this participant, the second
branch of the physical premise follows without a further postulate. -/
theorem eligibleContact (free : Independent clock domain body)
    (hit : Contact clock m place v body x e) (eligible : domain x) :
    ∃ w, f.holds w x ∧ ¬ clock.occurs w body :=
  free x eligible (.inl hit.2.2.2.2.1) hit.2.2.2.1

/-- A different sufficient route. A constitutive explanation would
force the external idea into the stock. If this idea's expression in
thought would put its referent in the separation domain, II.13 rules
that out. Neither direct part input nor separate activity is needed
as a premise. This uses eligibility for named thoughts in place
of eligibility just for objects of the mind. -/
theorem restrictedStock (ex : Exercises i q t m) (life : Life p clock now person)
    (a4 : Sensation clock m person body) (free : Independent clock domain body)
    (hit : Contact clock m place v body x e)
    (range : p.express (i.idea x) i.thought → domain x) :
    ¬ Relative m (i.idea e) part := by
  intro ok
  have belongs := (bothNeeded ex.reflects hit ok).2.1
  exact hit.2.2.2.1 (excludesOptional ex a4 life.thinks free belongs
    (range (life.mental _ belongs)) (.inl hit.2.2.2.2.1))

end Participants

section Domain
open EssenceProduction ConstitutiveActs ConstituentBody InTheObject JointContact AnswerParts
open PerceptualRangeTests
open I.ContributionTests.Paired (pair)

/-- In the actual II.28 test the contact falls outside II.13's
domain, but the production rule verifies the range test globally.
Enlarging just the separation domain also works at this contact. -/
theorem outsideDomain :
    let wider := fun x => domain x ∨ x = 8
    Ground frame ∧ Life system clock now 17 ∧
    Contact clock (AnswerPartsTests.mech false)
      place now 3 8 7 ∧
    ¬ domain 8 ∧
    (∀ x, system.express (ideas.idea x) ideas.thought → domain x) ∧
    ¬ Relative (AnswerPartsTests.mech false) (ideas.idea 7) (· = 23) ∧
    Independent clock wider 3 ∧
    ∃ w, frame.holds w 8 ∧ ¬ clock.occurs w 3 := by
  intro wider
  have hit := ExplanatoryLimitsTests.contact false
  have range (z) : system.express (ideas.idea z) ideas.thought →
      domain z := by
    change z+20 = 0 ∨ pair (z+20) 11 → z = 3 ∨ z = 4
    unfold pair
    omega
  have separate : Independent clock wider 3 := by
    rintro z (inside|rfl) kind ne
    · exact free z inside kind ne
    exact ⟨none,.inr (by decide),by simp [Clock.occurs,q,present]⟩
  exact ⟨ground,life,hit,by decide,range,
    restrictedStock (AnswerPartsTests.exercises false) life (AnswerPartsTests.sensation false)
      free hit (range _),separate,eligibleContact separate hit (.inr rfl)⟩
/-- This is a genuine restriction. No alternative II.13 domain
covering 8 could pass the same typing law. I.36 supplies a productive
route at 8 whose attribute is forced by the production itself. -/
theorem typingLimit (d : Nat → Prop) (typedAt : Typed book ideas d) : ¬ d 8 := by
  intro eligible
  obtain ⟨_,_,_,all⟩ := I.p36 ground system book
    (localOfReads ground (AnswerPartsTests.reads false)) minimal
  obtain ⟨y,a,_,_,left,right,_,_,_,route⟩ := all none 8 (.inr (by decide))
  have mode : ¬ Substance frame 8 := fun s => (by decide : 8 ≠ 0) (Witness.only s)
  have forced : 1 = a := (typedAt _ eligible y a (route mode).2 left right).1
  have pairAt : 8 = 0 ∨ pair 8 a := left
  rw [← forced] at pairAt
  unfold pair at pairAt
  omega
end Domain
end Ethica.Proofs.II.EntryReview
