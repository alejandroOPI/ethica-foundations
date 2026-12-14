import Ethica.Proofs.Reversal
import Ethica.Proofs.SelfKnowledge

namespace Ethica.Proofs.IV

open PartIII PartIV Affect

variable {X Y Z S F O V T : Type}

/-- An occasion for trying to help or hurt. The chosen action has
a forecast about the other party. A distinct risk concerns the
actor and can make restraint prevail, even when the impulse exists. -/
structure Occasion (Y : Type) (friendly : Bool) (amount : Nat) where
  choices : III.RivalEfforts Y
  care : Nat
  positiveCare : 0 < care
  risk : Nat
  responds : seeks (III.pull friendly care amount) → choices.scenes.pleasant.gain
  route : choices.act.imagined true
  expects : choices.scenes.pleasant.a.Entity → Affect → Prop
  possible : ∀ u, choices.act.serves true u → ∃ a, expects u a
  prospect : ∀ u, choices.act.serves true u → ∀ a, expects u a →
    a = if friendly then positive amount else negative amount
  canRefrain : 0 < risk → choices.alarm.preventable choices.abstain

namespace Occasion

variable {friendly : Bool} {amount : Nat} (d : Occasion Y friendly amount)

def aims := d.choices.act.aims true d.expects (III.approves friendly)
def prevails := d.choices.prevails (III.strength friendly d.care amount d.risk 1) true

theorem attempt (felt : 0 < amount) : d.aims ∧ (d.prevails ↔ d.risk ≤ d.care * amount) := by
  have result := III.scaledConflict d.choices friendly d.positiveCare felt d.risk Nat.zero_lt_one
    d.responds d.route d.expects d.possible d.prospect d.canRefrain
  exact ⟨result.1,result.2.1⟩

end Occasion

/-- If the anticipated injury corresponds to a move that removes
a working part, the two powers are contrary in the sense of III.5.
This is a test of the prospect, not a prediction of success. -/
def representsInjury {world : World X} {Act : Type} (l : III.Life world S Act)
    (x y : X) {n : Nat} (d : Occasion Y false n) :=
  ∀ u, d.choices.act.serves true u → ∀ result, d.expects u result → avoids result →
    ∃ s move k, l.source x move ∧ working l y s k ∧ ¬ l.alive k (l.step s move)

theorem opposition {world : World X} {Act : Type} (l : III.Life world S Act)
    (all : exhaustive l) (lift : DestructionLifts world)
    {x y : X} {n : Nat} {d : Occasion Y false n} (aim : d.aims)
    (real : representsInjury l x y d) : ¬ Compatible world x y := by
  obtain ⟨_,u,start,⟨a,possible⟩,forecast⟩ := aim
  obtain ⟨s,move,k,source,live,lost⟩ := real u start.1 a possible (forecast a possible)
  exact ((workingPart l all lift x y).2 ⟨s,move,k,source,live,fun intact => lost intact.2⟩).2

/-- The restricted signal gives only the feature that triggered
the recollection. It cannot discriminate the two bearers. -/
def byFeature (e : III.Encounter X F) (f : F) (x : X) :=
  e.feature x f

theorem lostIdentity (e : III.Encounter X F) {first peter : X} {f : F}
    (different : first ≠ peter) (shared : e.feature first f ∧ e.feature peter f) :
    III.growth (byFeature e f) id peter := by
  refine ⟨fun _ old _ same => old _ (congrArg (byFeature e f) same),
    fun x => x = peter,fun _ eq => Eq.symm eq,fun knows => ?_⟩
  exact different (knows first (propext ⟨fun _ => shared.1,fun _ => shared.2⟩))

theorem returnAttack (e : III.Encounter X F) {t n : Nat} {first peter paul : X} {f : F}
    {a : Affect} (earlier : t < n) (seen : e.seen t first) (felt : e.felt t a)
    (hostile : avoids a) (different : first ≠ peter)
    (shared : e.feature first f ∧ e.feature peter f) (credit : e.evokes n peter a → e.credits n peter a)
    (d : III.Rehearsal) (shown : d.observed = a)
    (r : III.Testimony d peter paul) (clear : r.presented) (noDeed : r.unearned)
    (attack : Occasion Y false a.pain)
    (answer : Occasion Z false d.response.pain) :
    ¬ III.activeAffect id (byFeature e f) peter (e.hate n) ∧ e.hate n peter ∧
    (III.withCauses d.response r.names).hate paul () ∧
    attack.aims ∧ answer.aims ∧
    ∀ {world : World X} {S Act : Type} (l : III.Life world S Act),
      exhaustive l → DestructionLifts world →
      representsInjury l paul peter attack → representsInjury l peter paul answer →
      ¬ Compatible world paul peter ∧ ¬ Compatible world peter paul := by
  have pain : 0 < a.pain := Nat.lt_of_le_of_lt (Nat.zero_le _) hostile
  have hate := (III.featureAttachment e earlier seen felt shared credit).2.2 pain
  have hated := (III.withCausesIff d.observed (fun x => e.credits n x a) peter false).mpr
    ⟨by rw [shown]; exact pain,credit (III.featureAttachment e earlier seen felt shared credit).1⟩
  have returned := (III.echoOfHatred d peter paul _ hated r clear noDeed).1
  have forward := (attack.attempt pain).1
  have back := (answer.attempt returned.1).1
  refine ⟨?_,hate,returned,forward,back,?_⟩
  · intro active
    have kind := III.activeJudgment _ _ _ _ .pain (fun _ _ => lostIdentity e different shared) active
    cases kind <;> contradiction
  intro world S Act l all lift real response
  exact ⟨opposition l all lift forward real,opposition l all lift back response⟩

/-- Rank options by the questions they leave open to rational
activity. An integer marks a threshold in a common ordered family
of independent yes/no questions. -/
def access (level : Int) (facts : Int → Bool) (question : Int) :=
  if question < level then facts question else false

theorem accessIff (high low : Int) :
    Refines (access high) (access low) ↔ low ≤ high := by
  constructor
  · intro recover
    apply Int.le_of_not_gt
    intro lt
    let empty := fun _ : Int => false
    let one := fun k : Int => decide (k = high)
    have same : access high empty = access high one := by
      funext k
      by_cases before : k < high
      · simp [access,empty,one,before,Int.ne_of_lt before]
      · simp [access,before]
    have conflict := congrFun (recover empty one same) high
    simp [access,lt,empty,one] at conflict
  · intro le s t same
    funext k
    by_cases below : k < low
    · have e := congrFun same k
      simp only [access,ite_eq_left below,ite_eq_left (Int.lt_of_lt_of_le below le)] at e ⊢
      exact e
    · simp [access,below]

theorem expands (low high : Int) : adds (access low) (access high) ↔ low < high := by
  rw [(rationalQuestions _ _).2.2.2,accessIff,accessIff]
  omega

def undominated (feasible : X → Prop) (result : X → Int) (x : X) :=
  feasible x ∧ ∀ y, feasible y → ¬ adds (access (result x)) (access (result y))

/-- A single question is lost under every strictly negative change
in level. The question is selected before the particular harm. -/
def marginal (level : Int) (facts : Int → Bool) := facts (level-1) = true

theorem boundary (level : Int) :
    Run (access level) (marginal level) ∧
    ∀ a, avoids a → ¬ exercises (access (level + worth a)) (marginal level) := by
  constructor
  · apply (executable _ _).mpr
    intro s t same
    have eq := congrFun same (level-1)
    simp only [access,ite_eq_left (show level-1 < level by omega)] at eq
    exact congrArg (fun b => b = true) eq
  · intro a harm active
    have known := (executable _ _).mp ((exerciseIff _ _).mp active)
    let zero := fun _ : Int => false
    let one := fun k : Int => decide (k = level-1)
    have same : access (level + worth a) zero = access (level + worth a) one := by
      funext k
      by_cases early : k < level + worth a
      · have ne : k ≠ level-1 := by
          unfold worth at early
          unfold avoids at harm
          omega
        simp [access,zero,one,ne]
      · simp [access,early]
    have conflict := known zero one same
    simp [marginal,zero,one] at conflict

/-- Hatred is the pain attributed to the other, even in an episode
also containing joy. In the threshold model the hostile and cooperative
efforts aim at opposite results for one and the same question. -/
theorem mixedHatred (e : III.Encounter X F) (n : Nat) (other : X) (hate : e.hate n other) :
    ∃ a, e.response n other a ∧ e.credits n other a ∧
      ¬ goodInItself a ∧ worth a < worth (positive a.joy) ∧
      ∀ {Y : Type} (d : Occasion Y false a.pain), d.aims ∧
        (d.prevails ↔ d.risk ≤ d.care * a.pain) ∧
        ∀ level, Run (access level) (marginal level) ∧
          d.choices.act.aims true d.expects
            (fun result => ¬ exercises (access (level + worth result)) (marginal level)) ∧
          ∀ {Z V : Type} {c : III.Scene Z} {partner : (Int → Bool) → V}
            (lesson : Exchange c (access level) partner),
            ¬ PartII.Determines (access level) partner →
            lesson.means.aims true lesson.expects
              (fun w => exercises (lesson.receives w) (marginal level)) := by
  obtain ⟨a,response,credit,pain⟩ := hate
  refine ⟨a,response,credit,?_,?_,?_⟩
  · intro good
    have nonneg := good (negative a.pain) (Nat.zero_le _) (Nat.le_refl _)
    simp [negative,worth] at nonneg
    omega
  · simpa [positive,negative,add,worth] using (signedChange (positive a.joy) a.pain pain).1
  · intro Y d
    obtain ⟨aim,prevails⟩ := d.attempt pain
    refine ⟨aim,prevails,?_⟩
    intro level
    obtain ⟨can,lost⟩ := boundary level
    refine ⟨can,?_,?_⟩
    · obtain ⟨effort,u,begins,possible,forecast⟩ := aim
      exact ⟨effort,u,begins,possible,fun result expected => lost result (forecast _ expected)⟩
    · intro Z V c partner lesson gap
      exact (educationalExchange lesson gap).1 _ can

/-- The resources available for a reply limit its total strength.
The same budget permits an entirely helpful reply. -/
def feasibleReply (room : Nat) (a : Affect) := a.desire ≤ room

def generous (hostility : Affect) (room : Nat) :=
  undominated (feasibleReply room) (fun reply => worth (hostility.add reply))

theorem selection (hostility reply : Affect) (room : Nat) :
    generous hostility room reply ↔ reply = positive room := by
  obtain ⟨joy,pain⟩ := reply
  simp only [generous,undominated,feasibleReply,expands,worth,add,desire,positive]
  constructor
  · rintro ⟨fits,best⟩
    have bound := best ⟨room,0⟩ (Nat.le_refl _)
    simp only at bound
    simp only [Affect.mk.injEq]
    omega
  · intro eq
    cases eq
    refine ⟨Nat.le_refl _,?_⟩
    rintro ⟨a,b⟩ within
    simp only at within ⊢
    omega

namespace Occasion

/-- The same question threatened by retaliation in IV.45 is secured
by every anticipated outcome of the generous project. -/
def protects {n : Nat} (d : Occasion Y true n) (level : Int) :=
  d.choices.act.aims true d.expects fun result =>
    exercises (access (level + worth result)) (marginal level)

theorem sharedTask {n : Nat} (d : Occasion Y true n) (felt : 0 < n) (level : Int) :
    d.protects level ∧
    (∀ a, avoids a → ¬ exercises (access (level + worth a)) (marginal level)) ∧
    ∀ {Z V : Type} {c : III.Scene Z} {partner : (Int → Bool) → V}
      (lesson : Exchange c (access level) partner),
      ¬ PartII.Determines (access level) partner →
      lesson.means.aims true lesson.expects
        (fun w => exercises (lesson.receives w) (marginal level)) := by
  obtain ⟨can,lost⟩ := boundary level
  refine ⟨?_,lost,fun lesson gap => (educationalExchange lesson gap).1 _ can⟩
  obtain ⟨effort,u,begun,possible,forecast⟩ := (d.attempt felt).1
  refine ⟨effort,u,begun,possible,fun result expected => ?_⟩
  have good : result.pain < result.joy := forecast result expected
  have better : level < level + worth result := by unfold worth; omega
  exact (exerciseIff _ _).mpr (((expands _ _).mpr better).1 _ can)

end Occasion

/-- If the other person experiences precisely the selected response,
compare the two efforts on that person's side. A larger available
budget cannot remove an independent reminder. -/
def reception (hostility reply : Affect) (room : Nat) :=
  ∀ {W Z : Type} (e : III.Exchange W Z), e.old = hostility → e.hated →
    e.incoming true → e.d.response = reply →
    (e.erased ↔ hostility.pain < room ∧ ¬ e.reminder) ∧
    (e.erased → e.c.option false = e.c.a.neutral → ∀ finish, e.matching finish →
      ∀ release, room < e.c.directedChange finish (e.names release) true ↔ release e.c.object) ∧
    ∀ {M : Type} (k : III.Contest e M), k.power false < k.power true →
      (k.erased ↔ ¬ e.reminder ∧ ¬ k.paired true) ∧
      (k.erased → e.c.option false = e.c.a.neutral → k.distinct →
        room < e.c.directedChange k.finish (e.names k.contributes) true)

theorem received (hostility reply : Affect) (room : Nat)
    (chosen : generous hostility room reply) : reception hostility reply room := by
  intro W Z e before hate love seen
  have actual : e.d.response.joy = room := congrArg Affect.joy
    (seen.trans ((selection _ _ _).mp chosen))
  have gone := ((III.scaledExchange e hate).2 love).2.2.2.2.1
  refine ⟨by rw [← before,← actual]; exact gone,?_,?_⟩
  · intro erased restored finish same release
    obtain ⟨strong,quiet⟩ := gone.mp erased
    have result := III.matchedLove e hate love strong quiet restored finish same release
    rw [← actual]
    exact result.2.2.2.2.2.1
  · intro M k strong
    refine ⟨(k.victory hate love strong).2,?_⟩
    intro clear restored sep
    rw [← actual]
    exact (III.winningContest k hate love restored sep strong clear).2.2.2.2.2.2.2.1

theorem helpfulChoice (hostility : Affect) (hate : avoids hostility) {room : Nat} (can : 0 < room)
    (plan : Occasion Y true room) :
    (∃ reply, generous hostility room reply) ∧
    (∀ reply, generous hostility room reply →
      seeks reply ∧ plan.aims ∧ worth hostility < worth (hostility.add reply) ∧
      (seeks (hostility.add reply) ↔ hostility.pain - hostility.joy < room) ∧
      (∀ level, plan.protects level) ∧ reception hostility reply room) ∧
    ∀ reply, avoids reply → avoids (hostility.add reply) ∧ ¬ generous hostility room reply := by
  refine ⟨⟨positive room,(selection _ _ _).mpr rfl⟩,?_,?_⟩
  · intro reply chosen
    have result : reception hostility reply room := received _ _ _ chosen
    rw [(selection _ _ _).mp chosen] at result ⊢
    refine ⟨can,(plan.attempt can).1,(signedChange hostility room can).2,?_,
      fun level => (plan.sharedTask can level).1,result⟩
    unfold avoids at hate
    simp only [seeks,add,positive]
    omega
  · intro reply bad
    refine ⟨(III.additiveHostility hostility reply hate bad).1,fun chosen => ?_⟩
    rw [(selection _ _ _).mp chosen] at bad
    exact Nat.not_lt_zero _ bad

end Ethica.Proofs.IV
