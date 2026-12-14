import Ethica.Proofs.Conflict
import Ethica.Proofs.Sympathy

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y : Type}

/-- One contemplated operation with a nonempty forecast. The sign
describes its anticipated effect on the other person. -/
structure Project (Y : Type) (kind : Bool) where
  setting : Responses Y
  means : Means setting.pleasant
  back : means.analyzed
  route : means.imagined true
  expects : setting.pleasant.a.Entity → Affect → Prop
  openTo : ∀ u, means.serves true u → ∃ a, expects u a
  effect : ∀ u, means.serves true u → ∀ a, expects u a → approves kind a

def Project.intends {kind : Bool} (q : Project Y kind) :=
  q.means.aims true q.expects (approves kind)

theorem Project.intention {kind : Bool} (q : Project Y kind) (act : q.means.tries true) :
    q.intends := q.means.aimsAt act _ _ q.openTo q.effect

/-- The previous loss, an image of the other person's attitude
and two conflicting projects concerning that person. The evidence
about authorship is the evidence used in III.40 and III.41. -/
structure Exchange (X Y : Type) where
  c : Scene X
  d : Rehearsal
  sameSelf : HEq d.viewer.body c.viewer.body
  sameOther : HEq d.other c.object
  who : c.a.Entity → Prop
  r : Testimony d c.viewer.body c.object
  clear : r.presented
  unearned : r.unearned
  harm : Project Y false
  help : Project Y true
  tests : List Nat
  retreat : c.restores
  threat : Disposition Unit
  targeted : ∀ u, harm.means.serves true u → ∀ a, harm.expects u a →
    a = threat.change (fun _ => True)
  notices : (Outlook.mk c tests).distinguishes threat (fun _ => True)
  hostile : harm.setting.registers ((Outlook.mk c tests).reaction threat (fun _ => True))
  receptive : seeks (scale 1 d.response) → help.setting.pleasant.gain
  sensitivity : Nat
  active : 0 < sensitivity
  episode : Nat → c.a.Entity → Prop
  exclude : Nat → c.a.Entity → Prop
  now : Nat

namespace Exchange

variable (e : Exchange X Y)

def old := e.c.transition e.c.a.neutral (e.c.option true)
def hated := (e.c.attitude (e.c.option true)).hate e.c.object ()
def incoming (b : Bool) := (withCauses e.d.observed e.who).attachment e.c.viewer.body b ()
def answer := withCauses e.d.response e.r.names

/-- Distinguish the pain already present from the pain of
encountering reciprocal hatred. The new episode can be inhibited
or overlap a previous one in other interpretations. -/
def recorded (retain : Prop) : V.Context Bool e.c.a.Entity e.c.a.Entity where
  joy b := b = true ∧ 0 < e.d.response.joy
  sadness b := if b then 0 < e.d.response.pain else 0 < e.old.pain ∧ retain
  withIdea b := if b then e.r.names else (· = e.c.object)
  presents := Eq

def former (b : Bool) := b = false ∧ e.hated

def force (b : Bool) := (scale e.sensitivity (if b then e.d.response else e.old)).desire
def engaged (b : Bool) := if b then e.help.intends else e.harm.intends
def prevailing (b : Bool) :=
  e.engaged b ∧ ∀ alt, e.engaged alt → e.force alt ≤ e.force b

/-- The hostile episode can be rehearsed as part of an undefeated
project or revived by association independently of that project.
This specifies the sources of present sadness in this model. -/
def reminder := II.Recalled e.episode e.exclude e.now e.c.event
def after := e.recorded (e.prevailing false ∨ e.reminder)
def erased := ¬ ∃ b, e.after.hate e.c.object b

/-- A forecast of injury follows from the represented means and
its projected effects, independently of whether the project wins. -/
theorem injury : avoids (e.threat.change (fun _ => True)) := by
  obtain ⟨u,path⟩ := (e.harm.means.routeIff e.harm.back true).mp e.harm.route
  obtain ⟨a,expected⟩ := e.harm.openTo u path.1
  rw [← e.targeted u path.1 a expected]
  exact e.harm.effect u path.1 a expected

theorem projectHarm (prior : e.hated) : e.harm.intends := by
  have start := (outlookDeny ⟨e.c,e.tests⟩ prior e.retreat e.threat (fun _ => True) e.notices
    e.harm.setting e.hostile).1
    (Nat.lt_of_le_of_lt (Nat.zero_le _) e.injury)
  exact e.harm.intention ((e.harm.means.effortIff e.harm.back start.1).mpr e.harm.route)

theorem retained (prior : e.hated) (p : Prop) :
    (e.recorded p).hate e.c.object false ↔ p := by
  have pain : 0 < e.old.pain := prior.1
  simp [recorded,V.Context.hate,V.Context.cause,pain]

theorem intensified (prior : e.hated) (reply : e.incoming false) :
    e.answer.hate e.c.object () ∧ properPart e.former ((e.recorded True).hate e.c.object) ∧
    e.old.pain < (e.old.add e.d.response).pain ∧
    (¬ (e.recorded False).hate e.c.object false) := by
  have fresh := (echoOfHatred e.d _ _ e.who reply e.r e.clear e.unearned).1
  refine ⟨fresh,⟨?_,true,?_,fun h => Bool.noConfusion h.1⟩,
    Nat.lt_add_of_pos_right fresh.1,(e.retained prior False).mp⟩
  · rintro _ ⟨rfl,_⟩
    exact (e.retained prior True).mpr trivial
  · exact ⟨fresh.1,fresh.2⟩

theorem projects (prior : e.hated) (reply : e.incoming true) :
    e.harm.intends ∧ e.help.intends ∧ e.answer.love e.c.object () ∧
      ¬ 0 < e.d.response.pain := by
  have mine := (echoOfLove e.d _ _ e.who reply e.r e.clear e.unearned).1
  have glad := (e.d.depicted.direction e.d.shown).2.2.1.mp reply.1
  have act := rehearsedApproval e.d Nat.zero_lt_one e.help.means e.help.back true glad e.receptive e.help.route
  have help := e.help.intention act
  have harm := e.projectHarm prior
  exact ⟨harm,help,mine,fun hurt =>
    Nat.lt_asymm ((e.d.own.direction e.d.received).2.2.1.mp mine.1)
      ((e.d.own.direction e.d.received).2.2.2.mp hurt)⟩

theorem contest (prior : e.hated) (reply : e.incoming true) :
    e.harm.intends ∧ e.help.intends ∧ e.after.love e.c.object true ∧
    (e.erased ↔ e.old.pain < e.d.response.joy ∧ ¬ e.reminder) ∧
    (e.prevailing true ↔ e.old.pain ≤ e.d.response.joy) := by
  obtain ⟨harm,help,mine,notHurt⟩ := e.projects prior reply
  have pain : 0 < e.old.pain := prior.1
  have pure : e.old.joy = 0 := by
    simp only [old,Scene.transition] at pain ⊢
    omega
  have clear : e.d.response.pain = 0 := Nat.eq_zero_of_not_pos notHurt
  have rank (a b : Affect) :
      (scale e.sensitivity a).desire ≤ (scale e.sensitivity b).desire ↔ a.desire ≤ b.desire := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (scaledDesire e.active _ _ lt)
    · intro le
      simp only [scale,desire,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ le
  have left : e.prevailing false ↔ e.d.response.joy ≤ e.old.pain := by
    have test : e.force true ≤ e.force false ↔ e.d.response.joy ≤ e.old.pain := by
      simp only [force,ite_true,Bool.false_eq_true,ite_false,rank]
      simp only [desire,pure,clear,Nat.add_zero,Nat.zero_add]
    refine ⟨fun h => test.mp (h.2 true help),fun h => ⟨harm,?_⟩⟩
    rintro (_|_) _
    · exact Nat.le_refl _
    · exact test.mpr h
  have right : e.prevailing true ↔ e.old.pain ≤ e.d.response.joy := by
    have test : e.force false ≤ e.force true ↔ e.old.pain ≤ e.d.response.joy := by
      simp only [force,ite_true,Bool.false_eq_true,ite_false,rank]
      simp only [desire,pure,clear,Nat.add_zero,Nat.zero_add]
    refine ⟨fun h => test.mp (h.2 false harm),fun h => ⟨help,?_⟩⟩
    rintro (_|_) _
    · exact test.mpr h
    · exact Nat.le_refl _
  refine ⟨harm,help,⟨⟨rfl,mine.1⟩,mine.2⟩,?_,right⟩
  have first : e.after.hate e.c.object false ↔ e.prevailing false ∨ e.reminder :=
    e.retained prior _
  refine ⟨fun none => ⟨Nat.lt_of_not_ge fun le =>
    none ⟨false,first.mpr (Or.inl (left.mpr le))⟩,
    fun cue => none ⟨false,first.mpr (Or.inr cue)⟩⟩,?_⟩
  rintro ⟨strong,quiet⟩ ⟨(_|_),h⟩
  · exact (first.mp h).elim (fun yes => Nat.not_lt_of_ge (left.mp yes) strong) quiet
  · have hurt : 0 < e.d.response.pain := h.1
    omega

theorem reminded (prior : e.hated) (reply : e.incoming true)
    {t : Nat} {cue : e.c.a.Entity} (before : t < e.now)
    (stored : e.episode t cue ∧ e.episode t e.c.event)
    (recurs : II.Trace e.episode e.exclude e.now cue) :
    e.after.love e.c.object true ∧ e.after.hate e.c.object false :=
  ⟨(e.contest prior reply).2.2.1,(e.retained prior _).mpr
    (Or.inr ((pairedMemory before stored).1 recurs))⟩

end Exchange

open Classical in
theorem scaledExchange (e : Exchange X Y) (prior : e.hated) :
    (e.incoming false →
      properPart e.former ((e.recorded True).hate e.c.object) ∧
      e.old.pain < (e.old.add e.d.response).pain) ∧
    (e.incoming true →
      (∃ x, e.who x ∧ seeks (attributed x e.c.viewer.body e.d.response)) ∧
      e.harm.intends ∧ e.help.intends ∧ e.after.love e.c.object true ∧
      (e.erased ↔ e.old.pain < e.d.response.joy ∧ ¬ e.reminder) ∧
      (e.prevailing true ↔ e.old.pain ≤ e.d.response.joy)) := by
  constructor
  · intro reply
    have h := e.intensified prior reply
    exact ⟨h.2.1,h.2.2.1⟩
  · intro reply
    have glad := (e.d.depicted.direction e.d.shown).2.2.1.mp reply.1
    have self := ((withCausesIff _ _ _ true).mp reply).2
    exact ⟨⟨_,self,(rehearsedCredit e.d _ _).1.mpr ⟨rfl,glad⟩⟩,e.contest prior reply⟩

theorem erasure (e : Exchange X Y) (prior : e.hated) (reply : e.incoming true)
    (strong : e.old.pain < e.d.response.joy) (quiet : ¬ e.reminder) :
    e.erased ∧ e.after.love e.c.object true := by
  obtain ⟨_,_,_,returned,removed,_⟩ := (scaledExchange e prior).2 reply
  exact ⟨removed.mpr ⟨strong,quiet⟩,returned⟩

end Ethica.Proofs.III
