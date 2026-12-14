import Ethica.Proofs.Overcoming
import Ethica.Proofs.Esteem
import Ethica.Proofs.Strength

namespace Ethica.Proofs.III

open PartIII Affect Recruitment

variable {X Y M : Type} {e : Exchange X Y}

namespace Exchange

variable (e : Exchange X Y)

/-- The two endpoint repertoires for a friendly encounter starting
without hatred match the displayed encounter in III.41. -/
def matching (finish : X) :=
  e.c.a.events e.c.a.neutral = e.d.start ∧ e.c.a.events finish = e.d.finish ∧
  e.c.a.mental = e.d.own.a.mental

theorem baseline (finish : X) (fit : e.matching finish) :
    (e.c.transition e.c.a.neutral finish).joy = e.d.response.joy := by
  have count (x : X) := equalCapacity e.c.a.ground _ (e.c.a.reports x)
    (e.c.a.countBody x) (e.c.a.countMind x)
  rw [e.d.amounts.2]
  simp only [Scene.transition,Measures.mind,← count,fit.1,fit.2.1,fit.2.2]

end Exchange

/-- Both projects concern this exchange. Each exertion may bring
several features to mind. A feature can belong to both projects.
The counts are checked against the sets of recruited acts. -/
structure Contest (e : Exchange X Y) (M : Type) where
  finish : X
  fit : e.matching finish
  acts : Recruitment e.c M
  production : I.Production e.c.a.frame
  laws : Embodiment acts.life acts.order production
  mark : Bool → M → e.c.a.Entity → Prop
  power : Bool → Nat
  count : ∀ b, Capacity (acts.engaged b (if b then finish else e.c.option true)) (power b)

namespace Contest

variable (k : Contest e M)

def prevails (b : Bool) :=
  e.engaged b ∧ ∀ alt, e.engaged alt → k.power alt ≤ k.power b

def rehearses (b : Bool) (x : e.c.a.Entity) :=
  ∃ a, k.acts.engaged b (if b then k.finish else e.c.option true) a ∧ k.mark b a x

def paired (b : Bool) :=
  ∃ x t, k.rehearses b x ∧ t < e.now ∧ e.episode t x ∧ e.episode t e.c.event

def cues (live : Bool → Prop) (x : e.c.a.Entity) :=
  II.Trace e.episode e.exclude e.now x ∨ ∃ b, live b ∧ k.rehearses b x

/-- Probe the past record at the current cues. The probe supplies
no injury of its own. It can recall the earlier one by III.15. -/
def probeHurt (live : Bool → Prop) := stirred (fun t => Sum.elim (e.episode t) (e.episode t)) e.now (k.cues live) e.c.event
def replay := k.probeHurt k.prevails
def state := e.recorded k.replay
def erased := ¬ ∃ b, k.state.hate e.c.object b

theorem probeIff (live : Bool → Prop) : k.probeHurt live ↔ e.reminder ∨ ∃ b, live b ∧ k.paired b := by
  rw [probeHurt,(featureHistory _ _ _ _).1]
  constructor
  · rintro ⟨x,t,tr|⟨b,win,active⟩,lt,seen,hurt⟩
    · exact Or.inl ((pairedMemory lt ⟨seen,hurt⟩).1 tr)
    · exact Or.inr ⟨b,win,x,t,active,lt,seen,hurt⟩
  · rintro (⟨x,tr,stored⟩|⟨b,win,x,t,active,lt,seen,hurt⟩)
    · obtain ⟨t,lt,seen,hurt⟩ := storedBefore stored
      exact ⟨x,t,Or.inl tr,lt,seen,hurt⟩
    · exact ⟨x,t,Or.inr ⟨b,win,active⟩,lt,seen,hurt⟩

theorem replayIff : k.replay ↔ e.reminder ∨ ∃ b, k.prevails b ∧ k.paired b :=
  k.probeIff k.prevails

theorem outcomes (prior : e.hated) (reply : e.incoming true) :
    k.state.love e.c.object true ∧
    (∀ b, k.prevails b ↔ k.power (!b) ≤ k.power b) ∧
    (k.erased ↔ ¬ e.reminder ∧
      (k.paired false → k.power false < k.power true) ∧
      (k.paired true → k.power true < k.power false)) := by
  obtain ⟨harm,help,love,no⟩ := e.projects prior reply
  have engaged (b : Bool) : e.engaged b := by cases b; exact harm; exact help
  have test (b : Bool) : k.prevails b ↔ k.power (!b) ≤ k.power b := by
    refine ⟨fun h => h.2 _ (engaged _),fun le => ⟨engaged b,?_⟩⟩
    intro other _
    cases b <;> cases other <;> first | exact Nat.le_refl _ | exact le
  have old : k.state.hate e.c.object false ↔ k.replay := e.retained prior _
  refine ⟨⟨⟨rfl,love.1⟩,love.2⟩,test,?_⟩
  have clear : k.erased ↔ ¬ k.replay := by
    refine ⟨fun gone memory => gone ⟨false,old.mpr memory⟩,?_⟩
    rintro quiet ⟨(_|_),bad⟩
    · exact quiet (old.mp bad)
    · exact no bad.1
  rw [clear,k.replayIff]
  simp only [Bool.exists_bool,test,Bool.not_true,Bool.not_false,not_or,
    Classical.not_and_iff_not_or_not,Nat.not_le]
  grind

/-- Common units are unnecessary. Under separation count each
crossed test once in the corresponding direction. -/
def distinct := ∀ b, k.acts.separate b (if b then k.finish else e.c.option true)

theorem amounts (prior : e.hated) (reply : e.incoming true) (sep : k.distinct) :
    k.power false = span e.c false (e.c.option true) ∧
    k.power true = span e.c true k.finish := by
  have joy : 0 < e.d.response.joy := (e.projects prior reply).2.2.1.1
  rw [← e.baseline k.finish k.fit] at joy
  have exactCount (b : Bool) (pos : 0 < e.c.magnitude b (if b then k.finish else e.c.option true)) :
      k.power b = span e.c b (if b then k.finish else e.c.option true) := by
    have acts := k.acts.measure k.laws b _ pos (fun _ => e.retreat) (sep b)
    exact Nat.le_antisymm (acts.2 _ (k.count b).1) ((k.count b).2 _ acts.1)
  exact ⟨exactCount false prior.1,exactCount true joy⟩

/-- Against a given hostile effort, a larger friendly joy can
break a tie precisely by recruiting a new useful response. -/
theorem breaksTie (prior : e.hated) (reply : e.incoming true) (earlier : X)
    (joy : 0 < e.c.magnitude true earlier)
    (more : e.c.magnitude true earlier < e.c.magnitude true k.finish)
    (tie : Capacity (k.acts.engaged true earlier) (k.power false)) :
    ¬ k.prevails false ↔ k.acts.fresh true earlier k.finish := by
  have step := recruitmentCount k.acts k.laws true earlier k.finish joy more (by simp) tie (k.count true)
  rw [(k.outcomes prior reply).2.1 false,Bool.not_false,Nat.not_le,step.2]

/-- A way of carrying out each helpful act can bring several
features to mind. The hostile project is left unchanged. -/
def usingCues (way : M → e.c.a.Entity → Prop) : Contest e M := { k with
  mark := fun b => if b then way else k.mark false }

def admissible (menu : M → (e.c.a.Entity → Prop) → Prop)
    (way : M → e.c.a.Entity → Prop) :=
  ∀ a, k.acts.engaged true k.finish a → menu a (way a)

def safe (view : e.c.a.Entity → Prop) :=
  ∀ x t, view x → t < e.now → e.episode t x → ¬ e.episode t e.c.event

theorem safeIff (way : M → e.c.a.Entity → Prop) :
    ¬ (k.usingCues way).paired true ↔
      ∀ a, k.acts.engaged true k.finish a → safe (e := e) (way a) := by
  constructor
  · intro none a act x t hit past seen injury
    exact none ⟨x,t,⟨a,act,hit⟩,past,seen,injury⟩
  · rintro all ⟨x,t,⟨a,act,hit⟩,past,seen,injury⟩
    exact all a act x t hit past seen injury

/-- "Can be destroyed" with the friendly effort strictly stronger.
A separate choice is allowed for each act. Every way may be a
whole bundle of cues. The menu need not offer a safe alternative. -/
theorem possible (prior : e.hated) (reply : e.incoming true)
    (strong : k.power false < k.power true) (menu : M → (e.c.a.Entity → Prop) → Prop) :
    (∃ way, k.admissible menu way ∧ (k.usingCues way).erased) ↔
      ¬ e.reminder ∧ ∀ a, k.acts.engaged true k.finish a →
        ∃ view, menu a view ∧ safe (e := e) view := by
  classical
  constructor
  · rintro ⟨way,allowed,gone⟩
    have h := ((k.usingCues way).outcomes prior reply).2.2.mp gone
    have no := (k.safeIff way).mp fun hit => Nat.lt_asymm strong (h.2.2 hit)
    exact ⟨h.1,fun a act => ⟨way a,allowed a act,no a act⟩⟩
  · rintro ⟨quiet,options⟩
    let way := fun a => if h : k.acts.engaged true k.finish a then
      Classical.choose (options a h) else fun _ => False
    have ok (a) (h : k.acts.engaged true k.finish a) :
        menu a (way a) ∧ safe (e := e) (way a) := by
      simp only [way,dite_eq_left h]
      exact Classical.choose_spec (options a h)
    have no := (k.safeIff way).mpr fun a h => (ok a h).2
    exact ⟨way,fun a h => (ok a h).1,((k.usingCues way).outcomes prior reply).2.2.mpr
      ⟨quiet,fun _ => strong,fun hit => (no hit).elim⟩⟩

end Contest

open Classical in
/-- III.43. The hostile reply adds a second episode when the first
persists. A loving reply sets up rival efforts. Which of their cues
recalls the injury is independent of how many acts each recruits. -/
theorem rehearsedReply (e : Exchange X Y) (prior : e.hated) :
    (e.incoming false →
      properPart e.former ((e.recorded True).hate e.c.object) ∧
      e.old.pain < (e.old.add e.d.response).pain) ∧
    (e.incoming true →
      (∃ x, e.who x ∧ seeks (attributed x e.c.viewer.body e.d.response)) ∧
      e.harm.intends ∧ e.help.intends ∧
      ∀ {M : Type} (k : Contest e M),
        k.state.love e.c.object true ∧
        (k.erased ↔ ¬ e.reminder ∧
          (k.paired false → k.power false < k.power true) ∧
          (k.paired true → k.power true < k.power false)) ∧
        (k.distinct → k.power false = span e.c false (e.c.option true) ∧
          k.power true = span e.c true k.finish) ∧
        (∀ earlier, 0 < e.c.magnitude true earlier →
          e.c.magnitude true earlier < e.c.magnitude true k.finish →
          Capacity (k.acts.engaged true earlier) (k.power false) →
          (¬ k.prevails false ↔ k.acts.fresh true earlier k.finish)) ∧
        (k.power false < k.power true → ∀ menu,
          (∃ way, k.admissible menu way ∧ (k.usingCues way).erased) ↔
            ¬ e.reminder ∧ ∀ a, k.acts.engaged true k.finish a →
              ∃ view, menu a view ∧ Contest.safe (e := e) view)) := by
  constructor
  · intro reply
    have h := e.intensified prior reply
    exact ⟨h.2.1,h.2.2.1⟩
  · intro reply
    have glad := (e.d.depicted.direction e.d.shown).2.2.1.mp reply.1
    have self := ((withCausesIff _ _ _ true).mp reply).2
    obtain ⟨harm,help,_⟩ := e.projects prior reply
    refine ⟨⟨_,self,(rehearsedCredit e.d _ _).1.mpr ⟨rfl,glad⟩⟩,harm,help,?_⟩
    intro M k
    have h := k.outcomes prior reply
    exact ⟨h.1,h.2.2,k.amounts prior reply,k.breaksTie prior reply,k.possible prior reply⟩

namespace Contest

variable (k : Contest e M)

theorem victory (prior : e.hated) (reply : e.incoming true)
    (strong : k.power false < k.power true) :
    k.state.love e.c.object true ∧ (k.erased ↔ ¬ e.reminder ∧ ¬ k.paired true) := by
  obtain ⟨love,gone,_⟩ := ((rehearsedReply e prior).2 reply).2.2.2 k
  rw [gone]
  exact ⟨love,fun h => ⟨h.1,fun hit => Nat.lt_asymm strong (h.2.2 hit)⟩,
    fun h => ⟨h.1,fun _ => strong,fun hit => (h.2 hit).elim⟩⟩

end Contest

end Ethica.Proofs.III
