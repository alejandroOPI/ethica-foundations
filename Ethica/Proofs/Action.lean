import Ethica.Proofs.Reconciliation

namespace Ethica.Proofs.IV

open PartIII

variable {S O V X A W T H Rule Move N : Type}
  {world : World X} {f : I.Frame X A W} {p : I.Production f}
  {o : I.Order f H Rule} {l : III.Life world T Move}

/-- Hold the question and the rule translating answers into
actions fixed. An active judgment of that very question is much
more restrictive than a different reason for the same motion. -/
def sameReason (j : II.Judgment S O V) (act : V → Move) (s : S) :=
  ∃ k : II.Judgment S S V, III.Active k ∧ k.reality = j.reality ∧
    act (k.interpret (k.signal s)) = act (j.interpret (j.signal s))

theorem sameReasonIff (j : II.Judgment S O V) (act : V → Move) (s : S) :
    sameReason j act s ↔ act (j.reality s) = act (j.interpret (j.signal s)) := by
  constructor
  · rintro ⟨k,active,same,result⟩
    have right : k.interpret (k.signal s) = k.reality s := II.supportedTruth _ ((III.reportIff k).1.mp active) s
    rwa [right,same] at result
  · intro result
    exact ⟨⟨id,j.reality,j.reality,fun t => ⟨t,rfl,rfl⟩⟩,
      ⟨j.reality,fun _ => rfl⟩,rfl,result⟩

theorem correctionChanges (j : II.Judgment S O V) (passion : III.Passive j)
    (act : V → Move) (separates : Function.Injective act) :
    ∃ s, ¬ sameReason j act s := by
  obtain ⟨s,wrong⟩ := (II.reportError j).mpr ((III.reportIff j).2.mp passion)
  exact ⟨s,fun same => wrong (separates ((sameReasonIff j act s).mp same)).symm⟩

def initialView (j : II.Judgment S O V) := pool j.signal (fun _ => (none : Option V))

def informed (j : II.Judgment S O V) := pool j.signal (fun s => some (j.reality s))

/-- A motor task may require many independent discriminations.
The domain of the requirement function is the bodily movement. -/
def controls (needs : Move → (S → Prop) → Prop) (view : S → O) (a : Move) :=
  ∀ q, needs a q → Run view q

/-- Read this as a comparison of capacities, without deciding
which task the agent will take up. -/
theorem transferIff (a : Move) (before after : S → O) :
    (∀ needs : Move → (S → Prop) → Prop, controls needs before a → controls needs after a) ↔
    Refines after before := by
  constructor
  · intro transfer s t same
    let q := fun u => before s = before u
    have possible : controls (fun _ r => r = q) before a := by
      rintro _ rfl
      exact .read (fun v => before s = v)
    have known := (executable _ _).mp (transfer _ possible q rfl)
    exact Eq.mp (known s t same) rfl
  · intro refines needs can q required
    exact (executable _ _).mpr fun s t same =>
      (executable _ _).mp (can q required) s t (refines s t same)

variable (d : III.Dynamics l o N) (x : X)

/-- A different practical question. Is this occasion open to me,
and can I continue exercising my power after taking it? -/
def sustains (state : S → T) (available : Option X → S → Prop)
    (c : Option X) (a : Move) (s : S) :=
  available c s ∧ III.Continues d x (d.essence x) (l.step (state s) a)

noncomputable def pursue (k : II.Judgment S O Prop) (a : Move) (s : S) : Option Move := by
  classical
  exact if k.interpret (k.signal s) then some a else none

theorem pursueIff (k : II.Judgment S O Prop) (a : Move) (s : S) :
    pursue k a s = some a ↔ k.interpret (k.signal s) := by
  unfold pursue
  split <;> simp [*]

/-- The rule attempts the specific movement exactly on a positive
verdict. This keeps the movement and the external circumstances fixed.
The reason need not reproduce an earlier mistaken assessment. -/
def rationalRoute (state : S → T) (available : Option X → S → Prop)
    (needs : Move → (S → Prop) → Prop) (view : S → O) (s : S)
    (c : Option X) (a : Move) :=
  III.Plan d (d.essence x) (.can a) ∧ III.Exertion d x c a ∧
  controls needs view a ∧
  ∃ k : II.Judgment S O Prop, k.signal = view ∧ k.reality = sustains d x state available c a ∧
    III.Active k ∧ ¬ III.Passive k ∧ pursue k a s = some a ∧
    ∀ t, pursue k a t = some a ↔ sustains d x state available c a t

/-- A passive judgment selects the occasion (alone or with a
partner). Compare the subject's own contribution, independently of
the consequences produced by the partner or by outside interference. -/
theorem routeIff (b : III.Embodiment l o p)
    (j : II.Judgment S O V) (passion : III.Passive j)
    (state : S → T) (alive : ∀ s, l.alive x (state s))
    (available : Option X → S → Prop) (needs : Move → (S → Prop) → Prop)
    (select : V → Option X) :
    adds (initialView j) (informed j) ∧
    ∀ s, let c := select (j.interpret (j.signal s))
         let a := d.response (d.essence x) c
         available c s → controls needs (initialView j) a →
         (rationalRoute d x state available needs (informed j) s c a ↔
           Run (informed j) (available c)) := by
  have power := benefitOfExchange j.signal j.reality ((III.reportIff j).2.mp passion)
  refine ⟨power,?_⟩
  intro s c a ready able
  have striving := (III.strivingProfile d b x _).mpr rfl
  have exert : III.Exertion d x c a := (striving.2.2 c a).mp rfl
  have equal : sustains d x state available c a = available c := by
    funext t
    exact propext ⟨And.left,fun yes => ⟨yes,(III.continuesProfile d b _ _ _).mpr
      ⟨exert.2.2 _ (alive t),rfl⟩⟩⟩
  constructor
  · rintro ⟨_,_,_,k,signal,truth,active,_⟩
    rw [← equal,← truth,← signal]
    exact ((rationalQuestions k.signal k.signal).1 _).mpr (((rationalSurvival l k x a).mp ⟨active,exert.2.1⟩).1)
  · intro can
    rw [← equal] at can ready
    have knows := ((rationalQuestions (initialView j) (informed j)).1 _).mp can
    obtain ⟨_,k,signal,reality,act,yes,_⟩ := (III.judgedIff _ _ _).mpr ⟨ready,knows⟩
    refine ⟨.attempt c,exert,fun q required => power.1 q (able q required),
      k,signal,reality,act,fun h => (III.reportIff k).2.mp h ((III.reportIff k).1.mp act),
      (pursueIff _ _ _).mpr (by rwa [signal]),?_⟩
    intro t
    rw [pursueIff,← reality]
    exact iff_of_eq (II.supportedTruth k ((III.reportIff k).1.mp act) t)

/-- The improved assessment settles the circumstances required
to act. A distinction between two opportunities cannot depend on
a third fact still hidden from this assessment. -/
theorem p59 (b : III.Embodiment l o p)
    (j : II.Judgment S O V) (passion : III.Passive j)
    (state : S → T) (alive : ∀ s, l.alive x (state s))
    (available : Option X → S → Prop) (needs : Move → (S → Prop) → Prop)
    (visible : ∀ c s t, j.signal s = j.signal t → j.reality s = j.reality t →
      available c s → available c t) :
    adds (initialView j) (informed j) ∧
    ∀ (select : V → Option X) (s : S), let c := select (j.interpret (j.signal s))
                                      let a := d.response (d.essence x) c
                                      available c s → controls needs (initialView j) a →
                                      rationalRoute d x state available needs (informed j) s c a := by
  have result := routeIff d x b j passion state alive available needs
  refine ⟨(result (fun _ => none)).1,?_⟩
  intro select s c a openNow able
  apply ((result select).2 s openNow able).mpr
  apply ((rationalQuestions (initialView j) (informed j)).1 _).mpr
  intro u v same
  have signal := congrArg Prod.fst same
  have reality := Option.some.inj (congrArg Prod.snd same)
  exact propext ⟨visible c u v signal reality,visible c v u signal.symm reality.symm⟩

end Ethica.Proofs.IV
