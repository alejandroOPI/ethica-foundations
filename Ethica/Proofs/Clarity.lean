import Ethica.Proofs.Conatus

namespace Ethica.Proofs.V

open PartII

variable {S O R K V B X A W : Type} {f : I.Frame X A W} {i : II.Ideas f} {m : II.Mind i}

/-- What questions about the form of a mental act are available?
The questions concern the content, independently of the evidence. -/
def separatesForm (test : K → V → Prop) :=
  ∀ u v, (∀ k, test k u ↔ test k v) → u = v

def clearAbout (view : S → R) (content : S → V) (test : K → V → Prop) :=
  ∀ k, Determines view (fun s => test k (content s))

/-- V.3. The idea of the affect is considered under thought alone.
It draws on the current mental report, and the questions answered
about it distinguish complete forms. Every formerly unresolved
pair for this very content is now distinguished. -/
theorem clearReport (j : II.Judgment S O V) (reflection : S → R) (test : K → V → Prop)
    (internal : Determines j.signal reflection) (full : separatesForm test)
    (clear : clearAbout reflection j.reality test) :
    III.Active j ∧ ¬ III.Passive j ∧
      ∀ s t, j.reality s ≠ j.reality t → j.signal s ≠ j.signal t := by
  have adequate : II.Adequate j := by
    intro s t same
    exact full _ _ (fun k => iff_of_eq (clear k s t (internal s t same)))
  have status := III.reportIff j
  exact ⟨status.1.mpr adequate, fun passion => status.2.mp passion adequate,
    fun s t diff eq => diff (adequate s t eq)⟩

/-- The former version is a specialization to a direct, adequate
report and all identity questions. -/
theorem activeOfClear (j : II.Judgment S O V) (clear : II.Adequate j) :
    III.Active j ∧ ¬ III.Passive j := by
  obtain ⟨act, no, _⟩ := clearReport j j.signal Eq (fun _ _ => id)
    (fun u _ same => (same u).mp rfl) (fun k s t same => congrArg (Eq k) (clear s t same))
  exact ⟨act, no⟩

/-- Compare a passion and a later understanding of the very same
content. No monotonicity about unrelated judgments is needed. -/
theorem cessation (prior : II.Judgment S B V) (j : II.Judgment S O V)
    (was : III.Passive prior) (same : prior.reality = j.reality)
    (reflection : S → R) (test : K → V → Prop)
    (internal : Determines j.signal reflection) (full : separatesForm test)
    (clear : clearAbout reflection j.reality test) :
    III.Active j ∧ ¬ III.Passive j ∧
    (∃ s t, prior.signal s = prior.signal t ∧ prior.reality s ≠ prior.reality t ∧
      j.signal s ≠ j.signal t) ∧ ¬ Determines prior.signal j.signal := by
  obtain ⟨act,no,split⟩ := clearReport j reflection test internal full clear
  obtain ⟨s,t,old,diff⟩ := was
  have new := split s t (same ▸ diff)
  exact ⟨act,no,⟨s,t,old,diff,new⟩, fun fromOld => new (fromOld s t old)⟩

/-- Without fresh evidence, at every finite level of II.21's
reflection a full clear idea is equivalent to prior activity. -/
theorem iterationIff (e : II.Experience m S) (j : II.Judgment S (X → Prop) V)
    (reports : j.signal = e.signal) (n : Nat) (test : K → V → Prop)
    (full : separatesForm test) :
    clearAbout (fun s => II.repeatForm i (e.signal s) n) j.reality test ↔ III.Active j := by
  constructor
  · intro clear
    exact (clearReport j _ _ (by rw [reports]; exact fun s t => (II.sameForm i _ _ n).mpr)
      full clear).1
  · intro active k s t same
    have eq : j.signal s = j.signal t := by rw [reports]; exact (II.sameForm i _ _ n).mp same
    exact congrArg (test k) ((III.reportIff j).1.mp active _ _ eq)

/-- A uniform implication for all two-situation judgments requires
the tests to distinguish forms. Even a constant report suffices
to witness failure when the tests collapse two answers. -/
theorem testCost (test : K → V → Prop) :
    (∀ j : II.Judgment Bool Unit V, clearAbout j.signal j.reality test →
      ¬ III.Passive j) ↔ separatesForm test := by
  constructor
  · intro rule u v agree
    let j : II.Judgment Bool Unit V :=
      ⟨fun _ => (), fun b => if b then v else u, fun _ => u,
        fun _ => ⟨false,rfl,rfl⟩⟩
    have clear : clearAbout j.signal j.reality test := by
      intro k s t _
      cases s <;> cases t
      · rfl
      · exact propext (agree k)
      · exact propext (agree k).symm
      · rfl
    exact Classical.byContradiction fun diff => rule j clear ⟨false,true,rfl,diff⟩
  · exact fun full j clear => (clearReport j _ _ (fun _ _ => id) full clear).2.1

variable {P T : Type}

/-- Ask what follows through the subject's contribution alone.
As in II.35, an answer has to be supported even when the evidence
is insufficient. One possible interpretation affirms whenever a
case compatible with the evidence permits affirmation. -/
def appraisalOf (view : S → O) (q : S → Prop) : II.Judgment S O Prop where
  signal := view
  reality := q
  interpret v := ∃ t, view t = v ∧ q t
  supported s := by
    by_cases yes : ∃ t, view t = view s ∧ q t
    · obtain ⟨t,same,hit⟩ := yes
      exact ⟨t,same.symm,propext ⟨fun _ => hit,fun h => ⟨t,same,h⟩⟩⟩
    · exact ⟨s,rfl,propext ⟨fun h => (yes h).elim,fun h => ⟨s,rfl,h⟩⟩⟩

/-- A second exact cost. Clarity transfers for every affirmative
question precisely when reflection has no private source of evidence. -/
theorem internalCost (view : S → O) (reflection : S → R) :
    (∀ q : S → Prop, Determines reflection q → ¬ III.Passive (appraisalOf view q)) ↔
      Determines view reflection := by
  constructor
  · intro rule s t eq
    have clear := rule (fun w => reflection s = reflection w)
      (fun _ _ same => congrArg (Eq (reflection s)) same)
    exact Classical.byContradiction fun ne =>
      clear ⟨s,t,eq,fun same => ne (Eq.mp same rfl)⟩
  · intro internal q known
    exact (clearReport (appraisalOf view q) reflection Eq internal
      (fun u _ same => (same u).mp rfl)
      (fun k s t eq => congrArg (Eq k) (known s t eq))).2.1

/-- Part III, general definition. An affirmation concerns the body
or a part, expresses a rise or fall, and directs the next thought.
These are features of the mental act, not a history of its causes. -/
structure Affirmation (P T : Type) where
  subject : Option P
  rise : Bool
  toward : T

inductive Question (P T : Type) where
  | concerns (p : Option P)
  | increase
  | directs (t : T)

def ask : Question P T → Affirmation P T → Prop
  | .concerns p, a => a.subject = p
  | .increase, a => a.rise = true
  | .directs t, a => a.toward = t

theorem distinguishes : separatesForm (ask (P := P) (T := T)) := by
  rintro ⟨p,b,t⟩ ⟨q,c,u⟩ same
  have part : q = p := (same (.concerns p)).mp rfl
  have target : u = t := (same (.directs t)).mp rfl
  have rise : b = true ↔ c = true := same .increase
  subst q; subst u
  cases b <;> cases c <;> simp_all

/-- All three kinds of question together are sufficient. -/
theorem clarified (prior : II.Judgment S O (Affirmation P T))
    (now : II.Judgment S R (Affirmation P T))
    (before : III.Passive prior) (same : prior.reality = now.reality)
    (e : II.Experience m S) (mental : Determines now.signal e.signal)
    (clear : clearAbout (II.Reflection e) now.reality ask) :
    III.Active now ∧ ¬ III.Passive now ∧ ¬ Determines prior.signal now.signal := by
  obtain ⟨act,no,_,split⟩ := cessation prior now before same (II.Reflection e) ask
    (fun s t eq => (II.reflectionIff e s t).mpr (mental s t eq)) distinguishes clear
  exact ⟨act,no,split⟩

end Ethica.Proofs.V
