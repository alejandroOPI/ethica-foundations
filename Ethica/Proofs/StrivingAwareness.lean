import Ethica.Proofs.Striving

namespace Ethica.Proofs.III

open PartIII

variable {X A W H T S Rule Move N V : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move} {i : II.Ideas f} {m : II.Mind i}
  (d : Dynamics l o N)

/-- The same power can continue to operate at every finite stage
under any succession of partners, in the absence of interference. -/
def Continues (x : X) (n : N) (s : S) :=
  Striving d x n ∧ ∀ partners : Nat → Option X, ∃ path : Nat → S, path 0 = s ∧
    ∀ k, l.alive x (path k) ∧
      path (k+1) = l.step (path k) (d.response n (partners k))

/-- Indefinite operation depends on the prescription, even if
two distinct candidates name the same prescription. -/
theorem continuesProfile (b : Embodiment l o p) (x : X) (n : N) (s : S) :
    Continues d x n s ↔ l.alive x s ∧ d.response n = d.response (d.essence x) := by
  constructor
  · rintro ⟨striving, extendsFor⟩
    obtain ⟨path, start, steps⟩ := extendsFor (fun _ => none)
    exact ⟨start ▸ (steps 0).1, (strivingProfile d b x n).mp striving⟩
  · rintro ⟨live, same⟩
    have striving := (strivingProfile d b x n).mpr same
    refine ⟨striving, fun partners => ?_⟩
    obtain ⟨path, acts, start, steps⟩ := unimpededMoves d b.ground b.real x s live partners
    refine ⟨path, start, fun k => ⟨(steps k).1, ?_⟩⟩
    rw [(striving.2.2 _ _).mpr (steps k).2.2]
    exact (steps k).2.1

theorem continuesIff (b : Embodiment l o p) (unique : Distinguishes d)
    (x : X) (n : N) (s : S) :
    Continues d x n s ↔ l.alive x s ∧ n = d.essence x := by
  rw [continuesProfile d b]
  exact and_congr_right fun _ => ⟨unique x n,congrArg d.response⟩

variable (e : II.Experience m T) (state : T → S)

def Recognizes (signal : T → X → Prop) (n : N) :=
  II.KnowsFrom signal e.here (fun t => Continues d m.mind n (state t))

/-- An exact test of the reflective evidence. No rule asserting
consciousness of a particular act is assumed. -/
theorem awarenessIff (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) (n : N) :
    Recognizes d e state (II.Reflection e) n ↔
    (∃ a, II.Evidence e m.body a ∧ II.Reflection e e.here (i.idea (i.idea a))) ∧
      d.response n = d.response (d.essence m.mind) := by
  rw [← II.selfReport e b.ground c locality remove]
  constructor
  · intro known
    have result (t) (same : II.Reflection e e.here = II.Reflection e t) :=
      (continuesProfile d b _ _ _).mp (known t same)
    exact ⟨fun t same => (live t).mpr (result t same).1, (result e.here rfl).2⟩
  · rintro ⟨self, eq⟩ t same
    exact (continuesProfile d b _ _ _).mpr ⟨(live t).mp (self t same), eq⟩

theorem awarenessMoves (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) (affected : ∃ a, m.event m.body a)
    (j : II.Judgment T (X → Prop) V) (signal : j.signal = II.Reflection e) :
    (II.Adequate j → Active j) ∧ (¬ II.Adequate j → Passive j) ∧
    (∀ n, Recognizes d e state j.signal n ↔ d.response n = d.response (d.essence m.mind)) ∧
    ∀ answer, II.Candidates j (j.signal e.here) answer →
      ∃ t, j.signal e.here = j.signal t ∧ j.reality t = answer ∧
        Continues d m.mind (d.essence m.mind) (state t) := by
  obtain ⟨a, event⟩ := affected
  obtain ⟨seen, reported, reflected⟩ := II.reflectionReport e b.ground event
  have evidence : II.Evidence e m.body a := by
    refine ⟨event, e.own a event, seen, reported, ?_⟩
    simp only [II.IdeaOrder, i.faithful]
    exact b.ground.cognition _ _ (e.own a event)
  have exactly (n) : Recognizes d e state j.signal n ↔ d.response n = d.response (d.essence m.mind) := by
    rw [signal, awarenessIff d e state b live c locality remove]
    exact ⟨And.right, fun eq => ⟨⟨a, evidence, reflected⟩, eq⟩⟩
  refine ⟨(reportIff j).1.mpr, (reportIff j).2.mpr, exactly, ?_⟩
  rintro answer ⟨t, same, eq⟩
  exact ⟨t, same.symm, eq, ((exactly _).mpr rfl) t same.symm⟩

/- Interpretations of a causal rule can vary across epistemic
alternatives. Keep the same subject, life test and order throughout. -/
variable (family : T → Dynamics l o N)

def actualResponse (t : T) := (family t).response ((family t).essence m.mind)

/-- In each compatible case I have a continuing power. -/
def awareOfEffort :=
  II.KnowsFrom (II.Reflection e) e.here
    (fun t => ∃ n, Continues (family t) m.mind n (state t))

/-- There is one prescription of actions I can identify as mine. -/
def awareOfWhich :=
  ∃ r, II.KnowsFrom (II.Reflection e) e.here
    (fun t => Continues (profiles (family t)) m.mind r (state t))

theorem awarenessOfEffort (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t)) :
    awareOfEffort e state family ↔ II.SelfKnowledge e := by
  constructor
  · intro known t same
    obtain ⟨_,continues⟩ := known t same
    exact (live t).mpr ((continuesProfile (family t) b _ _ _).mp continues).1
  · intro self t same
    exact ⟨_,(continuesProfile (family t) b _ _ _).mpr ⟨(live t).mp (self t same),rfl⟩⟩

/-- For awareness that there is striving, the positive direction
of II.23 suffices. Neither removal of the body nor a ban on extra
information in the signal is needed. -/
theorem effortFromEvent (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) {a : X} (event : m.event m.body a) :
    awareOfEffort e state family := by
  apply (awarenessOfEffort e state family b live).mpr
  intro t same
  have seen := (II.reflectionReport e b.ground event).2.2
  rw [same] at seen
  obtain ⟨y,report,eq⟩ := seen
  have id : y = i.idea a := by simpa only [i.faithful] using congrArg i.object eq
  subst y
  exact ((II.unitedPresence e b.ground c).1.2.2 t).mpr
    (e.source _ _ _ ((e.report _ _).mp report) (e.own _ event))

/-- Exchanging the existential quantifier and knowledge has a precise
cost. The whole disposition must be fixed by the present evidence. -/
theorem recognitionCost (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t)) :
    awareOfWhich e state family ↔ awareOfEffort e state family ∧
      ∀ t, II.Reflection e e.here = II.Reflection e t →
        actualResponse (m := m) family e.here = actualResponse (m := m) family t := by
  rw [awarenessOfEffort e state family b live]
  constructor
  · rintro ⟨r,known⟩
    have atEach (t) (same : II.Reflection e e.here = II.Reflection e t) :
        l.alive m.mind (state t) ∧ r = actualResponse (m := m) family t :=
      (continuesProfile (profiles (family t)) b _ _ _).mp (known t same)
    exact ⟨fun t same => (live t).mpr (atEach t same).1,
      fun t same => (atEach _ rfl).2.symm.trans (atEach t same).2⟩
  · rintro ⟨self,stable⟩
    exact ⟨actualResponse (m := m) family e.here,fun t same =>
      (continuesProfile (profiles (family t)) b _ _ _).mpr
        ⟨(live t).mp (self t same),stable t same⟩⟩

/-- The judgment is specifically about the mind's own disposition.
Global passivity is compatible with local certainty. The criterion
for identifying this disposition concerns this particular signal. -/
theorem ideaOfPower (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) {a : X} (event : m.event m.body a)
    (j : II.Judgment T (X → Prop) (Option X → Move))
    (signal : j.signal = II.Reflection e) (about : j.reality = actualResponse (m := m) family) :
    awareOfEffort e state family ∧
    (awareOfWhich e state family ↔ ¬ II.CanDoubt j e.here) ∧
    (Active j → awareOfWhich e state family) ∧
    (¬ awareOfWhich e state family → Passive j) := by
  have every := effortFromEvent e state family b live c event
  have criterion : awareOfWhich e state family ↔ II.ClearAt j e.here := by
    rw [recognitionCost e state family b live,and_iff_right every]
    unfold II.ClearAt
    rw [signal,about]
  refine ⟨every,criterion.trans ⟨fun clear => ((II.certaintyReport j _).mp clear).2.1,?_⟩,
    fun active => criterion.mpr ((reportIff j).1.mp active e.here),
    fun no => (reportIff j).2.mpr fun clear => no (criterion.mpr (clear e.here))⟩
  intro no t same
  have answer (u) (eq : j.signal e.here = j.signal u) :
      j.reality u = j.interpret (j.signal e.here) :=
    Classical.byContradiction fun ne => no ⟨_,⟨u,eq.symm,rfl⟩,ne⟩
  exact (answer _ rfl).trans (answer t same).symm

end Ethica.Proofs.III
