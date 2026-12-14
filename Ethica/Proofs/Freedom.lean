import Ethica.Proofs.Action

namespace Ethica.Proofs.IV

open PartIII PartIV
variable {S O X V : Type}

def choice (value : X → Int) (first second : X) :=
  undominated (fun x => x = first ∨ x = second) value

theorem chooseLarger (value : X → Int) {high low : X} (better : value low < value high)
    (x : X) : choice value high low x ↔ x = high := by
  constructor
  · rintro ⟨rfl | rfl, best⟩
    · rfl
    · exact (best high (Or.inl rfl) ((expands _ _).mpr better)).elim
  · rintro rfl
    refine ⟨Or.inl rfl,?_⟩
    rintro y (rfl | rfl) more
    · exact Int.lt_irrefl _ ((expands _ _).mp more)
    · exact Int.not_lt_of_ge (Int.le_of_lt better) ((expands _ _).mp more)

section PartialDesire

/-- Each context gives the other parts' capacities under either
option. Only one part's response is visible to a local appraisal. -/
def combined (power rest : Bool → Nat) (b : Bool) : Int :=
  whole (power b) (rest b)

def localVerdict (power : Bool → Nat) (b : Bool) (rise : power (!b) < power b) :
    II.Judgment (Bool → Nat) (Bool → Nat) Bool where
  signal _ := power
  reality rest := decide (combined power rest (!b) < combined power rest b)
  interpret report := decide (report (!b) < report b)
  supported _ := by
    refine ⟨power,rfl,?_⟩
    simp [combined,whole,rise]

def failsToTrack (power : Bool → Nat) (b : Bool) (rise : power (!b) < power b) :=
  let j := localVerdict power b rise
  III.Passive j ∧ ¬ III.Active j ∧
  (∃ rest, choice (combined power rest) b (!b) b ∧
    ¬ choice (combined power rest) b (!b) (!b)) ∧
  ((∃ rest, combined power rest b < combined power rest (!b)) ↔ 0 < power (!b))

theorem divided (power : Bool → Nat) (b : Bool) (rise : power (!b) < power b) :
    failsToTrack power b rise := by
  let j := localVerdict power b rise
  let harmed := fun x => if x = b then 0 else power x
  have yes : combined power power (!b) < combined power power b := by
    simp [combined,whole,rise]
  have no : ¬ combined power harmed (!b) < combined power harmed b := by
    simp [combined,whole,harmed]
  have passive : III.Passive j := by
    refine ⟨power,harmed,rfl,?_⟩
    simp only [j,localVerdict,decide_eq_true yes,decide_eq_false no]
    decide
  have pro := chooseLarger (combined power power) (high := b) (low := !b) yes
  refine ⟨passive,fun act => (III.reportIff j).2.mp passive ((III.reportIff j).1.mp act),
    ⟨power,(pro _).mpr rfl,fun chosen => (by cases b <;> decide : (!b) ≠ b)
      ((pro _).mp chosen)⟩,?_,?_⟩
  · rintro ⟨rest,better⟩
    unfold combined whole at better
    omega
  · intro live
    exact ⟨harmed,by simp [combined,whole,harmed,live]⟩

/-- The part may have capacities unaffected by either option. -/
def localPower (c : III.Scene X) (reserve : Nat) (x : Bool) := c.a.events (c.option x) + reserve

theorem p60 (c : III.Scene X) (b : Bool) (motive : c.motive b)
    (baseline : b = true → c.option false = c.a.neutral) :
    (if b then c.affirms else c.denies) ∧
    ∀ reserve, ∃ rise : localPower c reserve (!b) < localPower c reserve b,
      failsToTrack (localPower c reserve) b rise := by
  have response : (if b then c.affirms else c.denies) ∧
      c.a.body (c.option (!b)) < c.a.body (c.option b) := by
    cases b
    · have drop : c.loss ∧ c.restores := motive
      have result := III.reliefOption c drop.1 drop.2
      exact ⟨result.1,(III.parallelScales c.a.toMeasures _ _).1.mpr result.2⟩
    · have high : c.gain := motive
      exact ⟨III.gainOption c high,by simpa only [Bool.not_true,baseline rfl] using
        (show c.a.body c.a.neutral < c.a.body (c.option true) from high)⟩
  refine ⟨response.1,fun reserve => ?_⟩
  have rise : localPower c reserve (!b) < localPower c reserve b :=
    Nat.add_lt_add_right ((III.scaleComparison c.a.bodyScale _ _).mp response.2) reserve
  exact ⟨rise,divided _ _ rise⟩

end PartialDesire

theorem p61 (j : II.Judgment S O Nat) (reason : III.Active j) (resources : S → Nat)
    (feasible : ∀ s, j.reality s ≤ resources s) (s : S) :
    j.interpret (j.signal s) ≤ resources s := by
  have eq : j.interpret (j.signal s) = j.reality s := II.supportedTruth j ((III.reportIff j).1.mp reason) s
  rw [eq]
  exact feasible s

def Appraises (j : II.Judgment S O V) (date : Nat → S) (n : Nat) :=
  j.interpret (j.signal (date n))

theorem p62 (j : II.Judgment S O V) (reason : III.Active j) (date : Nat → S)
    (stable : ∀ n, j.reality (date n) = j.reality (date 0)) (n m : Nat) :
    Appraises j date n = Appraises j date m := by
  have clear := II.supportedTruth j ((III.reportIff j).1.mp reason)
  exact (clear _).trans ((stable n).trans ((stable m).symm.trans (clear _).symm))

theorem p63 (old : S → V) (view : S → O) (s : S) (fear : S → Prop)
    (pain : fear s → III.growth view old s) : ¬ III.activeAffect old view s fear := by
  intro act
  rcases III.activeJudgment old view s fear .pain (fun _ => pain) act with joy | desire
  · cases joy
  · cases desire

/-- The scene supplies the actual appraisal. The judgment concerns
what power the subject possessed before the change. Its signal
records the reflected affection. -/
structure Episode (X S V : Type) where
  scene : III.Scene X
  exp : II.Experience scene.viewer S
  image : S → X
  actual : image exp.here = scene.option true
  represented : PartII.Determines exp.signal image
  prior : II.Judgment S (scene.a.Entity → Prop) V
  report : prior.signal = II.Reflection exp

namespace Episode

variable (u : Episode X S V)

def verdict := evaluates (c := u.scene) u.exp u.image

def loses := u.scene.a.mind (u.scene.option true) < u.scene.a.mind u.scene.a.neutral →
  III.growth u.prior.signal u.prior.reality u.exp.here

def full (s : S) := (u.exp.occurs s u.scene.event, u.image s, u.prior.reality s)

end Episode

theorem p64 (u : Episode X S V) (evil : u.verdict false) (loss : u.loses) :
    ¬ PartII.Determines (II.Reflection u.exp) u.full ∧
    ¬ II.Adequate u.prior ∧ III.Passive u.prior := by
  have pain := (consciousJudgment (c := u.scene) u.exp u.image u.actual u.represented false).mp evil
  obtain ⟨q, before, lost⟩ := (loss pain.2).2
  have lack : ¬ II.Adequate u.prior :=
    fun enough => lost (III.preserves enough u.exp.here q before)
  refine ⟨fun known => lack ?_,lack,(III.reportIff u.prior).2.mpr lack⟩
  intro s t same
  rw [u.report] at same
  exact congrArg (fun p => p.2.2) (known s t same)

def Preferred (value : X → Int) (x y : X) := value y < value x

/-- The same pair of magnitudes can describe two benefits or two
burdens. Compare the rational operations that remain available. -/
theorem p65 (size : X → Int) {large small : X} (rank : size small < size large) (x : X) :
    (choice size large small x ↔ x = large) ∧
    (choice (fun y => -size y) small large x ↔ x = small) :=
  ⟨chooseLarger size rank x,chooseLarger (fun y => -size y) (high := small) (low := large) (by omega) x⟩

theorem p66 (j : II.Judgment S O Int) (reason : III.Active j)
    (later sooner : Nat → S)
    (stable : ∀ n, j.reality (later n) = j.reality (later 0))
    (rise : Appraises j sooner 0 < Appraises j later 0) (n : Nat) :
    let size := fun future : Bool => if future then Appraises j later n else Appraises j sooner 0
    Appraises j sooner 0 < Appraises j later n ∧
      ∀ x, (choice size true false x ↔ x = true) ∧
        (choice (fun b => -size b) false true x ↔ x = false) := by
  intro size
  have better : Appraises j sooner 0 < Appraises j later n := by
    rw [p62 j reason later stable n 0]
    exact rise
  exact ⟨better,fun x => p65 size (large := true) (small := false) better x⟩

theorem p67 (j : II.Judgment S O V) (free : III.Active j)
    (attention : Bool → Nat) (driven : attention true > 0 → III.Passive j)
    (finite : 0 < attention true + attention false) :
    attention true = 0 ∧ 0 < attention false := by
  have no : ¬ 0 < attention true := fun h =>
    (III.reportIff j).2.mp (driven h) ((III.reportIff j).1.mp free)
  omega

theorem p68 {T : Type} (episode : T → Episode X S V)
    (free : ∀ x, III.Active (episode x).prior)
    (pain : ∀ x, (episode x).loses)
    (contrast : ∀ x, (episode x).verdict true → ∃ y, (episode y).verdict false) :
    ∀ x, ¬ (episode x).verdict true ∧ ¬ (episode x).verdict false := by
  have safe (x) (evil : (episode x).verdict false) :=
    (p64 _ evil (pain x)).2.1 ((III.reportIff _).1.mp (free x))
  exact fun x => ⟨fun good => let ⟨y, evil⟩ := contrast x good; safe y evil, safe x⟩

def flip (a : Impulse) : Impulse := ⟨!a.direction, a.force⟩

theorem p69 (risk strength : Impulse) (felt : 0 < risk.force) :
    (Checks strength risk ↔ Checks (flip strength) (flip risk)) ∧
    (Overcomes strength risk ↔ Overcomes (flip strength) (flip risk)) := by
  rw [(opposingImpulses strength risk felt).1, (opposingImpulses (flip strength) (flip risk) felt).1]
  exact ⟨by simp [flip], e4p69 risk strength⟩

theorem p70 (gift debt : Nat) (burden : gift < debt) :
    Preferred (fun accept : Bool => if accept then (gift : Int) - debt else 0) false true :=
  e4p70 gift debt burden

section Reciprocity

open PartIII Affect

variable {Y Z T : Type}

/-- The beneficiary recognizes the giver's goodwill and has a
means to return each of a family of services. Distinguish trying
to help from identifying the service of greatest use in context. -/
structure Return (Y V : Type) where
  image : III.Rehearsal
  welcome : (III.withCauses image.observed (· = false)).love false ()
  account : III.Testimony image false true
  clear : account.presented
  unearned : account.unearned
  size : V → Nat
  proportional : ∀ v, size v = image.response.joy
  opportunity : ∀ v, Occasion Y true (size v)

def grateful (r : Return Y V) (j : II.Judgment S O V) (value : S → V → Nat) :=
  ∀ s, let v := j.interpret (j.signal s)
       (r.opportunity v).aims ∧ Best (value s) v

theorem returns (r : Return Y V) (v : V) :
    (III.withCauses r.image.response r.account.names).love true () ∧ (r.opportunity v).aims := by
  have warm := (III.echoOfLove r.image false true _ r.welcome r.account r.clear r.unearned).1
  have pos : 0 < r.size v := by
    rw [r.proportional]
    exact warm.1
  exact ⟨warm,((r.opportunity v).attempt pos).1⟩

/-- The two agents face the same need. Look at what each one
actually offers across situations, with no ideal third judge. -/
theorem p71 (first : Return Y V) (second : Return Z V)
    (j : II.Judgment S O V) (k : II.Judgment S T V) (same : j.reality = k.reality)
    (value : S → V → Nat) (fit : ∀ s, Best (value s) (j.reality s))
    (unique : ∀ s x y, Best (value s) x → Best (value s) y → x = y) :
    (grateful first j value ∧ grateful second k value ↔ NecessaryConcord j k) ∧
    (grateful first j value ∧ grateful second k value ↔ III.Active j ∧ III.Active k) := by
  have capable {D B : Type} (r : Return D V) (u : II.Judgment S B V)
      (right : u.reality = j.reality) : grateful r u value ↔ III.Active u := by
    constructor
    · intro best
      refine ⟨u.interpret,fun s => ?_⟩
      rw [right]
      exact unique _ _ _ (best s).2 (fit s)
    · intro active s
      refine ⟨(returns _ _).2,?_⟩
      have correct : u.interpret (u.signal s) = u.reality s :=
        II.supportedTruth u ((III.reportIff u).1.mp active) s
      rw [correct,right]
      exact fit s
  have complete := and_congr (capable first j rfl) (capable second k same.symm)
  exact ⟨complete.trans (commonTask _ _ same).1.symm,complete⟩

end Reciprocity

/-- Both parties have publicly accepted an exchange. Each may
intend to deliver or withhold. Only actual delivery has a cost
or confers a benefit. -/
def proceeds (benefit cost : Nat) (mine theirs : Bool) : Int :=
  (if theirs then (benefit : Int) else 0) - (if mine then (cost : Int) else 0)

def mutualRule (benefit cost : Nat) (intention : Bool) :=
  choice (fun deliver => proceeds benefit cost deliver deliver) true false intention

def deceit (promise intent : Bool) := promise = true ∧ intent = false

/-- Universal recommendation uses the same policy in both roles.
A unilateral best response to a trusting partner can be deceitful. -/
theorem p72 (benefit cost : Nat) (useful : cost < benefit) :
    (∀ intention, mutualRule benefit cost intention ↔ intention = true) ∧
    (∀ promise intention, mutualRule benefit cost intention → ¬ deceit promise intention) ∧
    (0 < cost → choice (fun mine => proceeds benefit cost mine true) false true false ∧
      deceit true false) := by
  let both := fun deliver => proceeds benefit cost deliver deliver
  have better : both false < both true := by simp [both,proceeds]; omega
  have rule (intent) : mutualRule benefit cost intent ↔ intent = true :=
    (p65 both (large := true) (small := false) better intent).1
  refine ⟨rule,fun _ intent free fraud => Bool.false_ne_true
    (fraud.2.symm.trans ((rule intent).mp free)),fun expensive => ⟨?_,rfl,rfl⟩⟩
  have rank : proceeds benefit cost true true < proceeds benefit cost false true := by
    simp [proceeds]
    omega
  exact (chooseLarger (fun mine => proceeds benefit cost mine true)
    (high := false) (low := true) rank false).mpr rfl

def Available {T : Type} (signal : S → T) (act : S → V) := ∃ law : T → V,
  ∀ s, law (signal s) = act s

theorem p73 (alone publicSignal : S → O) (task : S → V)
    (lack : ¬ PartII.Determines alone task)
    (help : ∀ s t, alone s = alone t → task s ≠ task t → publicSignal s ≠ publicSignal t)
    (fallback : V) :
    (∀ act : S → V, Available alone act → Available (joint alone publicSignal) act) ∧
    Available (joint alone publicSignal) task ∧ ¬ Available alone task := by
  classical
  let report := joint alone publicSignal
  have sufficient := (jointEvidence alone publicSignal task lack help).1
  let solve := fun obs => if h : ∃ s, report s = obs then task (Classical.choose h) else fallback
  refine ⟨?_, ⟨solve, ?_⟩, ?_⟩
  · rintro act ⟨law, works⟩
    exact ⟨fun pair => law pair.1, works⟩
  · intro s
    have hit : ∃ t, report t = report s := ⟨s, rfl⟩
    change solve (report s) = task s
    unfold solve
    rw [dite_eq_left hit]
    exact sufficient _ _ (Classical.choose_spec hit)
  · rintro ⟨law, works⟩
    exact lack (fun s t same => (works s).symm.trans ((congrArg law same).trans (works t)))

end Ethica.Proofs.IV
