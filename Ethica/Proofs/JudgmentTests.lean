import Ethica.Proofs.JudgmentActs
import Ethica.Proofs.WillTests
import Ethica.Proofs.PrivationTests

namespace Ethica.Proofs.II.VerdictTests

open I Tests

/-- Permit reflexive causation so that every actor produces an
event. The dated mediators still strictly increase. -/
def weak (y x : Nat) := x ≤ y
abbrev f := world weak
def ideas : Ideas f := { coding weak with
  extension := 2
  distinct := by change (0 : Nat) ≠ 2; decide }

def thinker : Mind ideas where
  subject := 4
  body := 4
  now := true
  event x e := e = if x = 4 then 2 else 1
  sees y := y = 9
  act y := y = 15
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨15,rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by rintro _ rfl ne; exact (ne rfl).elim
  focus := by intro z eq; change 3*z+3 = 15 at eq; omega
  transient := ⟨false,by change ¬ (4 = 0 ∨ false = true); decide⟩
  localize e eq _ := by change e = 2 at eq; subst e; rfl
  occurrence _ _ _ := Or.inr rfl
  discriminate x ne := ⟨1,by simp [ne],by change ¬ ((6 : Nat) = 9); decide⟩
  extended := rfl

def production : Production f where
  express := Tests.products.express
  articulate x _ _ _ := ⟨V.channel x,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (sole _ sub)

def order : Order f Bool Nat where
  initial := true
  source _ := 0
  divine _ := by
    obtain ⟨g,r⟩ := I.root (soundWorld weak)
    exact sole _ r.1.1.1 ▸ r.1.1
  law _ x := x+1
  acts _ x a := a = x+1
  enabled _ _ := True
  rule _ _ _ := ⟨fun h => ⟨trivial,h⟩,And.right⟩
  event _ a := a-1

def dates : Scope f Unit where
  present x w _ := f.holds w x
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = x+1

theorem calendar : DatedLaws dates where
  absolute _ _ _ _ no := no.elim
  transmits := by
    rintro y x ⟨_,rfl⟩ w _ live
    exact Or.inr (live.resolve_left (Nat.succ_ne_zero _))

theorem origin : Origin dates := by
  intro x mode
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ base weak)
  exact Or.inr ⟨x+1,Nat.succ_ne_self _,fun sub => Nat.succ_ne_zero _ (sole _ sub),
    ⟨pos,rfl⟩,Or.inr ⟨pos,Nat.le_succ _⟩⟩

theorem effective : ActCauses order.history where
  effective := by
    intro w x a done
    change a = x+1 at done
    subst a
    change x = 0 ∨ (x ≠ 0 ∧ x ≤ x)
    omega
  transitive := by
    intro z y x a b
    simp only [f,world,weak] at *
    omega

theorem op : Operation production order.history order.mechanism :=
  Order.operation (fun _ _ _ => trivial)

theorem distinct : DistinctPasts f := by
  have self (x) : PartII.Path f.cause x x := .edge (by simp only [f,world,weak]; omega)
  have le {y x} (path : PartII.Path f.cause y x) : y = 0 ∨ x ≠ 0 ∧ x ≤ y := by
    induction path with
    | edge a => exact a
    | step a _ ih => simp only [f,world,weak] at a; omega
  intro x y same
  have first := le ((same x).mp (self x))
  have second := le ((same y).mpr (self y))
  omega

abbrev Case := Bool × Bool
def readings (s : Case) (k : Bool) := if (if k then s.2 else s.1) then 2 else 1
def book : EvidenceBook ideas Case Bool := ⟨fun s k => ideas.idea (readings s k),readings⟩

theorem full : FiniteAnalysis f (fun _ => True) :=
  fullAnalysis.mpr (explains weak)

theorem parallel : book.Parallel := by
  refine ⟨distinct,narrowAnalysis full (fun _ _ => trivial),?_⟩
  intro s k
  have yes := decodedPast ideas (soundWorld _) full (ideas.idea (readings s k)) trivial
  rw [ideas.faithful] at yes
  exact yes

/-- Every topic picks out an intrinsic feature. The second entry
can change without changing that feature. The offset selects an
idea token or its distinct, always co-present partner. -/
def choices (offset : Nat) : Acts ideas Nat Case where
  will v := ∃ x, v = 3*x+3+offset
  topic := topic
  affirms v := verdict (topic v)
  conceived := paired
  meaning x s := s.1 = verdict x
  question _ s := s.1

variable {k : Nat} (small : k ≤ 1)

include small in
theorem decodes (x) : topic (3*x+3+k) = x := by unfold topic; omega

theorem possible (v) (_ : (choices k).will v) : ∃ d, (choices k).conceived d v :=
  ⟨topic v,rfl⟩

theorem situated (k) : Situated thinker (choices k) dates where
  tracks w live := Or.inr (live.resolve_left (by decide : (15 : Nat) ≠ 0))
  mental := by
    rintro _ ⟨x,rfl⟩ w live
    exact Or.inr (live.resolve_left (by omega))
  dated _ _ _ _ := id

include small in
theorem pairedAt (x) : (choices k).Constitutive (3*x+3+k) (ideas.idea x) := by
  have same := (decodes small x).trans (decodes (Nat.zero_le 1) x).symm
  constructor
  · rintro (w | c) here
    · exact Or.inr (here.resolve_left (by omega))
    · exact (show c = topic (3*x+3+k) from here).trans same
  · rintro (w | c) here
    · exact Or.inr (here.resolve_left (by change 3*x+3 ≠ 0; omega))
    · exact (show c = topic (3*x+3) from here).trans same.symm

include small in
theorem a3 : (choices k).RequiresIdea := by
  rintro _ ⟨x,rfl⟩
  change (choices k).Involves _ (ideas.idea (topic (3*x+3+k)))
  rw [decodes small]
  exact (pairedAt small x).1

include small in
theorem unique : (choices k).IndividuatesActs := by
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ eq _
  change topic (3*x+3+k) = topic (3*y+3+k) at eq
  rw [decodes small,decodes small] at eq
  rw [eq]

def core (key : Bool) := key = false
def domains (value : Bool) (s : Case) := s.1 = value
def anyStock (_ : Bool → Prop) := True

theorem reason : Provenance book core domains .reason (fun s => s.1) := by
  refine .relative _ (id : Bool → Bool) (fun s => ⟨s.1,rfl⟩)
    (fun _ _ _ l r => l.trans r.symm) ?_
  intro value s t left same
  have eq : readings s false = readings t false := congrFun same ⟨false,rfl⟩
  change t.1 = value
  change s.1 = value at left
  simp only [readings,Bool.false_eq_true,ite_false] at eq
  split at eq <;> split at eq <;> simp_all

def sample (x : Nat) : Case := (verdict x,false)

include small in
def deliberation : Deliberation (choices k) book Bool where
  studies _ := True
  includes _ _ := trivial
  core _ := core
  domains _ := domains
  kind _ := .reason
  route _ _ := reason
  higher _ _ := by intro eq; cases eq
  common := by
    rintro x s t l r _ rfl
    change readings s false = readings t false
    simp [readings,show s.1 = t.1 from l.trans r.symm]
  sample _ := sample
  fits _ _ _ := rfl
  can _ _ := anyStock
  usable _ _ := trivial
  notices _ _ := False
  sound _ _ no := no.elim
  response := by
    intro d x _ here sign
    refine Iff.trans ?_ (EvidenceBook.settledVerdict (soundWorld _) (sample x) parallel reason
      (by intro eq; cases eq) (show anyStock core from trivial) (fun no : False => no.elim) sign).symm
    constructor
    · rintro ⟨v,_,eq,_,rfl⟩
      exact congrArg verdict eq.symm
    · intro right
      have eq := decodes small x
      exact ⟨_,⟨x,rfl⟩,eq,(pairedAt small x).2 d here,
        (congrArg verdict eq).trans right⟩

theorem aligned (v) (_ : (choices k).will v) :
    ParallelContent ideas v ((choices k).topic v) := by
  have link := decodedPast ideas (soundWorld _) full v trivial
  exact link

theorem bothSigns (k) (small : k ≤ 1) :
    ∃ v u, (choices k).will v ∧ (choices k).will u ∧
      (choices k).affirms v = true ∧ (choices k).affirms u = false := by
  refine ⟨_,_,⟨0,rfl⟩,⟨1,rfl⟩,?_⟩
  change verdict (topic (3*0+3+k)) = true ∧ verdict (topic (3*1+3+k)) = false
  rw [decodes small,decodes small]
  decide

theorem regress :
    ¬ FreeCause order.history thinker.mind ∧
    ∃ seq : Nat → Nat, seq 0 = 3 ∧ ∀ n,
      ConstrainedBy order.history (seq n) (seq (n+1)) ∧ seq (n+1) = seq n + 1 := by
  obtain ⟨_,_,_,_,mind,all⟩ :=
    p48 (soundWorld _) op thinker (choices 0) dates (situated _) calendar
      ((choices 0).origins origin) (fun x _ => effective.atActor x)
  obtain ⟨seq,start,_,steps⟩ := (all 3 (.act ⟨0,rfl⟩)).2.2
  exact ⟨mind,seq,start,fun n => ⟨(steps n).2.2,(steps n).2.1.2.2.1.2⟩⟩

/-- Omit the mediators of 1 and 2. Neither can occur in the
ancestry of any of these volitions. -/
def localDates : Scope f Unit := { dates with via := fun y x => 3 ≤ x ∧ y = x+1 }

theorem localCalendar : DatedLaws localDates where
  absolute := calendar.absolute
  transmits y x edge := calendar.transmits y x
    ⟨by have : 3 ≤ x := edge.1; omega,edge.2⟩

theorem lower {x} (hx : (choices 0).ancestry localDates x) : 3 ≤ x := by
  induction hx with
  | act will => obtain ⟨n,rfl⟩ := will; omega
  | prior link _ ih =>
    have step := link.2.2.1.2
    omega

theorem originsHere : OriginOn localDates ((choices 0).ancestry localDates) := by
  intro x _ hx
  have pos := lower hx
  have link : Link localDates (x+1) x := ⟨Nat.succ_ne_self _,
    fun sub => Nat.succ_ne_zero _ (sole _ sub),⟨pos,rfl⟩,.inr ⟨by omega,Nat.le_succ _⟩⟩
  exact .inr ⟨_,link,.prior link hx⟩

theorem situatedHere : Situated thinker (choices 0) localDates :=
  ⟨(situated 0).tracks,(situated 0).mental,(situated 0).dated⟩

/-- Keep all action records fixed. Below the cutoff, assign the
event two places above the actor instead of identifying them. -/
def shifted (cut : Nat) : Order f Bool Nat :=
  { order with event := fun x a => if x < cut then x+2 else a-1 }

theorem shiftedOp (cut : Nat) :
    Operation production (shifted cut).history (shifted cut).mechanism :=
  Order.operation (fun _ _ _ => trivial)

theorem scopedRegress :
    ¬ Origin localDates ∧ ¬ ActCauses (shifted 3).history ∧
    ∃ seq : Nat → Nat, seq 0 = 3 ∧ ∀ n,
      ConstrainedBy (shifted 3).history (seq n) (seq (n+1)) ∧ seq (n+1) = seq n + 1 := by
  have actors (x) (hx : (choices 0).ancestry localDates x) :
      ActingAt (shifted 3).history x := by
    left
    intro w a act
    change a = x+1 at act
    change (if x < 3 then x+2 else a-1) = x
    rw [ite_eq_right (Nat.not_lt.mpr (lower hx)),act]
    rfl
  obtain ⟨_,_,_,_,_,all⟩ := p48 (soundWorld _) (shiftedOp 3) thinker (choices 0)
    localDates situatedHere localCalendar originsHere actors
  obtain ⟨seq,start,_,steps⟩ := (all 3 (.act ⟨0,rfl⟩)).2.2
  refine ⟨?_,?_,seq,start,fun n => ⟨(steps n).2.2,(steps n).2.1.2.2.1.2⟩⟩
  · intro global
    rcases global 1 (fun sub => Nat.one_ne_zero (sole _ sub)) with ⟨_,no⟩|⟨y,edge⟩
    · exact no.elim
    · exact (by decide : ¬ 3 ≤ (1 : Nat)) edge.2.2.1.1
  · intro global
    exact (by decide : ¬ (1 = 0 ∨ (3 ≠ 0 ∧ 3 ≤ 1))) (global.effective true 1 2 rfl)

/-- Moving the cutoff just one place leaves the divine cause and
the dated links intact. The only mediator of 3 fails at its event. -/
theorem brokenStep :
    (shifted 3).acts = (shifted 4).acts ∧ ConstrainedBy (shifted 4).history 3 0 ∧
    ¬ FreeCause (shifted 4).history 3 ∧
    ¬ ∃ y, Link localDates y 3 ∧ ConstrainedBy (shifted 4).history 3 y := by
  obtain ⟨g,r,driven,no,_⟩ := I.willInHistories (Point := Unit) (soundWorld _) production (shiftedOp 4)
    (will := 3) ⟨0,by decide,.inl rfl⟩
  rw [sole _ r.1.1.1] at driven
  refine ⟨rfl,driven,no,?_⟩
  rintro ⟨y,link,under⟩
  have eq : y = 4 := link.2.2.1.2
  subst y
  obtain ⟨a,hit,_⟩ := (under.2.2 true).2
  have val : a = 4 := hit.1
  subst a
  exact (by decide : ¬ (4 = 0 ∨ (5 ≠ 0 ∧ 5 ≤ 4))) hit.2

theorem verdictWithoutRegress :
    ¬ FreeCause (shifted 4).history 3 ∧ (choices 0).Constitutive 3 (ideas.idea 0) ∧
    ¬ ∃ y, Link localDates y 3 ∧ ConstrainedBy (shifted 4).history 3 y := by
  have zero := Nat.zero_le 1
  obtain ⟨act,_,_,pairs⟩ := p49 (t := (shifted 4).history) (soundWorld _) thinker parallel
    (deliberation zero) (a3 zero) (situated 0).subject possible
  have result := act 3 ⟨0,rfl⟩
  exact ⟨result.1,(pairs (unique zero)).1 3 ⟨0,rfl⟩,brokenStep.2.2.2⟩

/-- Only the event attached to the mind's action varies. The
volitions start at 18 and none of their predecessors is the mind. -/
def assigned (e : Nat) : Order f Bool Nat :=
  { order with event := fun x a => if x = thinker.mind then e else a-1 }

theorem assignedOp (e : Nat) :
    Operation production (assigned e).history (assigned e).mechanism :=
  Order.operation (fun _ _ _ => trivial)

theorem assignedActors (e x : Nat) (past : (choices 15).ancestry dates x) :
    ActingAt (assigned e).history x := by
  have lowerBound : 18 ≤ x := by
    induction past with
    | act will => obtain ⟨n,rfl⟩ := will; omega
    | prior edge _ ih =>
      have next := edge.2.2.1.2
      omega
  left
  intro w b does
  change b = x+1 at does
  change (if x = 15 then e else b-1) = x
  rw [ite_eq_right (by omega : x ≠ 15),does]
  rfl

theorem mentalAction {e : Nat} (past : (choices 15).ancestry dates e) :
    Determines (assigned e).history true (e+1) thinker.mind 16 ∧
    ∃ seq : Nat → Nat, seq 0 = e ∧ seq 1 = e+1 ∧
      ∀ n, ConstrainedBy (assigned e).history (seq n) (seq (n+1)) := by
  obtain ⟨_,_,_,_,_,all⟩ := p48 (soundWorld _) (assignedOp e) thinker (choices 15)
    dates (situated _) calendar ((choices 15).origins origin) (assignedActors e)
  obtain ⟨seq,start,hit,steps⟩ := (all e past).2.2
  have next : seq 1 = e+1 := by
    have eq : seq 1 = seq 0 + 1 := (steps 0).2.1.2.2.1.2
    rw [eq,start]
  exact ⟨next ▸ hit true 16 rfl rfl,seq,start,next,fun n => (steps n).2.2⟩

/-- The mind (15), its action (16), the event and the cause
determining it all differ. The event can be the volition itself
or a dated predecessor that is not a volition. -/
theorem twoEvents :
    (choices 15).will 18 ∧ Determines (assigned 18).history true 19 thinker.mind 16 ∧
    ¬ (choices 15).will 19 ∧ Determines (assigned 19).history true 20 thinker.mind 16 := by
  have step : Link dates 19 18 := ⟨by decide,fun sub =>
    (by decide : (19 : Nat) ≠ 0) (sole _ sub),⟨by decide,rfl⟩,.inr ⟨by decide,Nat.le_succ _⟩⟩
  have start : (choices 15).will 18 := ⟨0,rfl⟩
  refine ⟨start,(mentalAction (.act start)).1,?_,(mentalAction (.prior step (.act start))).1⟩
  rintro ⟨n,eq⟩
  omega

/-- The same actual action and the same regress for volition 18.
If the event is the root, no mode determines this action. -/
theorem unlinkedAction :
    (assigned 0).acts = (assigned 19).acts ∧
    (assigned 0).history.acts true thinker.mind 16 ∧
    (∃ seq : Nat → Nat, seq 0 = 18 ∧
      ∀ n, ConstrainedBy (assigned 0).history (seq n) (seq (n+1))) ∧
    ¬ ∃ y, (¬ Substance f y) ∧ Determines (assigned 0).history true y thinker.mind 16 := by
  obtain ⟨_,_,_,_,_,all⟩ := p48 (soundWorld _) (assignedOp 0) thinker (choices 15)
    dates (situated _) calendar ((choices 15).origins origin) (assignedActors 0)
  obtain ⟨seq,start,_,steps⟩ := (all 18 (.act ⟨0,rfl⟩)).2.2
  refine ⟨rfl,rfl,⟨seq,start,fun n => (steps n).2.2⟩,?_⟩
  rintro ⟨y,mode,does⟩
  have cause : y = 0 ∨ (0 ≠ 0 ∧ 0 ≤ y) := does.2
  rw [cause.resolve_right (fun h => h.1 rfl)] at mode
  exact mode (base weak)

/-- The identity conclusion does not require extensionality for
every pair of tokens in the domain. Tokens 3 and 4 always coincide. -/
theorem coincide :
    ¬ (choices 0).Extensional ∧
    (∀ v, (choices 0).will v → v = ideas.idea (topic v)) ∧
    (∀ d x, (∃ v, (choices 0).will v ∧ topic v = x ∧ (choices 0).present d v) ↔
      (choices 0).present d (ideas.idea x)) := by
  have zero := Nat.zero_le 1
  obtain ⟨_,same,_,pairs⟩ := p49 (t := order.history) (soundWorld _) thinker parallel
    (deliberation zero) (a3 zero) (situated 0).subject possible
  have identity := (pairs (unique zero)).2
  have order : Stages (choices 0) := {
    earlier := Nat.lt
    founded := Nat.lt_wfRel.wf
    possible := possible
    prior := by
      rintro _ ⟨x,rfl⟩ extra
      exact (extra (congrArg ideas.idea (ideas.faithful x))).elim }
  refine ⟨fun ext => (by decide : (4 : Nat) ≠ 3)
      (ext 4 3 (pairedAt (Nat.le_refl 1) 0)),
    (identity (aligned (k := 0)) (narrowAnalysis full (fun _ _ => trivial))).mp ⟨order⟩,?_⟩
  exact fun d x => (same d x).trans ⟨And.right,fun here => ⟨trivial,here⟩⟩

/-- Keep the semantics, causes, verdict rule and readings unchanged.
A distinct act is still always present with its idea. No well-founded
order could now make the additional act conceptually posterior. -/
theorem additional :
    ¬ FreeCause order.history 4 ∧ (choices 1).Constitutive 4 (ideas.idea 0) ∧
    (∀ d x, (∃ v, (choices 1).will v ∧ topic v = x ∧ (choices 1).present d v) ↔
      (choices 1).present d (ideas.idea x)) ∧
    4 ≠ ideas.idea 0 ∧ ¬ Nonempty (Stages (choices 1)) := by
  have one := Nat.le_refl 1
  obtain ⟨act,same,_,pairs⟩ := p49 (t := order.history) (soundWorld _) thinker parallel
    (deliberation one) (a3 one) (situated 1).subject possible
  obtain ⟨constitutive,identity⟩ := pairs (unique one)
  have live : (choices 1).will 4 := ⟨0,rfl⟩
  have ne : 4 ≠ ideas.idea 0 := by decide
  exact ⟨(act 4 live).1,constitutive 4 live,fun d x =>
    (same d x).trans ⟨And.right,fun here => ⟨trivial,here⟩⟩,ne,
    fun order => ne ((identity (aligned (k := 1)) (narrowAnalysis full (fun _ _ => trivial))).mp
      order 4 live)⟩

/-- Conceive each token with precisely the concepts it requires.
The switch permits an additional assertion of topic zero. -/
def intrinsic (extra : Bool) : Acts ideas Nat Case :=
  { choices 0 with
    conceived := I.Involves f
    will := fun v => (choices 0).will v ∨ extra = true ∧ v = 2 }

theorem tested (extra) : (intrinsic extra).tested :=
  fun v _ => ⟨⟨v,fun _ => Iff.rfl⟩,⟨_,fun _ => Iff.rfl⟩⟩

theorem conceivable (extra) (v) (_ : (intrinsic extra).will v) :
    ∃ d, (intrinsic extra).conceived d v := ⟨v,.self _⟩

theorem intrinsicA3 (extra) : (intrinsic extra).RequiresIdea := by
  rintro v (⟨x,rfl⟩ | ⟨_,rfl⟩)
  · change (intrinsic extra).Involves _ (ideas.idea (topic (3*x+3+0)))
    rw [decodes (Nat.zero_le 1)]
    exact fun _ => id
  · rintro (w | d) here
    · exact Or.inr (here.resolve_left (by decide : (2 : Nat) ≠ 0))
    · exact I.Involves.trans here (.via (.inr ⟨by decide,Nat.le_succ _⟩) (.self 3))

/-- The canonical idea witnesses the same response rule on both
sides of the switch, including when the actual verdict is negative. -/
def intrinsicStudy (extra) : Deliberation (intrinsic extra) book Bool :=
  { deliberation (Nat.zero_le 1) with
    includes := fun _ _ => trivial
    fits := fun _ _ _ => rfl
    response := by
      intro d x _ here sign
      refine Iff.trans ?_ (EvidenceBook.settledVerdict (soundWorld _) (sample x) parallel reason
        (by intro eq; cases eq) (show anyStock core from trivial) (fun no : False => no.elim) sign).symm
      constructor
      · rintro ⟨v,_,eq,_,rfl⟩
        exact congrArg verdict eq.symm
      · intro right
        have eq := decodes (Nat.zero_le 1) x
        exact ⟨_,.inl ⟨x,rfl⟩,eq,here,(congrArg verdict eq).trans right⟩ }

theorem located (extra) : (intrinsic extra).requiresSubject thinker := by
  rintro v (hv | ⟨_,rfl⟩)
  · exact (situated 0).subject v hv
  · exact fun _ here => Or.inr (here.resolve_left (by decide : (2 : Nat) ≠ 0))

theorem exactIdentity :
    (∀ v, (intrinsic false).will v → v = ideas.idea (topic v)) ∧
    (intrinsic false).affirms 3 = true ∧ (intrinsic false).affirms 6 = false ∧
    (intrinsic false).will 3 ∧ (intrinsic false).will 6 := by
  have single : (intrinsic false).IndividuatesActs := by
    rintro u v (hu | ⟨bad,_⟩) (hv | ⟨bad,_⟩) <;> try contradiction
    exact unique (Nat.zero_le 1) u v hu hv
  obtain ⟨_,_,identify,_⟩ := p49 (t := order.history) (soundWorld _) thinker parallel
    (intrinsicStudy false) (intrinsicA3 false) (located false) (conceivable false)
  exact ⟨(identify (tested false) (narrowAnalysis full (fun _ _ => trivial))).2.mp single,
    rfl,rfl,.inl ⟨0,rfl⟩,.inl ⟨1,rfl⟩⟩

/-- Every issued answer is preserved at every state and conception.
This includes all occurrences of both signs, without counting tokens. -/
theorem sameAnswers (d : Bool ⊕ Nat) (x : Nat) (sign : Bool) :
    let gives := fun e => ∃ v, (intrinsic e).will v ∧ topic v = x ∧
      (intrinsic e).present d v ∧ (intrinsic e).affirms v = sign
    gives false ↔ gives true := by
  intro gives
  by_cases here : (intrinsic false).present d (ideas.idea x)
  · exact ((intrinsicStudy false).answers (soundWorld _) parallel (x := x) trivial here sign).trans
      ((intrinsicStudy true).answers (soundWorld _) parallel (x := x) trivial here sign).symm
  · have absent (e) : ¬ gives e := by
      rintro ⟨v,will,rfl,live,_⟩
      exact here (intrinsicA3 e v will d live)
    exact ⟨fun h => ((absent false) h).elim,fun h => ((absent true) h).elim⟩

theorem surplus :
    (intrinsic true).Coherent ∧ (intrinsic true).Decides ∧
    (intrinsic true).will 2 ∧ (intrinsic true).will 3 ∧
    (intrinsic true).affirms 2 = (intrinsic true).affirms 3 ∧
    (intrinsic true).conceived 3 3 ∧ ¬ (intrinsic true).conceived 3 2 ∧
    ¬ (intrinsic true).IndividuatesActs ∧
    ¬ (∀ v, (intrinsic true).will v → v = ideas.idea (topic v)) := by
  have correct := (intrinsicStudy true).coherent (soundWorld _) parallel
    (intrinsicA3 true) (conceivable true)
  have chooses := (intrinsicStudy true).decides (soundWorld _) parallel
  have extra : (intrinsic true).will 2 := .inr ⟨rfl,rfl⟩
  have ok : FiniteAnalysis f (intrinsic true).subjectIdeas := narrowAnalysis full (fun _ _ => trivial)
  obtain ⟨_,_,identify,_⟩ := p49 (t := order.history) (soundWorld _) thinker parallel
    (intrinsicStudy true) (intrinsicA3 true) (located true) (conceivable true)
  obtain ⟨canonical,cost⟩ := identify (tested true) ok
  have different : ¬ (∀ v, (intrinsic true).will v → v = ideas.idea (topic v)) :=
    fun all => (by decide : (2 : Nat) ≠ 3) (all 2 extra)
  have apart : ¬ I.Involves f 3 2 := fun back =>
    (by decide : (3 : Nat) ≠ 2) (HumanEssence.mutualIdentity distinct full trivial
      (show I.Involves f 2 3 from .via (.inr ⟨by decide,Nat.le_succ _⟩) (.self _)) back)
  exact ⟨correct,chooses,extra,(canonical 2 extra).1,(canonical 2 extra).2.2.symm,
    .self _,apart,fun single => different (cost.mp single),different⟩

/-- The paired conception tests conflate 4 and 3. Their actual
requirements in the frame distinguish them. -/
theorem missedConcept :
    (choices 1).Constitutive 4 3 ∧ I.Involves f 3 4 ∧
    ¬ I.Involves f 4 3 ∧ ¬ (choices 1).exactAt 4 := by
  have both := pairedAt (Nat.le_refl 1) 0
  have forward : I.Involves f 3 4 := .via (.inr ⟨by decide,Nat.le_succ _⟩) (.self _)
  have no : ¬ I.Involves f 4 3 := fun other =>
    (by decide : (4 : Nat) ≠ 3) (HumanEssence.mutualIdentity distinct full trivial forward other)
  exact ⟨both,forward,no,fun test => no ((choices 1).required test both.1)⟩

/-- Give every mode every conceptual requirement, first keeping
the original causes, then allowing all modes to cause each other.
Both frames satisfy A4 and II.D2 for the same distinct pair. -/
def extraNeeds : Frame Nat Nat Bool := { world allModes with cause := f.cause }

theorem mixedGround : Ground extraNeeds := by
  have h := soundWorld allModes
  refine ⟨h.classification,?_,h.existing,⟨(sourceAccount _ 0 (fun w _ => w = true)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩,
    Discernible.substances (Witness.labelTests rfl),
    h.unity,h.fixed,h.abundant,h.joint,h.endowed⟩
  exact fun _ _ edge => edge.imp_right fun pair => ⟨pair.1,trivial⟩

theorem twoCosts :
    Ground extraNeeds ∧ DistinctPasts extraNeeds ∧
    HumanEssence.Reciprocal extraNeeds 4 3 ∧
    ¬ FiniteAnalysis extraNeeds (fun x => x = 3) ∧
    Ground (world allModes) ∧ FiniteAnalysis (world allModes) (fun _ => True) ∧
    HumanEssence.Reciprocal (world allModes) 4 3 ∧ ¬ DistinctPasts (world allModes) := by
  have pair : HumanEssence.Reciprocal (world allModes) 4 3 := by
    refine ⟨fun w => ?_,.via (.inr ⟨by decide,trivial⟩) (.self _),
      .via (.inr ⟨by decide,trivial⟩) (.self _)⟩
    change (4 = 0 ∨ w = true) ↔ (3 = 0 ∨ w = true)
    simp
  have same : HumanEssence.Reciprocal extraNeeds 4 3 :=
    ⟨pair.1,.via (.inr ⟨by decide,trivial⟩) (.self _),
      .via (.inr ⟨by decide,trivial⟩) (.self _)⟩
  refine ⟨mixedGround,distinct,same,?_,soundWorld _,fullAnalysis.mpr (explains _),pair,twins.2.2.2.2⟩
  intro analysis
  exact (by decide : (4 : Nat) ≠ 3)
    ((HumanEssence.identityByAnalysis (f := extraNeeds) distinct analysis rfl).mp same)

/-- The two entries describe wings in the representation and
existence of the represented horse respectively. The child can
consult only the former. -/
def visible (ks : Bool → Prop) := ∀ k, ks k → core k
abbrev dream : Case := (true,false)
def horse : Judgment Case ({k // core k} → Nat) Bool where
  signal := book.view core
  reality := Prod.snd
  interpret _ := true
  supported s := by
    refine ⟨(s.1,true),funext ?_,rfl⟩
    rintro ⟨k,eq⟩
    change k = false at eq
    subst k
    rfl

theorem alternatives : book.conflict horse.reality dream core := by
  refine ⟨dream,(true,true),fun _ _ => rfl,?_,Bool.false_ne_true⟩
  rintro k eq
  change k = false at eq
  subst k
  rfl

/-- The same wings remain attributed to the imagined horse through
three different attitudes to its existence. At first the affirmative
judgment is mistaken, despite the absence of felt doubt. -/
theorem wingedHorse :
    (∀ can, can core → ∀ noticed : Prop,
      (noticed → book.conflict Prod.fst dream core) →
      book.verdict can Prod.fst dream noticed true) ∧
    book.verdict visible Prod.snd dream False true ∧
    book.mistaken visible (· = 9) false (fun s => s.2 = true) dream ∧
    ¬ (∀ n, Reflects horse n dream) ∧
    (¬ ∃ sign, book.verdict visible Prod.snd dream (True ∧ ¬ ∀ n, Reflects horse n dream) sign) ∧
    (∀ noticed, book.verdict anyStock Prod.snd dream noticed false) := by
  have h := soundWorld weak
  have supported := (exclusionReport book h parallel visible (· = 9) false (fun s => s.2 = true) dream).2.1
  have gap : book.missing visible (fun s => s.2 = true) dream := by
    intro ks ok
    refine ⟨(true,true),?_,rfl⟩
    intro k use
    have eq : k = false := ok k use
    subst k
    rfl
  have mistaken := supported.mpr ⟨rfl,Bool.false_ne_true,gap⟩
  refine ⟨fun _ usable _ sound =>
    (EvidenceBook.settledVerdict h dream parallel reason (by intro eq; cases eq)
      usable sound true).mpr rfl,
    ⟨mistaken.1.2,id⟩,mistaken,(EvidenceBook.reflectedGap dream horse rfl).mp alternatives,
    (EvidenceBook.reflectiveSuspension h dream parallel horse rfl
      (can := visible) (fun _ ok => ok) True).mpr ⟨trivial,alternatives⟩,?_⟩
  intro _
  refine ⟨(· = true),trivial,?_⟩
  intro s same yes
  have eq := same true rfl
  change (1 : Nat) = readings s true at eq
  simp [readings,yes] at eq

/-- A diagram for the claim in the demonstration of II.49. Read the two
adjacent angles on an auxiliary straight line through the apex.
Angle measures use a common integral unit. -/
structure Diagram where
  left : Nat
  apex : Nat
  right : Nat
  before : Nat
  after : Nat
  straight : before + apex + after = 180

def angleClaim (d : Diagram) := decide (d.left + d.apex + d.right = 180)

/-- The exact requirement on the two transported angles taken
together. The straight angle alone supplies no such transfer. -/
theorem transferIff (d : Diagram) :
    angleClaim d = true ↔ d.left + d.right = d.before + d.after := by
  have straight := d.straight
  simp only [angleClaim,decide_eq_true_eq]
  omega

theorem noTransfer :
    ∃ d : Diagram, 0 < d.left ∧ 0 < d.apex ∧ 0 < d.right ∧
      d.left = d.before ∧ angleClaim d = false :=
  ⟨⟨60,60,59,60,60,rfl⟩,by decide,by decide,by decide,rfl,rfl⟩

/-- The two alternate-angle equalities are geometric premises.
The result concerns the judgment on any such family of diagrams.
It does not construct a parallel line or assume a particular drawing. -/
theorem triangle {S K : Type} (e : EvidenceBook ideas S K) (law : e.Parallel)
    (draw : S → Diagram) (left : ∀ s, (draw s).left = (draw s).before)
    (right : ∀ s, (draw s).right = (draw s).after) (stock : K → Prop)
    (can : (K → Prop) → Prop) (ok : can stock) (s : S) (noticed : Prop)
    (sound : noticed → e.conflict (fun u => angleClaim (draw u)) s stock) :
    e.verdict can (fun u => angleClaim (draw u)) s noticed true ∧
    ¬ e.verdict can (fun u => angleClaim (draw u)) s noticed false := by
  have yes (u) : angleClaim (draw u) = true := (transferIff _).mpr (by rw [left u,right u])
  have route : Provenance e stock (fun (_ : Unit) _ => True) .reason
      (fun u => angleClaim (draw u)) :=
    .common _ (fun u v => (yes u).trans (yes v).symm)
  have result := EvidenceBook.settledVerdict (soundWorld _) s law route
    (by intro eq; cases eq) ok sound
  exact ⟨(result true).mpr (yes s),fun no => Bool.false_ne_true
    (((result false).mp no).symm.trans (yes s))⟩

end Ethica.Proofs.II.VerdictTests
