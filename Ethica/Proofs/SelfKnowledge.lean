import Ethica.Proofs.Agreement
import Ethica.Proofs.Reflection
import Ethica.Proofs.Consequences

namespace Ethica.Proofs.IV

open PartIII PartIV Affect

variable {X S O V T A W H Rule Move N Y : Type}

section Humility

variable {world : World X} {f : I.Frame X A W} {p : I.Production f}
  {o : I.Order f H Rule} {l : III.Life world S Move}

def unable (u : III.Image Move) (view : T → O) (task : Move → T → Prop) (s : T) :=
  ¬ u.holds (fun a => III.knows view s (task a))

/-- An accurate perception of a limit can accompany a passive
loss of power. The subject may know perfectly well what is lost. -/
theorem p53 (d : III.Dynamics l o N) (b : III.Embodiment l o p)
    (x : X) (u : III.Image Move)
    {v : III.Image Move} (effort : III.Motivated d x v) (implies : v.entails u)
    (old : T → V) (view : T → O) (s : T) (task : Move → T → Prop)
    (prior : ∀ a, III.AffirmPower.mentions a u → III.repertoire d (d.essence x) a → III.knows old s (task a))
    (blocked : unable u view task s) (noGain : ∀ t, old s = old t → view s = view t) :
    (∃ a, III.repertoire d (d.essence x) a ∧ III.AffirmPower.mentions a u ∧
      ¬ III.knows view s (task a)) ∧
    III.judged view s (unable u view task) ∧ III.growth view old s ∧
    ¬ III.activeAffect old view s (unable u view task) ∧
    ∀ j : II.Judgment T O V, j.signal = view → j.reality = old → III.Passive j := by
  obtain ⟨⟨a,actual,used,_,missing⟩,compare⟩ := III.lostDistinction d b x effort implies
    old view s task prior blocked
  have loss := compare.mpr noGain
  refine ⟨⟨a,actual,used,missing⟩,(III.judgedIff _ _ _).mpr ⟨blocked,?_⟩,loss,?_,?_⟩
  · intro r t same
    unfold unable III.knows
    rw [same]
  · intro act
    rcases III.activeJudgment _ _ _ _ .pain (fun _ _ => loss) act with h | h <;> cases h
  · intro j signal reality
    apply (passiveReport j _).2
    obtain ⟨q,before,after⟩ := loss.2
    intro adequate
    apply after
    apply III.preserves _ s q before
    rw [← signal,← reality]
    exact adequate

/-- IV.53 at the level of a particular exercise. Only the task
answers relevant here have to survive in this effect. Other effects
of the very same idea can be active. -/
theorem humility {B C D K R : Type} {g : I.Frame B C D}
    (r : III.Response g T R K) (source result : B)
    (d : III.Dynamics l o N) (b : III.Embodiment l o p)
    (x : X) (u : III.Image Move)
    {v : III.Image Move} (effort : III.Motivated d x v) (implies : v.entails u)
    (old : T → V) (view : T → O) (s : T) (task : Move → T → Prop)
    (prior : ∀ a, III.AffirmPower.mentions a u → III.repertoire d (d.essence x) a →
      III.knows old s (task a))
    (blocked : unable u view task s) (noGain : ∀ t, old s = old t → view s = view t)
    (made : r.produces source result)
    (reads : ∀ a, III.AffirmPower.mentions a u → III.repertoire d (d.essence x) a →
      ∀ t, view s = view t → r.effect source result s = r.effect source result t →
        task a s → task a t)
    (virtue : B → Prop) (owned : virtue result → r.acts view source result) :
    III.judged view s (unable u view task) ∧ III.growth view old s ∧
    r.suffers view source result ∧ ¬ virtue result := by
  obtain ⟨⟨a,actual,used,missing⟩,judgment,loss,_⟩ :=
    p53 d b x u effort implies old view s task prior blocked noGain
  have passive : r.suffers view source result := by
    refine ⟨made,s,?_⟩
    apply Classical.byContradiction
    intro none
    exact missing fun t same => reads a used actual t same
      (Classical.byContradiction fun diff => none ⟨t,same,diff⟩) (prior a used actual _ rfl)
  exact ⟨judgment,loss,passive,fun good => r.exclusive (owned good) passive⟩

/-- Learning that another thing is more powerful can be an
increase in understanding. No decline in one's ability is required. -/
theorem recognizingLimit (old view : T → O) (s : T) (own external : T → Nat)
    (retains : PartII.Determines view old)
    (mine : PartII.Determines view own) (theirs : PartII.Determines view external)
    (limit : own s < external s) (uncertain : ∃ t, old s = old t ∧ external t ≤ own t) :
    adds old view ∧ III.growth old view s ∧
    III.activeAffect old view s (fun t => own t < external t) := by
  obtain ⟨t,eq,rev⟩ := uncertain
  have decides : PartII.Determines view (fun t => own t < external t) := by
    intro u v same
    dsimp only
    rw [mine u v same,theirs u v same]
  have gap : view s ≠ view t := fun same => Nat.not_lt_of_ge rev (Eq.mp (decides s t same) limit)
  exact ⟨(rationalQuestions _ _).2.2.2.mpr ⟨retains,fun reverse => gap (reverse s t eq)⟩,
    ⟨III.preserves retains s,fun r => own r < external r,
      fun r same => Eq.mp (decides s r same) limit,fun known => Nat.not_lt_of_ge rev (known t eq)⟩,
    (III.activeAffectIff _ _ _ _).mpr ⟨(III.judgedIff _ _ _).mpr ⟨limit,decides⟩,retains⟩⟩

end Humility

section Pride

/-- A proud subject evaluates testimony by its fit with an inflated
image. The reference audience contains supporters and frank critics.
Compare one report with the mean, clearing the common denominator. -/
def testimony (actual image supporters critics report : Nat) : Affect :=
  let previous := supporters * approval image image + critics * approval actual image
  let current := (supporters + critics) * approval report image
  ⟨current - previous,previous - current⟩

theorem contrast (actual image supporters critics : Nat) (pride : actual < image) :
    (seeks (testimony actual image supporters critics image) ↔ 0 < critics) ∧
    (avoids (testimony actual image supporters critics actual) ↔ 0 < supporters) := by
  have strict := flatteryScore actual image pride
  have compare (n : Nat) : n * approval actual image < n * approval image image ↔ 0 < n := by
    constructor
    · intro h
      by_cases zero : n = 0
      · simp [zero] at h
      · omega
    · exact fun pos => Nat.mul_lt_mul_of_pos_left strict pos
  have low := compare critics
  have high := compare supporters
  simp only [seeks,avoids,testimony,Nat.add_mul]
  omega

/-- Each encounter records one speaker, the resulting affect and
whether the listener credits that speaker with it. -/
def visit (speaker : X) (a : Affect) (credit : Prop) : III.Encounter X Unit where
  seen t x := t = 0 ∧ x = speaker
  feature _ _ := False
  felt t b := t = 0 ∧ b = a
  credits _ x b := credit ∧ x = speaker ∧ b = a

theorem attribution (speaker : X) (a : Affect) (credit : Prop) :
    ((visit speaker a credit).love 0 speaker ↔ credit ∧ 0 < a.joy) ∧
    ((visit speaker a credit).hate 0 speaker ↔ credit ∧ 0 < a.pain) := by
  constructor
  · exact ⟨fun ⟨_,_,⟨c,_,eq⟩,pos⟩ => ⟨c,eq ▸ pos⟩,fun ⟨c,pos⟩ =>
      ⟨a,Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨c,rfl,rfl⟩,pos⟩⟩
  · exact ⟨fun ⟨_,_,⟨c,_,eq⟩,pos⟩ => ⟨c,eq ▸ pos⟩,fun ⟨c,pos⟩ =>
      ⟨a,Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨c,rfl,rfl⟩,pos⟩⟩

theorem audienceResponse (j : II.Judgment S O Nat) (s : S) (supporters critics : Nat)
    (pride : j.reality s < j.interpret (j.signal s))
    (pro : 0 < supporters) (con : 0 < critics)
    (flattery truth : III.Responses Y) (creditPraise creditTruth : Prop) :
    let image := j.interpret (j.signal s)
    let response := testimony (j.reality s) image supporters critics
    let pleasing := response image
    let painful := response (j.reality s)
    flattery.registers pleasing → truth.registers painful →
    III.Passive j ∧ flattery.pleasant.affirms ∧ truth.painful.denies ∧
    ((visit flattery.pleasant.object pleasing creditPraise).love 0 flattery.pleasant.object ↔ creditPraise) ∧
    ((visit truth.painful.object painful creditTruth).hate 0 truth.painful.object ↔ creditTruth) := by
  intro image response pleasing painful matchImage frank
  have compare := contrast _ _ supporters critics pride
  have joy : 0 < pleasing.joy := Nat.lt_of_le_of_lt (Nat.zero_le _) (compare.1.mpr con)
  have loss : 0 < painful.pain := Nat.lt_of_le_of_lt (Nat.zero_le _) (compare.2.mpr pro)
  have passive := (passiveReport j (fun clear => Nat.ne_of_lt pride (II.supportedTruth j clear s).symm)).2
  exact ⟨passive,(flattery.direct _ matchImage).1 joy,(truth.direct _ frank).2 loss,
    (attribution _ _ _).1.trans (and_iff_left joy),
    (attribution _ _ _).2.trans (and_iff_left loss)⟩

end Pride

section Recognition

/-- The recipient credits a service when it settles a previously
open question. Public praise is a further act of communication. -/
noncomputable def recognized [DecidableEq X] (d : III.Rehearsal) (actor credited : X)
    (care : Nat) (old : S → V) (view : S → O) (q : S → Prop) (published : Bool) (s : S) :=
  published = true ∧ III.learned old view s q ∧
    seeks (III.scale care (attributed credited actor d.response))

theorem recognizedIff [DecidableEq X] (d : III.Rehearsal) (pleased : seeks d.observed)
    (actor credited : X) {care : Nat} (openTo : 0 < care)
    (old : S → V) (view : S → O) (q : S → Prop) (published : Bool) (s : S) :
    recognized d actor credited care old view q published s ↔
      credited = actor ∧ published = true ∧ III.learned old view s q := by
  rw [recognized,(III.signs openTo _).1,(III.rehearsedCredit d actor credited).1]
  exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1,pleased⟩⟩

/-- A successful lesson is one of the outcomes envisaged by the
teacher. Both participants can assess it from the shared evidence.
The teacher knows the answer but may not know whether the recipient
already knew it. The two gains are measured from different baselines. -/
theorem p58 {c : III.Scene Y} {mine : S → O} {other : S → V}
    (e : Exchange c mine other)
    (q : S → Prop) (can : Run mine q) (s : S) (yes : q s)
    (openQuestion : ¬ III.knows other s q)
    (uncertain : ∃ t, mine s = mine t ∧ III.knows other t q)
    (retained : ∀ u, e.means.serves true u → ∀ w, e.expects u w →
      PartII.Determines (e.receives w) other)
    (d : III.Rehearsal) (pleased : seeks d.observed)
    [DecidableEq X] (actor : X) {care : Nat} (openTo : 0 < care) :
    wantsForOthers e ∧
    ∃ u w, e.means.begins true u ∧ e.expects u w ∧
      let view := e.receives w
      let thanks := fun t => III.learned other view t q
      let glory := recognized d actor actor care other view q true
      III.judged view s thanks ∧ III.growth other view s ∧
      III.growth mine view s ∧ III.learned mine view s glory ∧ III.activeAffect mine view s glory := by
  have gap : ¬ PartII.Determines mine other := by
    obtain ⟨t,same,prior⟩ := uncertain
    exact fun predicts => openQuestion fun v eq => prior v ((predicts s t same).symm.trans eq)
  have aim := (educationalExchange e gap).1
  obtain ⟨_,u,start,⟨w,expect⟩,works⟩ := aim q can
  refine ⟨aim,u,w,start,expect,?_⟩
  intro view thanks glory
  have keeps := retained u start.1 w expect
  have settles := (executable view q).mp ((exerciseIff _ _).mp (works w expect))
  have good : thanks s := ⟨fun t eq => Eq.mp (settles s t eq) yes,openQuestion⟩
  have decided : PartII.Determines view thanks := III.learnedDetermined keeps q
  have same : glory = thanks := by
    funext t
    apply propext
    exact (recognizedIff d pleased actor actor openTo other view q true t).trans
      ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩
  rw [same]
  have approval := (III.judgedIff view s thanks).mpr ⟨good,decided⟩
  have retainedMine := e.transmission u start.1 w expect
  obtain ⟨t,eq,already⟩ := uncertain
  have learns : III.learned mine view s thanks :=
    ⟨fun v sameView => Eq.mp (decided s v sameView) good,
      fun prior => (prior t eq).2 already⟩
  exact ⟨approval,⟨III.preserves keeps s,q,good⟩,
    ⟨III.preserves retainedMine s,thanks,learns⟩,learns,
    (III.activeAffectIff _ _ _ _).mpr ⟨approval,retainedMine⟩⟩

end Recognition

end Ethica.Proofs.IV
