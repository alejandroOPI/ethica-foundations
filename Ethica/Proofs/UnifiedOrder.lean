import Ethica.Proofs.JointFoundation
import Ethica.Proofs.ProductionAudit

namespace Ethica.Proofs.I.UnifiedOrder
open DatedOrder EssenceProduction Determination
variable {X A W P B K V : Type} {f : Frame X A W}
  {t : History f (W × P) B} {m : Mechanism f B K V}

/-- A retrospective use of production. A History already supplies a divine
source at its initial index. I.6 pins every substance to that source. This
is not an argument for its existence from A4 or for its presence at a state. -/
theorem sole (a4 : A4 f) (p : Production f) (t : History f (W × P) B) :
    Sole f (t.source t.initial) := by
  refine ⟨t.divine _,fun s sub => ?_⟩
  obtain ⟨a,_,pin⟩ := ProductionCost.pins a4 p sub
  exact (pin _ (t.divine _).1 ((t.divine _).2.1 a)).symm

/-- Only actors whose realized events have a consequence can contribute
a path. This is the exact domain observable in the production order. -/
def active (t : History f (W × P) B) (w : W) (x : X) :=
  ∃ a, Occurs t w x a ∧ ∃ y, f.cause (t.event x a) y

theorem domain {w : W} {x : X} :
    active t w x ↔ ∃ y, ProductionOrder t w x y := by
  constructor
  · rintro ⟨a,act,y,edge⟩
    exact ⟨y,.step act edge⟩
  rintro ⟨_,path⟩
  induction path with
  | step act edge => exact ⟨_,act,_,edge⟩
  | join _ _ first _ => exact first

/-- A changed immediate output need only be recoverable by a path.
Check just the uncovered actors, and only the edges missing in the other
history. Neither the same action nor the same date is required. -/
def recovery (t : History f (W × P) B) (m : Mechanism f B K V) :=
  ∀ x, ¬ Covers m.uses (Direct m) x → ∀ w v a y,
    Occurs t w x a → f.cause (t.event x a) y →
    (¬ ∃ b, Occurs t v x b ∧ f.cause (t.event x b) y) → ProductionOrder t v x y

def uniform (t : History f (W × P) B) := ∀ w v, ProductionOrder t w = ProductionOrder t v

/-- Equality of orders for one law. The first test compares domains only
at covered actors. The second tests the remaining actors. Neither I.25
nor any assertion of complete realization is needed here. -/
theorem orderIff (one : Sole f (t.source t.initial))
    (law : Governed t m) (supply : ∀ i x a, t.acts i x a → Supplied t m i x)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b) :
    uniform t ↔
      (∀ x, Covers m.uses (Direct m) x → ∀ w v, active t w x → active t v x) ∧
      recovery t m := by
  constructor
  · intro same
    refine ⟨fun x _ w v live => domain.mpr ?_,fun x _ w v a y act edge _ => ?_⟩
    · rw [← same w v]
      exact domain.mp live
    rw [← same w v]
    exact .step act edge
  rintro ⟨agree,restore⟩
  have move (w v x y) (path : ProductionOrder t w x y) : ProductionOrder t v x y := by
    induction path with
    | @step x y a act edge =>
      by_cases cover : Covers m.uses (Direct m) x
      · obtain ⟨b,other,_⟩ := agree x cover w v ⟨a,act,y,edge⟩
        obtain ⟨i,left⟩ := act
        obtain ⟨j,right⟩ := other
        have same : a = b := Classical.byContradiction fun ne =>
          sourceDiff law supply separate cover left right ne
            ((one.2 _ (t.divine _).1).trans (one.2 _ (t.divine _).1).symm)
        exact .step ⟨j,right⟩ (same ▸ edge)
      · by_cases direct : ∃ b, Occurs t v x b ∧ f.cause (t.event x b) y
        · obtain ⟨_,here,use⟩ := direct
          exact .step here use
        exact restore x cover w v a y act edge direct
    | join _ _ left right => exact .join left right
  exact fun w v => funext fun x => funext fun y =>
    propext ⟨move w v x y,move v w x y⟩

/-- Without production, I.5 is still required. Existing histories supply
the attribute crossing and abundance through the divine source. With A1,
endowment, I.5 and occupancy are exactly the remaining substance tests.
This route uses neither direction of A4. -/
theorem forwardIff (a1 : A1 f)
    (law : Governed t m) (supply : ∀ i x a, t.acts i x a → Supplied t m i x)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b) :
    ((∃ g, Sole f g ∧ Necessary f g) ∧ uniform t) ↔
      Endowed f ∧ NoSharing f ∧ AttributeCuts.Occupied f ∧
      (∀ x, Covers m.uses (Direct m) x → ∀ w v, active t w x → active t v x) ∧
      recovery t m := by
  have god := t.divine t.initial
  obtain ⟨seq,inj,_⟩ := god.2.2.1
  have many : Abundant A := ⟨seq,inj⟩
  have cross := AttributeCuts.crosses (f := f)
    (fun a b => ⟨_,god.1,god.2.1 a,god.2.1 b⟩)
  constructor
  · rintro ⟨⟨g,one,always⟩,same⟩
    have endowed : Endowed f := fun s ss => ⟨seq 0,(one.2 s ss).symm ▸ one.1.2.1 _⟩
    obtain ⟨own,_,live⟩ :=
      (AttributeCuts.split t.initial.1 a1 many endowed).mp ⟨g,one,always⟩
    exact ⟨endowed,own,live,(orderIff ((one.2 _ god.1).symm ▸ one) law supply separate).mp same⟩
  rintro ⟨endowed,own,live,rest⟩
  have soleAt := (AttributeCuts.soleIff own endowed many god.1).mpr cross
  exact ⟨(AttributeCuts.split t.initial.1 a1 many endowed).mpr ⟨own,cross,live⟩,
    (orderIff soleAt law supply separate).mpr rest⟩

/-- Under production the divine source is already given by the history.
The remaining I.14 condition concerns occurrence alone. Neither A1 nor
the converse of A4 is used. -/
theorem jointIff (a4 : A4 f) (p : Production f)
    (law : Governed t m) (supply : ∀ i x a, t.acts i x a → Supplied t m i x)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b) :
    ((∃ g, Sole f g ∧ Necessary f g) ∧ uniform t) ↔
      (∀ w, ∃ s, Substance f s ∧ f.holds w s) ∧
      (∀ x, Covers m.uses (Direct m) x → ∀ w v, active t w x → active t v x) ∧
      recovery t m := by
  have one := sole a4 p t
  constructor
  · rintro ⟨⟨g,sg,always⟩,same⟩
    exact ⟨fun w => ⟨g,sg.1.1,always w⟩,(orderIff one law supply separate).mp same⟩
  rintro ⟨live,rest⟩
  refine ⟨⟨_,one,fun w => ?_⟩,(orderIff one law supply separate).mpr rest⟩
  obtain ⟨s,ss,here⟩ := live w
  exact one.2 s ss ▸ here

/-- Add I.25 with a specified relation of essential production. A1 lets
us start from occupied states. With this history, A4 and production give I.5,
so this use of Ground assumes no separate identity or reason laws. -/
theorem productionIff (a1 : A1 f) (a4 : A4 f) (p : Production f)
    (law : Governed t m) (supply : ∀ i x a, t.acts i x a → Supplied t m i x)
    (separate : ∀ a b, (∀ k, m.test a k = m.test b k) → a = b)
    {r : Rules X A} {makes : X → X → Prop}
    (compose : ∀ y z x, makes y z → makes z x → makes y x)
    (generated : ∀ x a, Generated p r x a → p.express x a)
    (causes : Productive p r makes) (cover : ForcedCoverage p r) :
    ((∃ g, Root f g ∧ Necessary f g ∧ ∀ x, f.cause g x ∧ makes g x) ∧ uniform t) ↔
      AttributeCuts.Occupied f ∧ makes (t.source t.initial) (t.source t.initial) ∧
      (∀ x, Covers m.uses (Direct m) x → ∀ w v, active t w x → active t v x) ∧
      recovery t m := by
  constructor
  · rintro ⟨⟨g,rt,always,all⟩,same⟩
    refine ⟨fun w => ⟨g,always w,fun s mode => (rt.1.2 s mode.1).symm ▸ always w⟩,
      ?_,(orderIff (sole a4 p t) law supply separate).mp same⟩
    rw [rt.1.2 _ (t.divine _).1]
    exact (all g).2
  rintro ⟨live,self,rest⟩
  obtain ⟨⟨g,one,always⟩,same⟩ := (jointIff a4 p law supply separate).mpr
    ⟨AttributeCuts.bearerAt a1 live,rest⟩
  have h := (groundCost f).mpr ⟨⟨t.initial.1⟩,a1,a4,g,one,always⟩
  obtain ⟨z,rt⟩ := root h
  rw [rt.1.2 g one.1.1] at always
  rw [rt.1.2 _ (t.divine _).1] at self
  exact ⟨⟨z,rt,always,(ProductionAudit.sourceIff h p rt compose generated causes cover).mpr self⟩,same⟩

section Tests
open DatedOrderTests DatedNecessityTests

/-- Coverage without realization loses an actual edge, even on
the original short rule. -/
theorem missingActor :
    let u := Chronicle.splice shifted cut
    DatedExercise combined u short ∧ (∀ x, Covers short.uses (Direct short) x) ∧
      ¬ uniform u := by
  intro u
  obtain ⟨ok,_,yes,no⟩ := incomplete
  refine ⟨ok,covered,fun same => ?_⟩
  have hit : active u true 2 := ⟨_,yes,3,.inr ⟨by decide,.inl rfl⟩⟩
  obtain ⟨a,here,_⟩ := ((orderIff (sole Witness.ground.cognition Witness.production u)
    ok.law ok.supply ok.separate).mp same).1 2 (covered 2) true false hit
  exact no ⟨a,here⟩

/-- Every actor has an outgoing event in both worlds. A single
unrecoverable effect suffices to destroy uniformity. -/
theorem missingPath :
    (∀ w x, active Line.line w x) ∧ ¬ recovery Line.line Line.echo := by
  have live (w : Bool) (x : Nat) : active Line.line w x := by
    let a := x ≤ 1 ∨ w = true
    refine ⟨a,⟨(),rfl⟩,Line.result x a + 1,.inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩⟩
  refine ⟨live,fun ok => Line.prescribed.2.2.2.2 ?_⟩
  exact (orderIff (sole Line.prescribed.1.cognition Line.products _)
    Line.exercise.law Line.exercise.supply Line.exercise.separate).mpr
    ⟨fun x _ _ v _ => live v x,ok⟩ false true

/-- Change only the event convention (and hence the induced order)
of the echo example to that of DatedWillTests.moved. The same actors
still cause their events. The opposite answers are retained, but the
formerly missed path no longer matters to the production order. -/
theorem sameAnswers :
    let tag := DatedWillTests.moved.event
    let u := { Line.line with
      event := tag
      precedes := fun i => EventOrder Witness.constantFrame tag (Line.line.acts i) }
    DatedExercise (full Witness.constantFrame) u Line.echo ∧ TracksOrder u ∧
    (∀ x a, Witness.constantFrame.cause x (u.event x a)) ∧
    u.acts (false,()) 2 False ∧ u.acts (true,()) 2 True ∧
    ¬ Covers Line.echo.uses (Direct Line.echo) 2 ∧ uniform u ∧ ¬ uniform Line.line := by
  intro tag u
  have law := Line.exercise
  have work : DatedExercise (full Witness.constantFrame) u Line.echo :=
    ⟨law.law,law.supply,law.dates,law.separate,law.ready,law.stop⟩
  have occurs (w x) : Occurs u w x (x ≤ 1 ∨ w = true) := ⟨(),rfl⟩
  obtain ⟨_,_,_,_,miss,_⟩ := Line.twoOrders
  refine ⟨work,fun _ => rfl,fun x _ => .inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩,
    (by simp [u,Line.line,Line.response]),(by simp [u,Line.line,Line.response]),miss,?_,
    fun fixed => Line.prescribed.2.2.2.2 (fixed false true)⟩
  apply (orderIff (sole Line.prescribed.1.cognition Line.products u)
    work.law work.supply work.separate).mpr
  constructor
  · rintro x _ _ v ⟨_,_,y,link⟩
    exact ⟨_,occurs v x,y,link⟩
  intro x _ _ v _ _ _ link none
  exact (none ⟨_,occurs v x,link⟩).elim

end Tests

section Joint
open II.JointFoundation

/-- The old event assignment ignores the action. Its step out of x
reaches x+1 and every smaller positive actor. Once every actor occurs,
the order relates every input to every positive output. No local law or
coverage assumption is needed for this particular event assignment. -/
theorem oldOrder (u : History F (Bool × P) B) (events : ∀ x a, u.event x a = x+2)
    (w : Bool) (all : ∀ x, ∃ a, Occurs u w x a) (x y : Nat) :
    ProductionOrder u w x y ↔ y ≠ 0 := by
  constructor
  · intro path
    induction path with
    | @step x y a _ edge =>
      rw [events] at edge
      exact (edge.resolve_left (by omega)).1
    | join _ _ _ right => exact right
  have step (i j : Nat) (ne : j ≠ 0) (lt : j < i+2) : ProductionOrder u w i j := by
    obtain ⟨a,act⟩ := all i
    exact .step act (by rw [events]; exact .inr ⟨ne,lt⟩)
  intro positive
  induction y with
  | zero => exact (positive rfl).elim
  | succ y ih =>
    by_cases z : y = 0
    · exact step x _ positive (by omega)
    exact .join (ih z) (step y _ positive (by omega))

/-- For this convention the realization clause of I.33 is exact if
each actor appears at least once somewhere. The converse uses only
the outgoing edge to x+1. It would fail for permanently absent actors. -/
theorem oldComplete {u : History F (Bool × P) B} {l : Mechanism F B K V}
    {q : Scope F P} (law : DatedExercise q u l)
    (events : ∀ x a, u.event x a = x+2) (possible : ∀ x, ∃ w a, Occurs u w x a) :
    uniform u ↔ Complete production q := by
  rw [completeIff foundation production law]
  constructor
  · intro same v x
    obtain ⟨w,a,act⟩ := possible x
    have path : ProductionOrder u w x (x+1) :=
      .step act (by rw [events]; exact .inr ⟨Nat.succ_ne_zero _,Nat.lt_succ_self _⟩)
    rw [same w v] at path
    obtain ⟨b,here,_⟩ := domain.mpr ⟨_,path⟩
    exact ⟨b,here⟩
  intro all w v
  exact funext fun x => funext fun y => propext
    ((oldOrder u events w (all w) x y).trans (oldOrder u events v (all v) x y).symm)

/-- Thus the fixed order can contain both directions even though
the causes between positive actors are strictly decreasing. -/
theorem oldCycle :
    uniform history ∧ ∀ w, ProductionOrder history w 2 3 ∧
      ProductionOrder history w 3 2 ∧ ¬ F.cause 2 3 := by
  have all (w x) : ∃ a, Occurs history w x a := by
    obtain ⟨a,hit⟩ := (work.dates x w true).mp (.inr (.inl rfl))
    exact ⟨a,true,hit⟩
  have eq := fun w => oldOrder history (fun _ _ => rfl) w (all w)
  exact ⟨fun w v => funext fun x => funext fun y => propext
    ((eq w x y).trans (eq v x y).symm),fun w =>
      ⟨(eq w _ _).mpr (by decide),(eq w _ _).mpr (by decide),by
        rintro (bad|⟨_,bad⟩)
        · contradiction
        exact (by decide : ¬ 3 < 2) bad⟩⟩

/-- An extra reading, not a field of History: require the actor to
cause the assigned event. The sole obstruction on this frame is actor
1. On the remaining domain select the predecessor, fixing 0. -/
theorem eventIff (actors : Nat → Prop) :
    (∃ result : Nat → Nat, ∀ x, actors x → F.cause x (result x)) ↔ ¬ actors 1 := by
  constructor
  · rintro ⟨result,causal⟩ one
    obtain ⟨ne,lt⟩ := (causal 1 one).resolve_left Nat.one_ne_zero
    change result 1 < 1 at lt
    omega
  intro absent
  refine ⟨fun x => x-1,fun x mem => ?_⟩
  have ne : x ≠ 1 := fun eq => absent (eq ▸ mem)
  by_cases zero : x = 0
  · exact .inl zero
  exact .inr ⟨show x-1 ≠ 0 by omega,show x-1 < x by omega⟩

/-- No relabeling of all the old exercises as effects of their actors
is possible. The given labels fail at every positive actor. -/
theorem noRelabel :
    (∀ x a, F.cause x (history.event x a) ↔ x = 0) ∧
    ¬ ∃ label : Nat → Prop → Nat, ∀ w x a, Occurs history w x a → F.cause x (label x a) := by
  constructor
  · intro x a
    exact ⟨fun hit => hit.resolve_right (fun bad => (by omega : ¬ x+2 < x) bad.2),Or.inl⟩
  rintro ⟨label,ok⟩
  obtain ⟨a,act⟩ := (work.dates 1 true true).mp (.inr (.inl rfl))
  exact (eventIff (· = 1)).mp ⟨fun x => label x a,by
    rintro _ rfl
    exact ok true 1 a ⟨true,act⟩⟩ rfl

end Joint
end Ethica.Proofs.I.UnifiedOrder
