import Ethica.Proofs.EmbodiedDates
import Ethica.Proofs.ExplanatoryLimitsTests

namespace Ethica.Proofs.II.EmbodiedDatesTests
open I DurationKnowledge ConstitutiveActs ConstituentBody PerceptualRange
  PerceptualRangeTests BodilyPresenceTests EmbodiedDates
open ConstituentBodyTests (partner)

/-- Keep the II.28–29 contact active throughout each living state.
Every nonzero node has a different paired source of its dates. -/
def calendar : Scope frame Nat where
  present x v _ := present v x
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = partner x

theorem law : DatedLaws calendar where
  absolute := by intro _ _ _ _ h; exact h.elim
  transmits := by rintro _ x ⟨ne,rfl⟩ v _; exact (pairedDate ne v).mp

theorem support (v n) : LiveAt calendar v n := by
  intro x mode yes
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  have off : partner x ≠ 0 := by unfold partner; split <;> omega
  exact .inr ⟨partner x,⟨by unfold partner; split <;> omega,fun s => off (Witness.only s),
    ⟨ne,rfl⟩,.inr ne⟩,(pairedDate ne _).mpr yes⟩

def record : History frame (State × Nat) Unit where
  initial := (now,0)
  source _ := 0
  divine _ := Witness.divine
  present v y := present v.1 y
  acts v y _ := present v.1 y
  event x _ := x
  precedes _ _ _ := False

theorem active : Exercises ideas calendar record full where
  law := fun v => (AnswerPartsTests.exercises false).law (v.1,())
  dates := fun y v _ => (AnswerPartsTests.exercises false).dates y v ()
  positive := fun v => (AnswerPartsTests.exercises false).positive (v.1,())
  reflects := AnswerPartsTests.reflects false
  somewhere := by
    intro y mode
    obtain ⟨v,_,yes⟩ := (AnswerPartsTests.exercises false).somewhere y mode
    exact ⟨v,0,yes⟩

def start : Clock ideas calendar (· = 23) where
  dates := {
    dated := fun y v _ => clock.dates.dated y v ()
    sound := fun y v _ => clock.dates.sound y v ()
    complete := fun x v _ => clock.dates.complete x v ()
    realized := fun x gap v _ => clock.dates.realized x
      ⟨gap.1,fun all => gap.2 (fun u _ => all u ())⟩ v () }
  time _ := 0
  objects := clock.objects
  entries := clock.entries
  sources := clock.sources

theorem livingPerson : Life system start now 17 :=
  ⟨life.live,life.away,life.thinks,life.mental,life.dep,life.small,life.reduce⟩

theorem kindsAt : TwoKinds start 17 full :=
  fun x obj e mode v _ => AnswerPartsTests.kinds false x obj e mode v ()

theorem past (v) : start.time v ≤ 0 := Nat.le_refl _

theorem both :
    TwoLives start record full now 3 0 past ∧ ¬ Object start 17 8 ∧
    TwoLives start record full now 8 0 past := by
  obtain ⟨_,_,body,external⟩ := lives ground book minimal (AnswerPartsTests.reads false)
    active livingPerson typed eligible rfl (AnswerPartsTests.sensation false) kindsAt free
    law support past
  obtain ⟨outside,iff⟩ := external 8 (fun s => (by decide : (8:Nat) ≠ 0) (Witness.only s))
    (by simp [Clock.occurs,start,calendar,present,now]) (by decide)
  exact ⟨body,outside,iff.mpr (fun all => by simpa [calendar,present] using all none 0)⟩

theorem sameReport : mental now = mental nextState := by
  funext y
  have transfer {v u : State} (alive : u ≠ none) (seen : mental v y) : mental u y := by
    obtain ⟨rep,z,init,_,j,k,hit⟩ := seen
    have eq := (RepeatedPerceptionTests.first.2 _).mp init
    subst z
    have edge := III.EssentialInputs.necessary hit
    simp [full,AnswerPartsTests.mech,AnswerPartsTests.link,AnswerPartsTests.extra,partner] at edge
    refine ⟨rep,_,init,?_,j,k,hit⟩
    change present u y
    have pair : y = 24 ∨ y = 27 := by split at edge <;> omega
    exact .inr ⟨alive,by omega,by omega⟩
  exact propext ⟨transfer (by decide),transfer (by decide)⟩

theorem fixed : KnowsDuration calendar mental 3 now ∧ KnowsDuration calendar mental 8 now := by
  have agree (v) (same : mental now = mental v) : v ≠ none := by
    have yes : mental v 27 := (congrFun same 27).mp (ExplanatoryLimitsTests.missing false).2.1
    have alive := PerceptualRange.living (AnswerPartsTests.exercises false)
      ((RepeatedPerceptionTests.first.1 3).mpr rfl) RepeatedPerceptionTests.first.2 yes
    simpa [frame] using alive
  constructor <;> intro v same n <;> simp [calendar,present,agree v same,now]

/-- Change the future while preserving even the original II.13 premises.
Now *within one calendar* both durations are open at every later date. -/
theorem openDates :
    ∃ c : Run start record full 0,
      (∀ y, Object (c.observation past) 17 y ↔ y = 3) ∧
      Perceived (c.observation past) full now = mental ∧
      ∀ n, 0 < n → diverge c.dates mental 3 now 0 n ∧ diverge c.dates mental 8 now 0 n := by
  obtain ⟨pick,keep,onto,short,unchanged⟩ := schedule now none (by decide) 0 (fun _ => (none,0))
  let c := run ground law support start active pick keep onto
  obtain ⟨alive,admit,felt,allowed,indep⟩ := c.retain past livingPerson
    (domain := domain) (body := 3) eligible (AnswerPartsTests.sensation false) kindsAt free
  have only := (II.p13 ground book minimal (AnswerPartsTests.reads false) c.exercises alive
    typed admit rfl felt allowed indep).1
  refine ⟨c,only,c.perceived past,fun n later => ?_⟩
  have bothAt (y : Nat) (which : y = 3 ∨ y = 8) : diverge c.dates mental y now 0 n := by
    have early : ¬ c.scope.present y now n := by
      rw [c.copy]
      change ¬ present (pick now n).1 y
      rw [short n later]
      rcases which with rfl|rfl <;> simp [present]
    have late : c.scope.present y nextState n := by
      rw [c.copy]
      change present (pick nextState n).1 y
      rw [unchanged nextState (by decide) (by decide)]
      rcases which with rfl|rfl <;> simp [present,nextState]
    have mode : ModeWithGap c.scope y :=
      ⟨fun s => by have z := Witness.only s; omega,fun all => early (all _ _)⟩
    apply (divergeIff ground c.laws c.live c.dates mode).mpr
    refine ⟨⟨now,rfl,?_,early⟩,nextState,sameReport,?_,late⟩
    all_goals
      apply (c.past _ _ (Nat.le_refl _) _).mpr
      rcases which with rfl|rfl <;> simp [calendar,present,now,nextState]
  exact ⟨bothAt _ (.inl rfl),bothAt _ (.inr rfl)⟩

end Ethica.Proofs.II.EmbodiedDatesTests
