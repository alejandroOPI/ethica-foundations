import Ethica.Proofs.ObservedIdentity
import Ethica.Proofs.RealizedReason
import Ethica.Proofs.ProductiveFamily

namespace Ethica.Proofs.II.CommonHistory
open I I.DatedOrder I.Determination JointFoundation IdentitySynthesis
open BodilyJudgment ModeIdentity RenamedQuestions
open PrivationTests (sun viewer both)

/-- The same source explains every mode that occurs, including modes
whose presence never changes. This is a positive reason for occurrence.
It does not make presence of the source *sufficient* for a mode. -/
theorem positive {X A W : Type} {f : Frame X A W} (h : Ground f) (p : Production f) :
    ∃ g, Sole f g ∧ Necessary f g ∧
      (∃ r : Reasons f, ∀ x, r.inner x ↔ x = g) ∧
      (∀ x, x ≠ g → f.cause g x ∧ ∀ w, f.holds w g) ∧
      PresentExplanation f := by
  obtain ⟨g,sole,always⟩ := ((groundCost f).mp h).2.2.2
  obtain ⟨d,root,all⟩ := I.p18 h p
  rw [sole.2 _ root.1.1.1] at all
  have explain : PositiveReason f (· = g) := by
    intro w x _
    by_cases self : x = g
    · exact .inl self
    exact .inr ⟨_,(all x).1,Ne.symm self⟩
  refine ⟨g,sole,always,⟨⟨(· = g),explain,?_⟩,fun _ => Iff.rfl⟩,
    fun x _ => ⟨(all x).1,always⟩,?_⟩
  · rintro _ ⟨w,no⟩ rfl
    exact no (always w)
  exact fun x w v _ no => ⟨g,(all x).1,fun eq => no (eq ▸ always v),always w⟩

/-- If exercises are read at one selected date per world, exact
agreement with world presence forces the diagonal. There cannot
be simultaneous agreement at every date. -/
theorem calendarCost (time : Bool → Bool) :
    (∀ w x, F.holds w x ↔ ∃ a, series.acts (w,time w) x a) ↔ time = id := by
  constructor
  · intro align
    funext w
    have eq := (align w 4).trans (BodilyJudgment.work.dates 4 w (time w)).symm
    change ((4 : Nat) = 0 ∨ w = true) ↔ ((4 : Nat) = 0 ∨ time w = true) at eq
    change time w = w
    cases w <;> cases e : time _ <;> simp_all
  rintro rfl w x
  exact BodilyJudgment.work.dates x w w

/-- A common law determines the same order but not the same
inventories. Agreement is at the level of occurrence somewhere.
A fixed source alone cannot settle the world's inventory. -/
theorem noCollapse :
    (∀ w v, ProductionOrder series w = ProductionOrder series v) ∧
    (∀ x, ∃ a, ∀ w b, Occurs series w x b ↔ b = a) ∧
    (∀ w, ∃ a, series.acts (w,true) viewer.body a) ∧
    ¬ Necessary F viewer.body ∧
    ¬ ∃ decidePresence : Prop → Prop, ∀ w, decidePresence (F.holds w 0) ↔ F.holds w viewer.body := by
  refine ⟨productionOrder.2.1,unified.2.2.2.2.2,fun _ => ⟨_,.inr rfl,rfl⟩,
    fun yes => (by decide : ¬ ((4 : Nat) = 0 ∨ false = true)) (yes false),?_⟩
  rintro ⟨d,all⟩
  have eq : F.holds false 0 = F.holds true 0 := propext (iff_of_true (.inl rfl) (.inl rfl))
  have yes := (all true).mpr (.inr rfl)
  rw [← eq] at yes
  exact (by decide : ¬ ((4 : Nat) = 0 ∨ false = true)) ((all false).mp yes)

/-- Spell out the positive case jointly. The observer, verdict and
production law are fixed before the trial is selected. No claim of
uniqueness of the law is a premise or a conclusion. -/
theorem together :
    (∃ g, Sole F g ∧ Necessary F g ∧ (∃ r : Reasons F, ∀ x, r.inner x ↔ x = g) ∧
      (∀ x, x ≠ g → F.cause g x ∧ ∀ w, F.holds w g) ∧ PresentExplanation F) ∧
    Plenitude shared.express (F.has 0) ∧
    (∀ x, F.cause 0 x ∧ book.makes 0 x) ∧
    (∀ w v, ProductionOrder series w = ProductionOrder series v) ∧
    DatedExercise dates series mechanism ∧ AnswerOrder.Effective mechanism ∧
    Parallel literal ∧ (∃ e, Compare literal e mechanism) ∧
    (∀ r : Reading F, (∃ e, Compare r e mechanism) → ∀ x, r.idea x = x) ∧
    (∀ x, x ≠ 0 → ∃ s : Nat → Nat, s 0 = x ∧ Function.Injective s ∧
      ∀ i, ModeWithGap dates (s i) ∧ Link dates (s (i+1)) (s i) ∧
        ConstrainedBy living (s i) (s (i+1))) ∧
    ∀ s : Bool, let q := sun.about s true
      ¬ Profiles.Settled (fun t => sun.about t false) RealizedReason.diagonal s ∧
      (RealizedReason.diagonal s ↔ s = true) ∧
      (∀ v, LiteralVerdict.Responds mechanism q v ↔ v = literal.idea q) ∧
      ¬ FreeCause series (literal.idea q) ∧
      ∀ w, ∃ a b, Directs series mechanism book.makes (w,true) 0 (literal.idea q) a ∧
        Directs series mechanism book.makes (w,true) 0 (literal.idea viewer.body) b ∧
        (b.report q ↔ a.reply) ∧ (a.reply ↔ s = true) ∧
        ∀ sign, sun.verdict both id s False sign ↔ (a.reply ↔ sign = true) := by
  refine ⟨positive foundation shared,abundance.1,productionOrder.1,productionOrder.2.1,
    BodilyJudgment.work,effective,unified.2.2.1,(RenamedQuestions.identity _).mpr (fun _ => rfl),
    fun r => (RenamedQuestions.identity r).mp,fun x pos => (IdentitySynthesis.constraints x pos).2.2,?_⟩
  intro s q
  have disc := RealizedReason.discriminate s
  refine ⟨disc.2.2.2.2,disc.2.1,LiteralVerdict.identity s,
    (IdentitySynthesis.constraints q (by cases s <;> decide)).2.1,fun w => ?_⟩
  obtain ⟨v,a,b,hit,_,_,left,right,same,sign,answer,_⟩ := (LiteralVerdict.judgment w s 0).2
  rw [(LiteralVerdict.identity _ _).mp hit] at left
  exact ⟨_,_,left,right,same,sign,answer⟩


/-- On the actual frame limitation has no entries. Even allowing a
different limiting relation, the order itself prevents *every*
positive actor from being limited under the two boundary tests.
The proposed kind here comprises exactly the positive actors. -/
theorem finiteCost {f : Frame Nat Nat Bool} (q : Scope f Bool)
    (kind : Nat → Nat → Prop) (a : Nat)
    (modes : ∀ x, kind x a ↔ 0 < x)
    (noSeed : ∀ x, ¬ q.direct a x)
    (links : ∀ y x, Link q y x ↔ 0 < x ∧ x < y)
    (sep : SeparatesLimits q kind) (record : RecordsLimits q kind) (x : Nat) :
    Limited f kind a x ↔ 1 < x := by
  constructor
  · rintro ⟨y,ne,own,their,bound⟩
    obtain ⟨s,ok,other,no⟩ := sep a x y ne own their bound
    have pos := (modes x).mp own
    have atY := (modes y).mp their
    exact Nat.lt_of_not_ge fun small =>
      no (ok.2 _ _ ((links y x).mpr ⟨pos,by omega⟩) other)
  intro big
  have own := (modes x).mpr (by omega)
  have one := (modes 1).mpr (by decide)
  refine ⟨1,by omega,own,one,record a x 1 (by omega) own one (fun n => n ≤ 1)
    ⟨fun n hit => (noSeed n hit).elim,?_⟩ (by decide) (by omega)⟩
  intro y z link le
  exact Nat.le_trans (Nat.le_of_lt ((links _ _).mp link).2) le

theorem gapWithoutLimit :
    (∀ x, x ≠ 0 → ModeWithGap dates x ∧
      ∀ kind a, ¬ Limited F kind a x) ∧
    (∀ y x, Link dates y x ↔ 0 < x ∧ x < y) ∧
    (∀ a x, ¬ dates.direct a x) := by
  refine ⟨fun x ne => ⟨BodilyJudgment.gap x ne,fun _ _ ⟨_,_,_,_,no⟩ => no⟩,
    fun y x => ⟨fun h => h.2.2.1,?_⟩,fun _ _ h => h⟩
  rintro ⟨pos,lt⟩
  exact ⟨by omega,fun sub => (by have := Tests.sole _ sub; omega),
    ⟨pos,lt⟩,.inr ⟨Nat.ne_of_gt pos,lt⟩⟩


/-- Change only the interpretation of limitation. This witnesses
consistency of both tests without using them on the unchanged F. -/
def withLimits : Frame Nat Nat Bool :=
  { F with limitedBy x y := 0 < y ∧ y < x }

def calendar : Scope withLimits Bool :=
  ⟨dates.present,dates.direct,dates.via⟩

def positiveKind (x _ : Nat) := 0 < x

theorem sharp :
    SeparatesLimits calendar positiveKind ∧ RecordsLimits calendar positiveKind ∧
    ∀ a x, Limited withLimits positiveKind a x ↔ 1 < x := by
  have links (y x) : Link calendar y x ↔ 0 < x ∧ x < y := gapWithoutLimit.2.1 y x
  have sep : SeparatesLimits calendar positiveKind := by
    intro a x y _ _ _ h
    refine ⟨(· ≤ y),⟨fun _ hit => hit.elim,?_⟩,Nat.le_refl _,Nat.not_le.mpr h.2⟩
    intro u v edge le
    exact Nat.le_trans (Nat.le_of_lt ((links _ _).mp edge).2) le
  have record : RecordsLimits calendar positiveKind := by
    intro _ x y ne px py s ok yes no
    change 0 < x at px
    exact ⟨py,Nat.lt_of_not_ge fun le => no (ok.2 _ _ ((links y x).mpr ⟨px,by omega⟩) yes)⟩
  exact ⟨sep,record,fun a => finiteCost calendar positiveKind a (fun _ => Iff.rfl)
    (fun _ h => h) links sep record⟩

end Ethica.Proofs.II.CommonHistory
