import Ethica.Proofs.FixedSource

namespace Ethica.Proofs.II.LiteralVerdict
open I I.Determination JointFoundation IdentitySynthesis BodilyJudgment
open PrivationTests (sun viewer both)
open III.EssentialInputs

/-- Recognize a reply to q by its sensitivity to a report about q.
The bearer v and the reporting site are left open. A negative answer
can pass this test. The intervention need not be another history. -/
def Responds (m : Mechanism F Act Key Value) (q v : Nat) :=
  ∃ y, sensitive m (y,.report q) (v,.reply)

/-- The law consults the report indexed by the recipient. This
routing choice, rather than the sign of a reply, individuates it. -/
theorem address (q v : Nat) :
    Responds mechanism q v ↔ v = q ∧ 0 < q ∧ q < viewer.mind := by
  constructor
  · rintro ⟨y,hit⟩
    have edge := necessary hit
    have use : (v = 0 ∧ (y,Key.report q) = (0,Key.name)) ∨
        (y,Key.report q) = (viewer.mind,Key.report v) := edge.2
    rcases use with ⟨_,bad⟩ | eq
    · cases bad
    cases eq
    have cause := edge.1.resolve_left (by decide : viewer.mind ≠ 0)
    exact ⟨rfl,Nat.pos_of_ne_zero cause.1,cause.2⟩
  rintro ⟨rfl,pos,lt⟩
  let pulse : Inputs := fun y j z => (y,j) = (viewer.mind,Key.report v) ∧ z = .inr True
  refine ⟨viewer.mind,0,rooted,pulse,(fun _ _ _ => False),fun y j ne => ?_,?_⟩
  · funext z
    exact propext (iff_of_false (fun h => ne h.1) id)
  intro equal
  have hit : reply v pulse := .inr ⟨.inr ⟨Nat.ne_of_gt pos,lt⟩,rfl,rfl⟩
  have bad : reply v (fun _ _ _ => False) := (Sum.inr.inj equal).mp hit
  exact bad.elim And.right And.right

theorem site (y q v : Nat) :
    sensitive mechanism (y,.report q) (v,.reply) ↔
      y = viewer.mind ∧ v = q ∧ 0 < q ∧ q < viewer.mind := by
  have only (z) (hit : sensitive mechanism (z,.report q) (v,.reply)) :
      z = viewer.mind := by
    rcases (necessary hit).2 with ⟨_,bad⟩|eq
    · cases bad
    exact congrArg Prod.fst eq
  refine ⟨fun h => ⟨only y h,(address _ _).mp ⟨_,h⟩⟩,?_⟩
  rintro ⟨rfl,valid⟩
  obtain ⟨z,hit⟩ := (address q v).mpr valid
  exact only z hit ▸ hit

/-- The pairing compares identical keys, including the numerical
topic of each report. A relabelling of the keys is not covered.
Only the necessity direction needs the law's full effectiveness. -/
theorem rigidity (d : ModeIdentity.Reading F) :
    SharedSource.Paired d mechanism ↔ ∀ x, d.idea x = x := by
  constructor
  · intro paired
    obtain ⟨y,hit⟩ := (address 1 1).mpr ⟨rfl,by decide,by decide⟩
    have moved := (SharedSource.sensitivity paired (d.idea y) 1 (.report 1) .reply).mpr
      ⟨y,rfl,hit⟩
    have fixed := ((address 1 (d.idea 1)).mp ⟨_,moved⟩).1
    exact SharedSource.rigidity (SharedSource.incoming paired effective) 1 Nat.one_ne_zero fixed
  intro fixed g _ x k u v
  have eq : d.idea = id := funext fixed
  rw [eq]
  exact Iff.rfl

theorem identity (s : Bool) (v : Nat) :
    Responds mechanism (sun.about s true) v ↔ v = literal.idea (sun.about s true) := by
  rw [address]
  exact ⟨And.left,fun yes => ⟨yes,by cases s <;> decide,by cases s <;> decide⟩⟩

/-- The same individual supplies the bodily and mental occurrence.
The two external contributors to 2 remain detectable after fixing
the source. Perception here concerns the image, not a sensory
presentation of the two later measurements. -/
theorem perception (w t : Bool) :
    let e := sun.about false false
    let m := literal.idea viewer.body
    (InTheObject.Happens dates mechanism w t m (literal.idea e) ↔ t = true) ∧
    (InTheObject.Happens dates FixedSource.fixed w t m (literal.idea e) ↔ t = true) ∧
    (InTheObject.Happens dates mechanism w t (literal.idea 5) (literal.idea e) ↔ t = true) ∧
    ((∃ a, series.acts (w,t) m a) ↔
      t = true) := by
  intro e m
  have body : F.cause m (literal.idea e) := .inr ⟨by decide,show 2 < 4 by decide⟩
  have other : F.cause (literal.idea 5) (literal.idea e) := .inr ⟨by decide,show 2 < 5 by decide⟩
  have day : dates.present (literal.idea e) w t ↔ t = true :=
    or_iff_right (by decide : literal.idea e ≠ 0)
  have act : (∃ a, series.acts (w,t) m a) ↔ t = true :=
    (BodilyJudgment.work.dates m w t).symm.trans (or_iff_right (by decide : m ≠ 0))
  simp only [InTheObject.Happens,day,effective _ _ body,effective _ _ other,
    (FixedSource.boundary _ _).mpr ⟨body,by decide⟩,act,and_true,and_self]

/-- Recover the individual from the constituent inventory, and the
image from the perception record. Sensitivity alone is too weak. -/
theorem subject (x : Nat) :
    (ConstituentBody.Object IdentitySynthesis.clock viewer.subject x ↔
      x = literal.idea viewer.body) ∧
    EmbodimentAudit.carried literal PrivationTests.sight viewer.sees
      (ModeIdentity.recode literal sun false false) ∧
    (InTheObject.Happens dates mechanism true true x 2 ↔ x = 0 ∨ 2 < x) := by
  refine ⟨IdentitySynthesis.body.1 x,⟨2,(perceptionReport viewer foundation 2 rfl).1,?_⟩,?_⟩
  · exact congrArg literal.idea (PrivationTests.sight.faithful 2).symm
  constructor
  · rintro ⟨_,j,k,hit⟩
    exact (mechanism.causal _ _ (necessary hit)).imp_right And.right
  intro edge
  exact ⟨.inr rfl,effective x 2 (edge.imp_right (fun lt => ⟨by decide,lt⟩))⟩

/-- A single test at a literal individual, at the living date.
The two trials choose distinct questions. The judgments use their
own replies, including the negative one. -/
theorem judgment (w s : Bool) (n : Nat) :
    let q := sun.about s true
    let m := literal.idea viewer.body
    (∀ t, IdentitySynthesis.observe (Nat.rec m (fun _ y => literal.idea y) n) s =
      IdentitySynthesis.observe (Nat.rec m (fun _ y => literal.idea y) n) t → s = t) ∧
    ∃ v a b, Responds mechanism q v ∧ (∀ u, Responds mechanism q u → u = v) ∧
      HumanEssence.Reciprocal F v (literal.idea q) ∧
      Directs series mechanism book.makes (w,true) 0 v a ∧
      Directs series mechanism book.makes (w,true) 0 m b ∧
      (b.report q ↔ a.reply) ∧ (a.reply ↔ s = true) ∧
      (∀ sign, sun.verdict both id s False sign ↔ (a.reply ↔ sign = true)) ∧
      ConstrainedBy living v 0 ∧ ¬ FreeCause series v := by
  intro q m
  have pos : q ≠ 0 := by cases s <;> decide
  have act (y) : series.acts (w,true) y (output true y) := ⟨.inr rfl,rfl⟩
  have sign := polarity (Nat.pos_of_ne_zero pos) (act q)
  have eq : (output true q).reply ↔ s = true :=
    sign.trans (by cases s <;> decide)
  obtain ⟨g,r,direct⟩ := I.p26 foundation shared book law work.supply
  rw [rooted.1.2 _ r.1.1.1] at direct
  have c := IdentitySynthesis.constraints q pos
  refine ⟨?_,q,output true q,output true m,(identity s q).mpr rfl,
    fun u h => (identity s u).mp h,⟨fun _ => Iff.rfl,.self _,.self _⟩,
    (direct _ _ _).1.mp (act q),(direct _ _ _).1.mp (act m),
    (IdentitySynthesis.measured s).trans eq.symm,eq,
    fun sign => (IdentitySynthesis.answerAt s sign).1,c.1,c.2.1⟩
  intro t same
  have stable : Nat.rec m (fun _ y => literal.idea y) n = viewer.body := by
    clear same
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  rw [stable] at same
  exact (certainty s n).2.1 t same

/-- For any paired reading, and any conception or state test,
the measured idea is present exactly when a responsive act is.
The sign is read from that act's exercise. No uniqueness axiom for
acts is used here. The hypothesis on routing is law-specific. -/
theorem volition (r : ModeIdentity.Reading F) (paired : SharedSource.Paired r mechanism)
    (s : Bool) (present : Nat → Prop) :
    let q := sun.about s true
    (present (r.idea q) ↔ ∃ v, Responds mechanism q v ∧ present v) ∧
    (∀ v, Responds mechanism q v → v = r.idea q ∧ ¬ FreeCause series v ∧
      ∀ w a, series.acts (w,true) v a → (a.reply ↔ s = true)) ∧
    ¬ Responds mechanism q (PrivationTests.sight.idea q) := by
  intro q
  have eq (v) : Responds mechanism q v ↔ v = r.idea q := by
    rw [(rigidity r).mp paired]
    exact identity s v
  refine ⟨⟨fun p => ⟨_,(eq _).mpr rfl,p⟩,?_⟩,?_,?_⟩
  · rintro ⟨v,h,p⟩
    exact (eq _).mp h ▸ p
  · intro v h
    refine ⟨(eq v).mp h,?_⟩
    have same : v = q := (identity s v).mp h
    subst v
    have pos : 0 < q := by cases s <;> decide
    exact ⟨(IdentitySynthesis.constraints q (Nat.ne_of_gt pos)).2.1,
      fun _ _ act => (polarity pos act).trans (by cases s <;> decide)⟩
  intro bad
  exact (show PrivationTests.sight.idea q ≠ literal.idea q by cases s <;> decide)
    ((identity s _).mp bad)

/-- Keep the replies of every exercised mode but read no report
for them. The source's rule and every availability test stay put. -/
noncomputable def bypass : Mechanism F Act Key Value where
  enabled := mechanism.enabled
  test := test
  uses a b := mechanism.uses a b ∧ (b.1 = 0 ∨ b.2 ≠ .reply)
  causal _ _ h := h.1.1
  answer g x k u := match k with
    | .reply => if x = 0 then mechanism.answer g x .reply u else test (output true x) .reply
    | _ => mechanism.answer g x k u
  localAnswer := by
    intro g x k u v same
    cases k with
    | reply =>
      by_cases zero : x = 0
      · subst x
        simp only [↓reduceIte]
        exact mechanism.localAnswer _ _ _ _ _ (fun y j h => same y j ⟨h,.inl rfl⟩)
      simp [zero]
    | _ => exact mechanism.localAnswer _ _ _ _ _ (fun y j h => same y j ⟨h,.inr (by intro eq; cases eq)⟩)

theorem sameHistory : Governed series bypass := by
  intro i x a
  constructor
  · intro hit
    obtain ⟨enable,fit⟩ := (law i x a).mp hit
    refine ⟨enable,fun k => ?_⟩
    cases k with
    | reply =>
      by_cases zero : x = 0
      · subst x; exact fit .reply
      have day := hit.1.resolve_left zero
      have eq : a = output true x := (show a = output i.2 x from hit.2).trans (by rw [day])
      simp [bypass,zero,eq]
    | _ => exact fit _
  rintro ⟨_,fit⟩
  have yes : supplied x (Readout series mechanism i) := by
    apply Classical.byContradiction
    intro no
    have eq : answer x .name (Readout series mechanism i) = answer x .check (Readout series mechanism i) :=
      (fit .name).symm.trans (fit .check)
    simp [answer,no] at eq
  have here := (available i x).mp yes
  have hit : series.acts i x (output i.2 x) := ⟨here,rfl⟩
  have other := ((law i x _).mp hit).2
  refine ⟨here,separate _ _ (fun k => ?_)⟩
  cases k with
  | reply =>
    by_cases zero : x = 0
    · subst x; exact (fit .reply).trans (other .reply).symm
    have day := here.resolve_left zero
    simpa only [bypass,zero,↓reduceIte,day] using fit .reply
  | name => exact (fit .name).trans (other .name).symm
  | check => exact (fit .check).trans (other .check).symm
  | report q => exact (fit (.report q)).trans (other (.report q)).symm

theorem limit :
    AnswerOrder.Effective bypass ∧ SharedSource.Paired literal bypass ∧
    (∀ i x j z, Readout series bypass i x j z ↔ Readout series mechanism i x j z) ∧
    ∀ q v, ¬ Responds bypass q v := by
  refine ⟨?_,SharedSource.literalLaw _,fun _ _ _ _ => Iff.rfl,?_⟩
  · intro y x edge
    by_cases zero : x = 0
    · subst x
      obtain ⟨k,diff⟩ := deletion y 0 edge
      refine ⟨.name,k,0,rooted,live,remove y,fun z j ne =>
        funext fun a => propext (and_iff_right ne).symm,?_⟩
      cases k <;> simpa only [bypass,mechanism,ite_true] using diff
    have yes : supplied x live := (available _ _).mpr (.inr rfl)
    have no : ¬ supplied x (remove y) := by
      rintro (bad|all)
      · exact zero bad
      obtain ⟨_,ne,_⟩ := all y edge
      exact ne rfl
    refine ⟨.name,.check,0,rooted,live,remove y,fun z j ne =>
      funext fun a => propext (and_iff_right ne).symm,?_⟩
    change answer x .check live ≠ answer x .check (remove y)
    simp [answer,yes,no]
  rintro q v ⟨y,hit⟩
  have h := necessary hit
  have zero : v = 0 := h.2.resolve_right (fun bad => bad rfl)
  subst v
  have zeroSource : y = 0 := h.1.1.resolve_right (fun bad => bad.1 rfl)
  subst y
  rcases h.1.2 with ⟨_,eq⟩|eq
  · cases eq
  exact (by decide : 0 ≠ viewer.mind) (congrArg Prod.fst eq)

end Ethica.Proofs.II.LiteralVerdict
