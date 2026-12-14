import Ethica.Proofs.DatedWillTests
import Ethica.Proofs.ContributionTests
import Ethica.Proofs.ConceptionTests

namespace Ethica.Proofs.I.ProductionAudit

open PartII EssenceProduction
variable {X A W N H Act K V : Type} {f : Frame X A W} {p : Production f}
  {r : Rules X A} {makes : X → X → Prop} {g : X}

/-- I.25 needs only the inclusion of generated expressions among
the actual ones. This follows from closure in the forward direction
of rule application. No generating rule is needed for extra facts. -/
theorem closed (applyRule : ∀ x, ¬ Substance f x → ∀ a req, r a x req →
    (∀ y, req y → p.express y a) → p.express x a) {x a}
    (tree : Generated p r x a) : p.express x a := by
  induction tree with
  | source _ hit => exact hit
  | apply mode use _ ih => exact applyRule _ mode _ _ use ih

/-- Identify where the I.20 bridge enters. Once the modes
are reached, I.25 for this relation costs just a self-edge at the
source. A global transfer principle suffices. -/
theorem sourceIff (h : Ground f) (p : Production f) (rt : Root f g)
    (compose : ∀ y z x, makes y z → makes z x → makes y x)
    (generated : ∀ x a, Generated p r x a → p.express x a)
    (causes : Productive p r makes) (cover : ForcedCoverage p r) :
    (∀ x, f.cause g x ∧ makes g x) ↔ makes g g := by
  refine ⟨fun all => (all g).2,fun self => ?_⟩
  obtain ⟨s,rs,all⟩ := p18 h p
  rw [rt.1.2 _ rs.1.1.1] at all
  intro x
  refine ⟨(all x).1,?_⟩
  obtain ⟨a,tree⟩ := (coverageIff h).mp cover x
  induction tree with
  | source sub _ => exact (rt.1.2 _ sub).symm ▸ self
  | apply mode rule inputs ih =>
    obtain ⟨y,used,link⟩ := causes _ _ _ mode rule (fun z yes => generated _ _ (inputs z yes))
    exact compose _ y _ (ih y used) link

section
open Witness EssenceProductionTests

/-- Keep the existing productive equations and remove just the
possibility of a cause of the source's essence. The same modal
conclusions hold, but the unrestricted conclusion fails. -/
theorem sourceMissing :
    let rel := fun y x => Path (link true) y x ∧ x ≠ 0
    Ground frame ∧ Solution spread (equations true) spread.express ∧
    ForcedCoverage spread (equations true) ∧ Productive spread (equations true) rel ∧
    (∀ y z x, rel y z → rel z x → rel y x) ∧
    (∀ x, ¬ Substance frame x → rel 0 x) ∧
    (profiles frame).essence 0 = (profiles frame).existence 0 ∧ frame.cause 0 0 ∧
    ¬ ∃ s, Root frame s ∧ ∀ x, frame.cause s x ∧ rel s x := by
  intro rel
  obtain ⟨_,_,_,_,s,rt,all⟩ := multipleSolutions
  rw [only rt.1.1.1] at all
  refine ⟨ground,actualSpread true,allCovered,?_,
    fun y z x left right => ⟨transitive true y z x left.1 right.1,right.2⟩,
    fun x mode => ⟨(all x).2,fun eq => mode (eq.symm ▸ sub)⟩,?_,(all 0).1,?_⟩
  · intro a x req mode rule available
    obtain ⟨y,mem,edge⟩ := everyInput true a x req mode rule available
    exact ⟨y,mem,edge,fun eq => mode (eq.symm ▸ sub)⟩
  · obtain ⟨z,r,eq⟩ := p20 ground (profiles frame) (fun _ _ same => same)
    exact only r.1.1.1 ▸ eq
  rintro ⟨_,_,full⟩
  exact (full 0).2.2 rfl

/-- Keep the old expressions and the essential links without an
entry to the multiples of three. Add an inference giving 1 a
spurious attribute and use it to supply those multiples. -/
def extra : Rules Nat Nat := fun a x req =>
  equations false a x req ∨ (a = 1 ∧ ((x = 1 ∧ req = (· = 0)) ∨ (x % 3 = 0 ∧ req = (· = 1))))

theorem falseInput :
    Ground frame ∧ (∀ y x, (profiles frame).essence x = (profiles frame).existence x →
      frame.cause y x → Path (link false) y x) ∧
    (∀ y z x, Path (link false) y z → Path (link false) z x → Path (link false) y x) ∧
    Productive spread extra (Path (link false)) ∧ ForcedCoverage spread extra ∧
    ¬ Solution spread extra spread.express ∧ ¬ ∃ s, Root frame s ∧
      ∀ x, frame.cause s x ∧ Path (link false) s x := by
  have first : ¬ Substance frame 1 := fun sub => Nat.one_ne_zero (only sub)
  have give {e} (sol : Solution spread extra e) : e 1 1 := by
    apply (sol.2 1 first 1).mpr
    refine ⟨_,.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩,?_⟩
    rintro _ rfl
    exact (sol.1 0 sub 1).mpr (.inl rfl)
  have miss : ¬ spread.express 1 1 := by simp [spread]
  refine ⟨ground,transfer false,transitive false,?_,?_,fun sol => miss (give sol),?_⟩
  · rintro a x req mode (old|⟨rfl,⟨rfl,rfl⟩|⟨_,rfl⟩⟩) available
    · exact everyInput false _ _ _ mode old available
    · exact ⟨0,rfl,.edge (.inr ⟨Nat.one_ne_zero,0,.inr ⟨rfl,.inl ⟨by decide,rfl⟩⟩⟩)⟩
    exact (miss (available 1 rfl)).elim
  · intro e sol x _ _ _
    by_cases zero : x = 0
    · subst x
      exact ⟨0,(sol.1 0 sub 0).mpr (.inl rfl)⟩
    have mode : ¬ Substance frame x := fun ss => zero (only ss)
    by_cases mult : x % 3 = 0
    · refine ⟨1,(sol.2 _ mode _).mpr ⟨_,.inr ⟨rfl,.inr ⟨mult,rfl⟩⟩,?_⟩⟩
      rintro _ rfl
      exact give sol
    refine ⟨x/3,(sol.2 _ mode _).mpr ⟨_,.inl ⟨0,.inr ⟨rfl,.inl ⟨mult,rfl⟩⟩,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact (sol.1 0 sub _).mpr (.inl rfl)
  rintro ⟨_,rt,full⟩
  exact missesThree (only rt.1.1.1 ▸ (full 3).2)

end

/-- I.26's total route at actual histories. This states the exact
work done by enablement and joint answers, prior to uniqueness or
any condition on unrecorded combinations of inputs. -/
theorem actualIff {t : History f H Act} {m : Mechanism f Act K V}
    (h : Ground f) (p : Production f) (law : Governed t m) :
    (∀ w x, ∃ a, t.acts w x a) ↔
      (∀ w x, Follows p (t.source w) x → m.enabled (t.source w) x) ∧
      ∀ w x, m.enabled (t.source w) x → ∃ a, Fits t m w x a := by
  constructor
  · intro all
    have both (w x) : m.enabled (t.source w) x ∧ ∃ a, Fits t m w x a := by
      obtain ⟨a,act⟩ := all w x
      obtain ⟨en,ok⟩ := (law w x a).mp act
      exact ⟨en,a,ok⟩
    exact ⟨fun w x _ => (both w x).1,fun w x _ => (both w x).2⟩
  rintro ⟨en,fit⟩ w x
  obtain ⟨g,rt,_,range,_⟩ := p16 h p.express
  have existsHere : Follows p (t.source w) x := by
    rw [rt.1.2 _ (t.divine w).1]
    exact range.mp p.articulate x
  have on := en w x existsHere
  obtain ⟨a,ok⟩ := fit w x on
  exact ⟨a,(law w x a).mpr ⟨on,ok⟩⟩

section
open DatedWillTests Volition

/-- Even on the dated exercise used in I.32 there is a permanently
present mode with no distinct mediating predecessor. A positive
starting date cannot do the work of the gap in I.28. -/
theorem permanentStart :
    DatedExercise (scope 0) acts ActingTests.rule ∧ DatedLaws (scope 0) ∧
    Acting.Classified (scope 0) ActingTests.rule ∧
    ¬ Substance Witness.frame 1 ∧ Unbounded (scope 0) 1 ∧
    ¬ ∃ y, Link (scope 0) y 1 := by
  refine ⟨work 0,calendar 0,classifies 0,fun s => Nat.one_ne_zero (Witness.only s),
    fun _ _ => .inl (by decide),?_⟩
  rintro ⟨_,edge⟩
  exact (by decide : ¬ 2 ≤ 1) edge.2.2.1.1

/-- A calendar can record every exercise while omitting mediation.
Loss still occurs, and the mechanism really consults 3 for 2.
Transmission along the recorded edges does not restore a missing edge. -/
theorem omittedMediation :
    let q := {scope 0 with via := fun _ _ => False}
    DatedExercise q acts ActingTests.rule ∧ DatedLaws q ∧
    ModeWithGap q 2 ∧ q.present 2 true true ∧ Acting.Input ActingTests.rule 3 2 ∧
    ¬ Acting.Classified q ActingTests.rule ∧ ¬ ∃ y, Link q y 2 := by
  intro q
  have active : Acting.Input ActingTests.rule 3 2 := ⟨false,false,⟨by decide,rfl⟩,rfl⟩
  have law := work 0
  refine ⟨⟨law.law,law.supply,law.dates,law.separate,law.ready,law.stop⟩,
    ⟨(calendar 0).absolute,fun _ _ bad => bad.elim⟩,ActingTests.gap false,
    .inr (.inl rfl),active,?_,?_⟩
  · intro classified
    rcases classified 3 2 (by decide) active with ⟨_,_,bad⟩|⟨_,bad⟩
    · exact (by decide : (2 : Nat) ≠ 1) bad
    exact bad
  rintro ⟨_,edge⟩
  exact edge.2.2.1

/-- I.28 distinguishes the regress of dates from limitation in kind.
The existing witness has a classified calendar with a finite presence
gap and a link, but never records a limit under any classification. -/
theorem gapWithoutLimit :
    DatedExercise (scope 0) acts ActingTests.rule ∧ DatedLaws (scope 0) ∧
    Acting.Classified (scope 0) ActingTests.rule ∧ ModeWithGap (scope 0) 2 ∧
    Link (scope 0) 3 2 ∧ ∀ kind a, ¬ Limited Witness.frame kind a 2 := by
  refine ⟨work 0,calendar 0,classifies 0,ActingTests.gap false,
    ⟨by decide,fun s => (by decide : 3 ≠ 0) (Witness.only s),⟨by decide,rfl⟩,
      .inr ⟨by decide,.inl rfl⟩⟩,?_⟩
  rintro _ _ ⟨_,_,_,_,bad⟩
  exact bad

/-- I.32. Use the same calendar of repeated exercises. The original
production expresses 0 at 1, while 2 expresses only 1. Being dated
through 1 therefore fails to transmit its attribute. -/
theorem noTransmission :
    DatedExercise (linked true) repeatDay ActingTests.rule ∧ DatedLaws (linked true) ∧
    (∀ a y, (linked true).direct a y → Witness.production.express y a) ∧
    Consequence (linked true) 0 2 ∧ ¬ Witness.production.express 2 0 ∧
    ¬ Expression Witness.production (linked true) := by
  have link : Link (linked true) 1 2 :=
    ⟨by decide,fun s => Nat.one_ne_zero (Witness.only s),⟨rfl,rfl,rfl⟩,
      .inr ⟨by decide,.inr (.inl rfl)⟩⟩
  have why := (p22 Witness.ground _ link).2 0 (p21 Witness.ground (linked true) (a := 0) (x := 1) ⟨rfl,rfl⟩).1
  have miss : ¬ Witness.production.express 2 0 := by simp [Witness.production]
  refine ⟨repeated true,always true,?_,why,miss,
    fun fit => miss (expressed Witness.ground (always true) fit why.1)⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact .inr rfl
end

open PowerTests in
/-- I.36. With outputs switched off, compare the old tests grouping
actors by pairs with a silent test. The first still recovers every
attribute. The second respects locality. Neither supplies both facts. -/
theorem probeSeparation :
    let silent : Probe Nat Unit := fun _ _ _ => False
    Ground (arena false) ∧ (arena false).holds true 2 ∧ ¬ (∃ y, (arena false).cause 2 y) ∧
    ReadsPower (pairs false) (fun _ => True) grouped ∧ ¬ LocalProbe (arena false) grouped ∧
    LocalProbe (arena false) silent ∧ ¬ ReadsPower (pairs false) (fun _ => True) silent := by
  intro silent
  have idle : ¬ ∃ y, (arena false).cause 2 y := by simp [arena]
  have incompatible (q : Probe Nat Unit) (locality : LocalProbe (arena false) q)
      (reads : ReadsPower (pairs false) (fun _ => True) q) : False := by
    obtain ⟨y,_,cause,_⟩ := probeEffect (foundation false) (pairs false) locality reads 2 trivial
    exact idle ⟨y,cause⟩
  have clear : ReadsPower (pairs false) (fun _ => True) grouped := by
    intro _ _ u v left right same a _
    obtain ⟨g,rt,_,names,_⟩ := p34 (foundation true) (pairs true)
    apply readsGroups g rt u v left right same
    rw [names]
    exact rt.1.1.2.1 a
  have hidden : LocalProbe (arena false) silent := fun _ _ _ _ _ => Iff.rfl
  exact ⟨foundation false,trivial,idle,clear,fun loc => incompatible grouped loc clear,
    hidden,incompatible silent hidden⟩

open LimitTests in
/-- I.28. Keep both limit tests on the original track but restrict
the kind to the first two positive modes. The boundary at 2 is real
and its predecessor 3 falls outside the kind. -/
theorem lostKind :
    let k := fun x a => kind x a ∧ x ≤ 2
    Ground (model false) ∧ DatedLaws (track false) ∧
    SeparatesLimits (track false) k ∧ RecordsLimits (track false) k ∧
    Link (track false) 3 2 ∧ Limited (model false) k 0 2 ∧
    ¬ SameKind (track false) k ∧ ¬ Limited (model false) k 0 3 := by
  intro k
  have two : k 2 0 := ⟨⟨by decide,rfl⟩,by decide⟩
  have no : ¬ k 3 0 := fun h => (by decide : ¬ 3 ≤ 2) h.2
  have step := adjacent 2 (by decide)
  exact ⟨foundation false,date false,
    fun a x y ne hx hy => separates a x y ne hx.1 hy.1,
    fun a x y ne hx hy => records a x y ne hx.1 hy.1,step,
    ⟨1,by decide,two,⟨⟨by decide,rfl⟩,by decide⟩,.inl ⟨by decide,by decide⟩⟩,
    fun same => no (same 3 2 0 step two),fun ⟨_,_,hit,_⟩ => no hit⟩

end Ethica.Proofs.I.ProductionAudit
