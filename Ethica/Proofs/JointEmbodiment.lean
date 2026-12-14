import Ethica.Proofs.BodilyPresence
import Ethica.Proofs.JointVerdict

namespace Ethica.Proofs.II.JointEmbodiment
open I PartII JointFoundation PrivationTests ConstitutiveActs ConstituentBody
open JointVerdict (selected)

theorem diagonal {x : Nat} (hi : 2 ≤ x) (w : Bool) :
    selected.present x w () ↔ F.holds w x :=
  (work.dates x w w).trans (align hi w).symm

theorem largeIdea (x : Nat) : 2 ≤ sight.idea x := by
  change 2 ≤ 3*x+3
  omega

/-- Date a representation by its referent. Object 1 has no gap on
the selected calendar, so realization does not apply to it. -/
def dating : Dating sight selected where
  dated y w t := selected.present (sight.object y) w t
  sound _ _ _ := id
  complete := by intro x w t; rw [sight.faithful]; exact id
  realized := by
    intro x gap w t
    have hi : 2 ≤ x := by
      apply Classical.byContradiction
      intro miss
      have low := Nat.lt_of_not_ge miss
      exact gap.2 (fun _ _ => .inl (Nat.le_of_lt_succ low))
    rw [sight.faithful,diagonal (largeIdea x),diagonal hi]
    change ((3*x+3 = 0 ∨ w = true) ↔ (x = 0 ∨ w = true))
    simp [show x ≠ 0 by omega]

def clock : Clock sight selected viewer.act where
  dates := dating
  time _ := ()
  objects := by
    intro x yes w
    change 3*x+3 = 15 at yes
    exact diagonal (by omega) w
  entries := by
    intro x yes w
    change 3*x+3 = 15 at yes
    have hi : 2 ≤ x := by omega
    exact (dating.realized _ ⟨(gap hi).1,fun all =>
      (by omega : x ≠ 0) (((diagonal hi false).mp (all false ())).resolve_right
        Bool.false_ne_true)⟩ w ()).mpr
  sources _ sub _ := .inl (by rw [Tests.sole _ sub]; decide)

theorem life : Life production clock true viewer.subject where
  live := .inr rfl
  away := viewer.transient
  thinks := by
    intro w
    constructor
    · intro live
      exact ⟨15,rfl,(diagonal (x := 15) (by decide) w).mpr
        (.inr (live.resolve_left (by decide)))⟩
    rintro ⟨y,hy,here⟩
    change y = 15 at hy
    subst y
    exact .inr (((diagonal (x := 15) (by decide) w).mp here).resolve_left (by decide))
  mental := by rintro _ rfl; exact .inr rfl
  dep := by rintro _ rfl ne; exact (ne rfl).elim
  small := ⟨true,.inr rfl,[15],fun _ eq _ => List.mem_singleton.mpr eq⟩
  reduce := by
    intro u v hu hv
    have l := hu.resolve_left (by decide)
    have r := hv.resolve_left (by decide)
    subst u v
    exact ⟨true,.inr rfl,fun _ _ ok => ⟨ok,ok⟩⟩

/-- Every constituent referent persists. In this two-world frame all
individuals are present whenever this subject is. Counting persistent
objects therefore tests exactly which ideas were admitted. -/
theorem persistence {part : Nat → Prop} {c : Clock sight selected part}
    (l : Life production c true viewer.subject) (x : Nat) :
    Object c viewer.subject x ↔ part (sight.idea x) := by
  rw [EmbodimentAudit.objectIff c l.away l.thinks]
  exact and_iff_left (fun _ live => .inr (live.resolve_left (by decide)))

theorem identified :
    (∀ x, Object clock viewer.subject x ↔ x = viewer.body) ∧
    (∀ x, Essential F F.holds viewer.subject (EmbodimentAudit.carried literal sight viewer.act)
      (literal.idea x) ↔ x = viewer.body) := by
  have only (x) : Object clock viewer.subject x ↔ x = viewer.body := by
    rw [persistence life]
    change 3*x+3 = 15 ↔ x = 4
    omega
  exact ⟨only,fun x => (EmbodimentAudit.transfer literal clock life.away life.thinks
    (fun _ _ _ => Iff.rfl) x).trans (only x)⟩

/-- The literal designation carries the exercise dates. Its thought
aspect cannot also be justified by the current production labels. -/
theorem literalBoundary :
    literal.aspect viewer.body literal.extension ∧
    literal.aspect viewer.body literal.thought ∧
    ¬ production.express (literal.idea viewer.body) literal.thought := by
  refine ⟨.inr viewer.extended,.inl rfl,?_⟩
  change ¬ ((4 : Nat) = 0 ∨ (2 : Nat) = 0)
  decide

open III.EssentialInputs InTheObject

/-- On the governed rule, even the input and output test indices
are forced. The supplier's first test controls the second test only. -/
theorem sensitivity (x e : Nat) (j k : Bool) :
    sensitive rule (x,j) (e,k) ↔ 2 ≤ e ∧ x = e+1 ∧ j = false ∧ k = true := by
  constructor
  · intro hit
    have use := necessary hit
    refine ⟨use.1.1,use.1.2,use.2,?_⟩
    obtain ⟨g,_,u,v,_,diff⟩ := hit
    cases k
    · exact (diff (propext ⟨fun _ => .inr (.inl rfl),fun _ => .inr (.inl rfl)⟩)).elim
    rfl
  rintro ⟨large,rfl,rfl,rfl⟩
  refine ⟨0,rooted,(fun y l _ => (y,l) = (e+1,false)),(fun _ _ _ => False),?_,?_⟩
  · intro y l miss
    exact funext fun _ => propext ⟨miss,False.elim⟩
  intro eq
  have no := Eq.mp eq (.inr (.inr rfl))
  exact (no.resolve_left (by change ¬ e ≤ 1; omega)).elim (by decide : true ≠ false) id

theorem happens (x e : Nat) :
    Happens selected rule true () x e ↔ 2 ≤ e ∧ x = e+1 := by
  constructor
  · rintro ⟨_,j,k,hit⟩
    obtain ⟨hi,eq,_⟩ := (sensitivity _ _ _ _).mp hit
    exact ⟨hi,eq⟩
  rintro ⟨hi,eq⟩
  exact ⟨.inr (.inl rfl),false,true,(sensitivity _ _ _ _).mpr ⟨hi,eq,rfl,rfl⟩⟩

/-- A genuine obstruction to II.12 on the named presentation.
The actual sensitive input 3 to 2 would have to reappear as 12 to
9. The rule at 9 consults 10. -/
theorem noReflection : ¬ IdeaInputs.Reflects sight rule := by
  intro transfer
  have hit := (sensitivity 3 2 false true).mpr ⟨by decide,rfl,rfl,rfl⟩
  have next := InTheObject.reflection transfer hit
  exact (by decide : (12 : Nat) ≠ 9+1) ((sensitivity _ _ _ _).mp next).2.1

/-- No compatible choice of constituent acts can supply the II.13
sensation premise. Every member occurs whenever this person lives.
Dependence forces each persistent act to be a designated idea, whereas
the only sensitive input to an idea is never itself such an idea. -/
theorem noSensation {part : Nat → Prop} {c : Clock sight selected part}
    (l : Life production c true viewer.subject) (body : Nat) :
    ¬ Sensation c rule viewer.subject body := by
  intro sensation
  obtain ⟨e,y,mem,⟨_,j,k,hit⟩,_⟩ := sensation true l.live
  have essential : Essential F c.occurs viewer.subject part y := by
    refine ⟨mem,fun w => ⟨fun ok => (l.thinks w).mpr ⟨_,mem,ok⟩,?_⟩⟩
    intro live
    have eq := live.resolve_left (by decide)
    subst w
    exact .inr (.inl rfl)
  have designated := ConstitutiveActs.idea l.thinks l.dep essential
  have edge := ((sensitivity _ _ _ _).mp hit).2.1
  change 3*sight.object y+3 = y at designated
  change y = 3*e+3+1 at edge
  omega

/-- The observer's report and the rule give different answers to
the question of who supplies the perceived event. Under literal
identity the same incoming edges remain. Composing two edges on
individuals reaches 4, but no middle test can transmit that change. -/
theorem disputedEvent :
    viewer.event viewer.body 2 ∧ viewer.sees (sight.idea 2) ∧
    F.cause viewer.body 2 ∧
    (∀ x, Happens selected rule true () (literal.idea x) (literal.idea 2) ↔ x = 3) ∧
    (∀ x, (∃ z, Happens selected rule true () x z ∧
      Happens selected rule true () z 2) ↔ x = viewer.body) ∧
    ¬ ∃ x z e j k l, sensitive rule (x,j) (z,k) ∧ sensitive rule (z,k) (e,l) := by
  refine ⟨rfl,(perceptionReport viewer foundation 2 rfl).1,
    .inr ⟨by decide,show 2 < 4 by decide⟩,?_,?_,?_⟩
  · intro x
    exact (happens x 2).trans (and_iff_right (by decide))
  · intro x
    constructor
    · rintro ⟨z,a,b⟩
      rw [happens] at a b
      change x = 4
      omega
    rintro rfl
    exact ⟨3,(happens _ _).mpr ⟨by decide,rfl⟩,(happens _ _).mpr ⟨by decide,rfl⟩⟩
  rintro ⟨x,z,e,j,k,l,a,b⟩
  exact (by decide : true ≠ false) (((sensitivity _ _ _ _).mp a).2.2.2.symm.trans
    ((sensitivity _ _ _ _).mp b).2.2.1)

open PerceptualRange BodilyPresence

/-- II.14, II.15 and II.19 use distinct notions of multiplicity.
All three fail on the governed mechanism, even before asking which
individuals have the right aspect. -/
theorem oneInput (body : Nat) :
    (∀ locus w e, ¬ Received clock rule locus body w e) ∧
    (∀ {J : Type} (pieces : J → Nat) background,
      ¬ AnswerParts.Formation rule body pieces background) ∧
    ¬ Renewal sight rule body := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ ⟨_,_,⟨_,j,k,h⟩,x,ne,_,_,l,m,o⟩
    exact ne (((sensitivity _ _ _ _).mp o).2.1.trans
      ((sensitivity _ _ _ _).mp h).2.1.symm)
  · intro J pieces background form
    have stock : AnswerParts.Suffices rule body (· = body+1) :=
      AnswerParts.fromList fun _ _ _ hit => hit.1.2
    obtain ⟨a,b,diff⟩ := form.many
    exact diff (form.distinct ((form.needed _ stock a).trans (form.needed _ stock b).symm))
  rintro ⟨x,y,ne,⟨_,_,_,j,k,h⟩,_,_,_,l,m,o⟩
  exact ne (((sensitivity _ _ _ _).mp h).2.1.trans
    ((sensitivity _ _ _ _).mp o).2.1.symm)

/-- The report-level II.16–17 result survives. Its trace index is
elapsed time in the existing record, independent of the two worlds.
The report is never an instance of the sensitivity-based perception
test in II.14, even if all events are monitored. -/
theorem report :
    IdeaOrder F sight (sight.idea viewer.body) (sight.idea 2) ∧
    IdeaOrder F sight (sight.idea 5) (sight.idea 2) ∧
    (∀ n, Appears viewer entry (fun _ _ => False) n 5) ∧
    (∀ w y, ¬ Perceived clock rule true w y) ∧
    ∀ select w, ¬ AffectionEvidence clock rule true viewer.body select w := by
  obtain ⟨_,body,other⟩ := perceivedAffection viewer foundation (e := 2) (other := 5) rfl
    ⟨disputedEvent.2.2.1,.inr ⟨by decide,show 2 < 5 by decide⟩⟩
  have none (w y) : ¬ Perceived clock rule true w y := by
    rintro ⟨eq,z,first,_,j,k,hit⟩
    have act := first.1.1
    have input := ((sensitivity _ _ _ _).mp hit).2.1
    change z = 15 at act
    change 3*sight.object y+3 = y at eq
    omega
  refine ⟨body,other,fun n => (afterLearning n).2.1 n (Nat.le_refl _),none,?_⟩
  rintro _ w ⟨_,_,_,_,_,seen,_⟩
  exact none w _ seen

/-- II.19–23 on the presence reading. This equivalence applies to
every view of these worlds. It cannot establish that a particular
view was obtained through a bodily affection. -/
theorem knowledgeCost {V : Type} (view : Bool → V) {x : Nat} (hi : 2 ≤ x) :
    Knows (fun s t => view s = view t) (fun w => F.holds w x) true ↔
    view true ≠ view false := by
  constructor
  · intro known same
    exact (by omega : x ≠ 0) ((known false same).resolve_right Bool.false_ne_true)
  rintro diff (_|_) same
  · exact (diff same).elim
  exact .inr rfl

/-- The named hierarchy has the same bearer and the same dates at
every level. At each level a view knowing the event knows both the
subject and the idea of the event. Literal identity needs exactly
the same discrimination. -/
theorem reflectionCost {V : Type} (view : Bool → V) (n : Nat) :
    let knows := fun x => Knows (fun s t => view s = view t) (fun w => F.holds w x) true
    Form.expression sight (Form.level sight viewer.body (n+1)) =
      ((· = viewer.body),sight.thought) ∧
    (∀ w, selected.present (Form.level sight viewer.body n) w () ↔ F.holds w viewer.body) ∧
    (knows (Form.level sight viewer.body n) ↔ knows 2) ∧
    (knows (Form.level sight 2 n) ↔ knows 2) ∧
    (knows (literal.idea viewer.body) ↔ view true ≠ view false) := by
  intro knows
  have high (x) (hi : 2 ≤ x) : 2 ≤ Form.level sight x n := by
    cases n
    · exact hi
    exact largeIdea _
  have big := high viewer.body (by decide)
  have same (x) (hi : 2 ≤ x) : knows x ↔ knows 2 :=
    (knowledgeCost view hi).trans (knowledgeCost view (x := 2) (by decide)).symm
  refine ⟨Form.thought viewer.extended n,?_,same _ big,same _ (high _ (by decide)),
    knowledgeCost view (by decide)⟩
  intro w
  rw [diagonal big]
  change (Form.level sight viewer.body n = 0 ∨ w = true) ↔ ((4 : Nat) = 0 ∨ w = true)
  simp [show Form.level sight viewer.body n ≠ 0 by omega]

/-- An actual record achieving the distinction is the diagonal
exercise of 2. The ever present source has an uninformative record.
The exercise of 2 also settles the presence of every other actor
above 1, so this knowledge cannot by itself select the body. -/
theorem records :
    let view := fun e w => ∃ a, history.acts (w,w) e a
    SelfAccess.knowsSelf sight viewer.body (view 2) true ∧
    ¬ SelfAccess.knowsSelf sight viewer.body (view 0) true ∧
    ∀ x, 2 ≤ x → Knows (fun s t => view 2 s = view 2 t) (fun w => F.holds w x) true := by
  intro view
  have any (x) (hi : 2 ≤ x) :=
    (knowledgeCost (view 2) hi).mpr (fun same =>
      (by decide : (2 : Nat) ≠ 0)
        (((align (x := 2) (by decide) false).mpr
          (Eq.mp same ((align (x := 2) (by decide) true).mp (.inr rfl)))).resolve_right
          Bool.false_ne_true))
  refine ⟨any _ (largeIdea _),?_,any⟩
  intro yes
  have all (w) : view 0 w := (work.dates 0 w w).mp (.inl (by decide))
  exact ((knowledgeCost _ (largeIdea viewer.body)).mp yes)
    (propext ⟨fun _ => all _,fun _ => all _⟩)

/-- II.13 via the viewer's independent report. Relative to this
event assignment, imposing perception for every persistent object
already selects the body. The proof of existence uses II.11. -/
theorem reportCost {part : Nat → Prop} {c : Clock sight selected part}
    (l : Life production c true viewer.subject) :
    (∀ x, Object c viewer.subject x ↔ x = viewer.body) ↔
      ∀ x, Object c viewer.subject x → ∀ e, viewer.event x e → viewer.sees (sight.idea e) := by
  constructor
  · intro one x obj e event
    rw [(one x).mp obj] at event
    exact viewer.localize _ event (viewer.occurrence _ _ event)
  intro all
  apply (EmbodimentAudit.bodyCost l viewer.body).mpr
  intro x act ne
  obtain ⟨e,hit,miss⟩ := viewer.discriminate x ne
  exact (miss (all x ((persistence l x).mpr act) e hit)).elim

/-- II.18 at the report level only. With the existing single entry
and no exclusion, recall extends to every cause of 2. The model has
no selective retrieval here. A distinct mark or an exclusion would
have to do additional work. -/
theorem recallIff (n x : Nat) :
    Recalled (Accepted viewer entry (fun _ _ => False)) (fun _ _ => False) n x ↔
      0 < n ∧ F.cause x 2 := by
  let a := Accepted viewer entry (fun _ _ => False)
  have trigger (y : Nat) : a 0 y ↔ F.cause y 2 := by
    constructor
    · rintro ⟨⟨e,⟨_,rfl⟩,_,order⟩,_⟩
      rw [IdeaOrder,sight.faithful,sight.faithful] at order
      exact order
    intro cause
    refine ⟨⟨2,⟨rfl,rfl⟩,disputedEvent.2.1,?_⟩,id⟩
    rw [IdeaOrder,sight.faithful,sight.faithful]
    exact foundation.cognition _ _ cause
  have past (cue t : Nat) (kept : Stored a cue x t) : 0 < t ∧ F.cause x 2 := by
    induction t with
    | zero => exact False.elim kept
    | succ t ih =>
      refine ⟨Nat.succ_pos _,?_⟩
      rcases kept with old | ⟨_,now⟩
      · exact (ih old).2
      obtain ⟨e,⟨eq,_⟩,_⟩ := now.1
      subst t
      exact (trigger _).mp now
  constructor
  · rintro ⟨cue,_,kept⟩
    exact past cue _ kept
  rintro ⟨lt,hit⟩
  exact appearanceRecall viewer lt ⟨(trigger 5).mpr (.inr ⟨by decide,show 2 < 5 by decide⟩),
    (trigger x).mpr hit⟩ (report.2.2.1 n)

/-- Changing the names cannot fix this conflict. Copy just the two
observed sensitivities 4 → 3 → 2, even allowing new test indices.
Their images are three consecutive positive individuals. Exactly one
has a nonzero channel in the production account, so the images cannot
all express a single attribute. No premise about faithfulness or A4
is needed for this obstruction. -/
theorem threeActors (name : Nat → Nat) (attr : Nat)
    (first : ∃ j k, sensitive rule (name 3,j) (name 2,k))
    (second : ∃ j k, sensitive rule (name 4,j) (name 3,k)) :
    ¬ (production.express (name 2) attr ∧ production.express (name 3) attr ∧
      production.express (name 4) attr) := by
  obtain ⟨j,k,a⟩ := first
  obtain ⟨l,m,b⟩ := second
  obtain ⟨hi,eq,_⟩ := (sensitivity _ _ _ _).mp a
  obtain ⟨_,eq',_⟩ := (sensitivity _ _ _ _).mp b
  rintro ⟨h,i,o⟩
  have channels (x) (big : 2 ≤ x) (hit : production.express x attr) :
      V.channel x = attr := by
    have raw := (unchanged (gap big).1 _).mp hit
    exact raw
  have u := channels _ hi h
  have v := channels (name 3) (by omega) i
  have w := channels (name 4) (by omega) o
  unfold V.channel at u v w
  split at u <;> split at v <;> split at w <;> omega

/-- Each requirement has a witness on its own. Literal identity
preserves each tested input. The designated names express thought.
No relational reading can do both for these three actors. -/
theorem presentationCost :
    let copy := fun r : ModeIdentity.Reading F => ∀ x e j k,
      sensitive rule (x,j) (e,k) → sensitive rule (r.idea x,j) (r.idea e,k)
    let mental := fun r : ModeIdentity.Reading F => ∀ x, 2 ≤ x → x ≤ 4 →
      production.express (r.idea x) r.thought
    copy literal ∧ mental (ModeIdentity.named sight) ∧
    ¬ ∃ r, copy r ∧ mental r := by
  intro copy mental
  refine ⟨fun _ _ _ _ h => h,fun x _ _ => .inr (sight.thinking x),?_⟩
  rintro ⟨r,yes,labels⟩
  have forward (e) (hi : 2 ≤ e) := yes _ _ _ _
    ((sensitivity (e+1) e false true).mpr ⟨hi,rfl,rfl,rfl⟩)
  exact threeActors r.idea r.thought ⟨_,_,forward 2 (by decide)⟩
    ⟨_,_,forward 3 (by decide)⟩
    ⟨labels 2 (by decide) (by decide),labels 3 (by decide) (by decide),
      labels 4 (by decide) (by decide)⟩

end Ethica.Proofs.II.JointEmbodiment
