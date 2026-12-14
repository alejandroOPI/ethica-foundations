import Ethica.Proofs.ProductiveNamesTests
import Ethica.Proofs.AnswerParts
import Ethica.Proofs.IdeaEvents
import Ethica.Proofs.JointPerception
import Ethica.Proofs.ConstituentBodyTests
import Ethica.Proofs.ConstitutiveActsTests
import Ethica.Proofs.FirstThoughtTests

namespace Ethica.Proofs.II.EmbodimentAudit
open I PartII ModeIdentity AnswerOrder ConstitutiveActs
variable {X A W K Act D T : Type} {f : Frame X A W}
  {r : Reading f} {m : Mechanism f Act K D} {g : X}

/-- If an object supplies an effective input, its idea cannot be the
source. Synchronizing the source row erases the only difference which
the test must reflect. This argument uses no direction of A4. -/
theorem excludesSource (rt : Root f g) (law : SameTests r.idea m)
    (effective : Effective m) {x y : X} (edge : f.cause x y) : r.idea x ≠ g := by
  intro eq
  obtain ⟨j,k,s,rs,v,w,same,diff⟩ := effective x y edge
  have rootEq := rt.1.2 s rs.1.1.1
  subst s
  have equal := (law g rt y k (push r.idea r.object v) (push r.idea r.object w)).mpr
  rw [cancel r.faithful,cancel r.faithful] at equal
  apply diff
  apply equal
  intro row
  have rows : setSource g row (push r.idea r.object v) =
      setSource g row (push r.idea r.object w) := by
    funext u l
    unfold setSource push
    split
    · rfl
    rename_i ne
    split
    · rename_i hit
      exact same _ _ (fun atInput => ne (hit.symm.trans
        ((congrArg r.idea (congrArg Prod.fst atInput)).trans eq)))
    rfl
  rw [rows]

/-- Under I.18, lifting only the edges out of the source excludes
a substantial idea even for a thing that never acts. -/
theorem modal (h : Ground f) (p : Production f) (rt : Root f g)
    (away : r.idea g ≠ g) (copy : ClosedCopy f r.idea) :
    ∀ x, ¬ Substance f (r.idea x) := by
  obtain ⟨s,rs,causes⟩ := I.p18 h p
  rw [rt.1.2 s rs.1.1.1] at causes
  have mode : ¬ Substance f (r.idea g) := fun sub => away (rt.1.2 _ sub)
  intro x sub
  exact I.p6 f h.cognition sub (fun (eq : r.idea g = r.idea x) => mode (eq.symm ▸ sub))
    ((copy _ _ mode).mpr ⟨g,rfl,(causes x).1⟩)

/-- Sharpen the response-law existence test. The global modal
hypothesis can be replaced by a single inequality at the source. -/
theorem actCost (h : Ground f) (p : Production f) (rt : Root f g) :
    (∃ l : Mechanism f Prop Unit Prop, Effective l ∧ SameTests r.idea l) ↔
      r.idea g ≠ g ∧ ClosedCopy f r.idea := by
  constructor
  · rintro ⟨l,effective,law⟩
    obtain ⟨s,rs,causes⟩ := I.p18 h p
    rw [rt.1.2 s rs.1.1.1] at causes
    exact ⟨excludesSource rt law effective (causes g).1,closedCopy h r.faithful law effective⟩
  rintro ⟨away,copy⟩
  exact (AnswerOrder.cost h r.faithful (modal h p rt away copy)).mpr copy

/-- A consequence for any effective law, regardless of the types of
questions and actions. Every iterate of the source is self-causing,
and the iterates never repeat. -/
theorem tower (h : Ground f) (p : Production f) (rt : Root f g)
    (law : SameTests r.idea m) (effective : Effective m) :
    (∀ x, ¬ Substance f (r.idea x)) ∧
    ∃ s : Nat → X, s 0 = g ∧ Function.Injective s ∧
      ∀ n, s (n+1) = r.idea (s n) ∧ f.cause (s n) (s n) := by
  obtain ⟨a,ra,causes⟩ := I.p18 h p
  rw [rt.1.2 a ra.1.1.1] at causes
  have away := excludesSource rt law effective (causes g).1
  have all := modal h p rt away (closedCopy h r.faithful law effective)
  have edges := (formal h r.faithful all law effective).1
  let s (n : Nat) : X := Nat.rec g (fun _ x => r.idea x) n
  have ne (n) : s (n+1) ≠ s 0 := fun eq =>
    all (s n) ((show r.idea (s n) = g from eq).symm ▸ rt.1.1.1)
  refine ⟨all,s,rfl,?_,fun n => ⟨rfl,?_⟩⟩
  · intro i
    induction i with
    | zero =>
      rintro (_|j) eq
      · rfl
      exact (ne j eq.symm).elim
    | succ i ih =>
      rintro (_|j) eq
      · exact (ne i eq).elim
      have same : r.idea (s i) = r.idea (s j) := eq
      exact congrArg Nat.succ (ih ((r.faithful _).symm.trans
        ((congrArg r.object same).trans (r.faithful _))))
  · induction n with
    | zero => exact (causes g).1
    | succ n ih => exact (edges _ _).mp ih

/-- The joint frame has biconditional A4 and permits both content
readings. Its only self-causing individual is the source, so no choice
of presentation or response law satisfies the two intervention tests. -/
theorem jointObstruction (r : Reading JointFoundation.F) (m : Mechanism JointFoundation.F Act K D) :
    Parallel r ∧ ¬ (Effective m ∧ SameTests r.idea m) := by
  open JointFoundation in
    exact ⟨(bilateral.contents r).2.1,fun ⟨eff,law⟩ => by
      obtain ⟨_,s,start,inj,all⟩ := tower foundation production rooted law eff
      have loop := (all 1).2
      have eq : s 1 = 0 := loop.resolve_right (fun h => Nat.lt_irrefl (s 1) h.2)
      exact Nat.one_ne_zero (inj (eq.trans start.symm))⟩

open ConstituentBody HumanEssence
variable {i : Ideas f} {person : X} {q : Scope f T} {part : X → Prop}
  {clock : Clock i q part} {now : W} {p : Production f}

/-- The person can be absent. Consequently *every* constituent idea,
even an optional one, has a referent missing from the calendar.
The resulting gap unlocks both directions of II.8. -/
theorem registered (clock : Clock i q part) (away : ∃ w, ¬ f.holds w person)
    (thinks : Thinking f clock.occurs person part) {x : X} (act : part (i.idea x)) :
    Apart q x ∧ (∀ w, clock.occurs w (i.idea x) ↔ f.holds w x) ∧
      ∀ w, f.holds w x → f.holds w person := by
  obtain ⟨w,gone⟩ := away
  have miss : Apart q x := ⟨w,clock.time w,fun yes => gone ((thinks w).mpr
    ⟨_,act,clock.entries x act w (clock.dates.complete x w _ yes)⟩),
    fun g sub => clock.sources g sub w⟩
  have eq (v) : clock.occurs v (i.idea x) ↔ f.holds v x :=
    (SecondOrder.sameDate clock.dates miss.limited v (clock.time v)).symm.trans
      (clock.objects x act v)
  exact ⟨miss,eq,fun v here => (thinks v).mpr ⟨_,act,(eq v).mpr here⟩⟩

/-- II.11 on the persistent reading. This identifies the exact test
on the objects without asserting that all acts have a common object. -/
theorem objectIff (clock : Clock i q part) (away : ∃ w, ¬ f.holds w person)
    (thinks : Thinking f clock.occurs person part) (x : X) :
    Object clock person x ↔ part (i.idea x) ∧ ∀ w, f.holds w person → f.holds w x := by
  refine ⟨fun obj => ⟨obj.1,fun w => ((clock.presence away obj).2 w).mpr⟩,?_⟩
  rintro ⟨act,all⟩
  have own := registered clock away thinks act
  exact ⟨act,fun w => (own.2.1 w).trans ⟨own.2.2 w,all w⟩⟩

/-- II.13. Instead of requiring independent existence of each rival
in the body's absence, ask whether the person can live without that
rival. Only candidates with a constituent idea need the test.
An essential act is obtained from reduction before its object is known. -/
theorem bodyCost (life : Life p clock now person) (body : X) :
    (∀ x, Object clock person x ↔ x = body) ↔
      ∀ x, part (i.idea x) → x ≠ body → ∃ w, f.holds w person ∧ ¬ f.holds w x := by
  have criterion := objectIff clock life.away life.thinks
  constructor
  · intro answer x act ne
    apply Classical.byContradiction
    intro no
    exact ne ((answer x).mp ((criterion x).mpr ⟨act,fun w living =>
      Classical.byContradiction fun bad => no ⟨w,living,bad⟩⟩))
  intro alternatives
  have only (x) (obj : Object clock person x) : x = body := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨w,living,missing⟩ := alternatives x obj.1 ne
    exact missing (((criterion x).mp obj).2 w living)
  obtain ⟨y,persistent⟩ := (coverIff life.live life.thinks life.reduce).mp
    (coverOfState life.thinks life.small life.reduce)
  have one : Object clock person (i.object y) := by
    unfold Object
    rwa [ConstitutiveActs.idea life.thinks life.dep persistent]
  exact fun x => ⟨only x,fun eq => (eq.trans (only _ one).symm).symm ▸ one⟩

/-- Re-present only the canonical constituent ideas. We do not
identify nonidea acts with ideas or transport their causal edges. -/
def carried (r : Reading f) (i : Ideas f) (part : X → Prop) (y : X) :=
  ∃ x, part (i.idea x) ∧ r.idea x = y

/-- The test for persistence transfers along a faithful reading
whose designated individuals keep the dates of their referents.
Literal identity discharges that condition automatically. -/
theorem transfer (r : Reading f) (clock : Clock i q part)
    (away : ∃ w, ¬ f.holds w person) (thinks : Thinking f clock.occurs person part)
    (track : ∀ x, part (i.idea x) → ∀ w, f.holds w (r.idea x) ↔ f.holds w x) (x : X) :
    Essential f f.holds person (carried r i part) (r.idea x) ↔ Object clock person x := by
  constructor
  · rintro ⟨⟨z,act,eq⟩,persistent⟩
    have same : z = x := (r.faithful z).symm.trans
      ((congrArg r.object eq).trans (r.faithful x))
    subst z
    exact (objectIff clock away thinks x).mpr
      ⟨act,fun w live => (track x act w).mp ((persistent w).mpr live)⟩
  intro obj
  exact ⟨⟨x,obj.1,rfl⟩,fun w => (track x obj.1 w).trans ((clock.presence away obj).2 w)⟩

/-- Express an individual under thought as well as its named aspect.
The frame and the set of eligible referents are unchanged. -/
def both (i : Ideas f) : Reading f where
  thought := i.thought
  extension := i.extension
  distinct := i.distinct
  idea := id
  object := id
  faithful _ := rfl
  aspect x a := a = i.thought ∨ a = i.aspect x
  thinking _ := .inl rfl

/-- Literal identity preserves both the successful identification and
the two persistent candidates of the tied II.13 encounter. -/
theorem sameCases :
    let persistent := fun (b : Bool) => Essential (ConstituentBodyTests.model b)
      (ConstituentBodyTests.model b).holds 9
      (carried (both (ConstituentBodyTests.ideas b)) (ConstituentBodyTests.ideas b)
        (ConstituentBodyTests.members b))
    (∀ x, persistent true x ↔ x = 3) ∧
    (∀ x, persistent false x ↔ x = 3 ∨ x = 4) := by
  open ConstituentBodyTests in
    exact ⟨fun x => (transfer (both _) (clock true) (life true).away (life true).thinks
       (fun _ _ _ => Iff.rfl) x).trans (separated.1 x),
      fun x => (transfer (both _) (clock false) (life false).away (life false).thinks
       (fun _ _ _ => Iff.rfl) x).trans (tied.2.2.2.1 x)⟩

section Joint
open JointFoundation

/-- Separate the two tests of II.7 on the same frame. The existing
physical rule never uses the source row. In contrast, probing every
edge can make it matter. The latter is a diagnostic rule only. -/
theorem opposedTests :
    (SameTests literal.idea rule ∧ ¬ Effective rule) ∧
    (Effective (anyCause F (fun _ => True)) ∧
      ¬ SameTests literal.idea (anyCause F (fun _ => True))) := by
  have law : SameTests literal.idea rule := by
    intro g rt x k v w
    rw [rooted.1.2 _ rt.1.1.1]
    change ((x ≤ 1 ∨ k = false ∨ v (x+1) false True) =
      (x ≤ 1 ∨ k = false ∨ w (x+1) false True)) ↔
      ∀ row, (x ≤ 1 ∨ k = false ∨ setSource 0 row v (x+1) false True) =
        (x ≤ 1 ∨ k = false ∨ setSource 0 row w (x+1) false True)
    simp [setSource]
  have detects := active foundation (fun _ => True)
  exact ⟨⟨law,fun eff => (jointObstruction literal rule).2 ⟨eff,law⟩⟩,
    detects,fun other => (jointObstruction literal _).2 ⟨detects,other⟩⟩

/-- The very orders supporting I.25, I.28 and I.33 have no immediate
dated rule from an attribute. A mode of thought exists but no seed can
be generated, however long one follows its predecessors. -/
theorem noSeeds :
    Ground F ∧ DatedLaws calendar ∧ Kind production 3 literal.thought ∧
    ¬ Seeds production calendar := by
  have mode : Kind production 3 literal.thought :=
    ⟨(gap (x := 3) (by decide)).1,.inr rfl⟩
  refine ⟨foundation,laws,mode,?_⟩
  intro seeds
  obtain ⟨_,_,yes⟩ := seeds _ _ mode
  exact yes (fun _ => False) ⟨fun _ h => h,fun _ _ _ h => h⟩

end Joint

/-- Closure in both directions cannot start II.3. This holds on any
productive account, without altering the mechanism or its explanations. -/
theorem emptyFamily {N : Type} (book : I.EssenceProduction.Account p N)
    (m : Mechanism f Act K D) (n : N) (object : X → X) :
    let seen := Formation.Available book.constitution m n (fun _ => False) object
    Formation.Back p book.rules seen ∧ Formation.Lift book m n (fun _ => False) object ∧
      ¬ ∃ x, seen x := by
  intro seen
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨_,bad,_⟩
    exact bad.elim
  · intro a x req mode law use pick named
    obtain ⟨z,hz,_⟩ := book.productive _ _ _ mode law use
    exact (named z hz).1.elim
  · rintro ⟨_,_,no,_⟩
    exact no

/-- The same state lacks an event while retaining its idea. -/
theorem disagreement : ¬ IdeaEvents.agrees AnswerOrderTests.ideas 1 := by
  intro same
  exact FormalEssenceTests.gap ((same false).mp (FormalEssenceTests.realized.2.1 false))

/-- The selected entry condition in II.11 has a consequence on the
objects alone. In the presence of II.8 dating the consequence suffices. -/
theorem entryCost (dates : Dating i q) (time : W → T)
    (register : ∀ x, part (i.idea x) → ∀ w, q.present x w (time w) ↔ f.holds w x)
    (sources : ∀ g, Substance f g → ∀ w, q.present g w (time w))
    (away : ∃ w, ¬ f.holds w person)
    (thinks : Thinking f (fun w y => q.present y w (time w)) person part) :
    (∀ x, part (i.idea x) → ∀ w,
      dates.dated (i.idea x) w (time w) → q.present (i.idea x) w (time w)) ↔
      ∀ x, part (i.idea x) → ∀ w, f.holds w x → f.holds w person := by
  constructor
  · intro entries x act w here
    exact (thinks w).mpr ⟨_,act,entries x act w
      (dates.complete _ _ _ ((register x act w).mpr here))⟩
  · intro tracks x act w
    obtain ⟨v,no⟩ := away
    have miss : Apart q x := ⟨v,time v,fun present =>
      no (tracks _ act v ((register x act v).mp present)),fun g sub => sources g sub v⟩
    exact (dates.realized x miss.limited w _).mpr

/-- If every causal edge is effective, sensitivity-based locality in
II.13 has exactly the cost of causal locality in I.36. -/
theorem readsIff {N : Type} (h : Ground f) (book : I.EssenceProduction.Account p N)
    (effective : Effective m) : Reads book m ↔ I.Contribution.Local p book.rules := by
  refine ⟨fun read => localOfReads h read,?_⟩
  intro loc a y mode u v left right agree
  exact loc a y mode u v left right (fun z edge => agree z (.inr (effective z y edge)))

/-- I.16 and a complete I.33 calendar supply a date in each history. -/
theorem somewhere (h : Ground f) (full : I.DatedOrder.Complete p q) (w : W) (x : X) :
    ∃ t, q.present x w t := by
  obtain ⟨g,rt,_,all,_⟩ := I.p16 h p.express
  exact full g x rt.1.1 (all.mp p.articulate x) w

/-- A single change of answer proves that no determining stock can
dispense with this part. The number of parts and the choice of
background are separate anatomical data. -/
theorem indispensable {x z : X} (hit : ∃ j k, III.EssentialInputs.sensitive m (z,j) (x,k)) :
    ∀ stock, AnswerParts.Suffices m x stock → stock z := by
  obtain ⟨j,k,g,rt,u,v,same,diff⟩ := hit
  intro stock ok
  apply Classical.byContradiction
  intro miss
  exact diff (ok g rt k u v fun y mem => funext fun l =>
    same _ _ fun eq => miss ((show y = z from congrArg Prod.fst eq) ▸ mem))


open ProductiveNames ProductiveNamesTests.Regress in
/-- Growth of actual expression can coexist with two attributes having
the same generated extension. The rules in this example have a cycle. -/
theorem noSeparation :
    FiniteGrowth system.express ∧ ¬ Separated system rules := by
  have both : Copies system rules 0 1 ∧ Copies system rules 1 0 := meaningIff.mp equal
  exact ⟨growth,fun distinct => Nat.zero_ne_one
    (distinct 0 1 (fun _ => ⟨copy both.1,copy both.2⟩))⟩

section Calendar
open ConstitutiveActsTests

/-- On the II.11 calendar omit the source's dated entry. Soundness
and realization at every gapped mode survive the deletion. -/
theorem incomplete :
    let d := (ConstitutiveActsTests.clock true).dates
    let kept := fun y w u => d.dated y w u ∧ (ideas true).object y ≠ 0
    (∀ y w u, kept y w u → (schedule true).present ((ideas true).object y) w u) ∧
    (∀ x, ModeWithGap (schedule true) x → ∀ w u,
      (schedule true).present ((ideas true).idea x) w u ↔ kept ((ideas true).idea x) w u) ∧
    (schedule true).present 0 0 () ∧ ¬ kept ((ideas true).idea 0) 0 () := by
  intro d kept
  refine ⟨fun _ _ _ h => d.sound _ _ _ h.1,?_,.inl (by decide),fun h => h.2 rfl⟩
  intro x mode w u
  rw [d.realized _ mode w u]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  rw [(ideas true).faithful]
  exact fun e => mode.1 (e.symm ▸ Witness.sub)

/-- The same schedule permits a faithful designation in which the
idea of 3 occurs later than its referent. Dating by the referent
makes the entries sound and complete. Realization fails at a gap. -/
theorem delayed :
    ∃ i : Ideas (model true), ∃ dated : Nat → Nat → Unit → Prop,
      (∀ y w u, dated y w u → (schedule true).present (i.object y) w u) ∧
      (∀ x w u, (schedule true).present x w u → dated (i.idea x) w u) ∧
      ModeWithGap (schedule true) 3 ∧ dated (i.idea 3) 1 () ∧
      ¬ (schedule true).present (i.idea 3) 1 () := by
  let i : Ideas (model true) := ⟨0,1,by decide,(· + 1),(· - 1),fun x =>
    Nat.add_sub_cancel x 1,fun _ => 0,fun _ => rfl⟩
  refine ⟨i,fun y w u => (schedule true).present (i.object y) w u,
    fun _ _ _ => id,?_,⟨fun sub => (by decide : 3 ≠ (0 : Nat)) (Witness.only sub),?_⟩,?_,?_⟩
  · intro x w u
    simp only [i.faithful, imp_self]
  · intro all
    have := all 0 ()
    simp [schedule,occurs] at this
  · simp [i,schedule,occurs]
  · simp [i,schedule,occurs]

end Calendar
end Ethica.Proofs.II.EmbodimentAudit
