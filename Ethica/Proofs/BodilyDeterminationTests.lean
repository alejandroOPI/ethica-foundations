import Ethica.Proofs.BodilyDetermination
import Ethica.Proofs.CertaintyTests
import Ethica.Proofs.DispositionTests

namespace Ethica.Proofs.III.BodilyDeterminationTests

open I II BodilyDetermination

section Responses

open DurationKnowledgeTests CertaintyTests

/-- For the bodily pair 4 and 5 copy the other body. Each thought
reads the next thought, e.g. 3 reads 6. The alternative law sends
3 to 4, 4 to 3 and 15 to 16, using existing causal edges. -/
def previous (cross : Bool) (x : Nat) :=
  if cross ∧ x = 4 then 3 else if cross ∧ (x = 3 ∨ x = 15) then x+1 else
  if x % 3 = 0 then x + 3 else if x % 3 = 1 then x+1 else x-1

theorem positive (cross) (x) : previous cross x ≠ 0 := by
  unfold previous
  repeat' first | omega | split

def machine (cross : Bool) : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses input output := output.1 ≠ 0 ∧ input.1 = previous cross output.1
  causal := by
    rintro ⟨y,_⟩ ⟨x,_⟩ ⟨pos,eq⟩
    change y = previous cross x at eq
    subst y
    refine .inr ⟨pos,?_⟩
    change previous cross x = x+1 ∨ x = previous cross x + 1 ∨
      (x % 3 = 0 ∧ previous cross x = x+3)
    unfold previous
    repeat' first | omega | split
  answer _ x _ inputs := x ≠ 0 ∧ inputs (previous cross x) () True
  localAnswer _ _ _ _ _ fixed :=
    propext (and_congr_right fun on => fixed _ _ ⟨on,rfl⟩ _)

theorem sameAspect (x) : ideas.aspect (previous false x) = ideas.aspect x := by
  change (if previous false x % 3 = 0 then 0 else 1) = (if x % 3 = 0 then 0 else 1)
  simp only [previous,Bool.false_eq_true,false_and,ite_false]
  repeat' first | omega | split

theorem calculable (x) : BodilyDetermination.executable basis (machine false) x := by
  apply byCalculation
  intro stock form g _ k u v fixed
  apply propext
  apply and_congr_right
  intro on
  apply fixed _ _ ⟨on,rfl⟩
  change stock (.inl (ideas.aspect (previous false x)))
  rw [sameAspect]
  exact form

theorem mode (x : Nat) (ne : x ≠ 0) : ¬ Substance frame x := fun sub => ne (Witness.only sub)

/-- The original premise fails. Even the two cross-attribute causal
edges are present. Both laws of response remain calculable in the
first mechanism. -/
theorem weaker :
    ¬ PassNeeds basis ∧ frame.cause 4 3 ∧ frame.cause 3 4 ∧
    (∀ x, BodilyDetermination.executable basis (machine false) x) ∧
    ¬ changes (machine false) (modes powers ideas.extension) 3 ∧
    ¬ changes (machine false) (modes powers ideas.thought) 4 := by
  refine ⟨?_,.inr ⟨by decide,.inl rfl⟩,.inr ⟨by decide,.inr (.inl rfl)⟩,calculable,?_,?_⟩
  · intro old
    have need : Requires basis 4 (key basis 1) := fun _ form => form
    have demanded := old 3 4 (mode _ (by decide)) (mode _ (by decide)) (.inr (by decide))
      _ need (· = key basis 0) rfl
    exact Nat.one_ne_zero (Sum.inl.inj demanded)
  · intro effect
    exact ideas.distinct (oneAspect ground passage explanation (fun _ mem => mem)
      (mode 3 (by decide)) (b := ideas.thought) rfl (calculable _) effect).symm
  · intro effect
    exact ideas.distinct (oneAspect ground passage explanation (fun _ mem => mem)
      (mode 4 (by decide)) (b := ideas.extension) rfl (calculable _) effect)

theorem registeredBody : Registers clock 4 :=
  fun w => ⟨0,aligned 4 (by decide) w,fun _ sub => .inl (Witness.only sub)⟩

theorem observerCase :
    let o := viewer (fun _ => 0) 0
    o.subject = 4 ∧ First o.toActivity 15 ∧
    Form.bearer ideas 15 = Form.bearer ideas 4 ∧
    ¬ changes (machine false) (modes powers ideas.extension) 15 ∧
    ¬ changes (machine false) (modes powers ideas.thought) 4 ∧
    ¬ changes (machine false) (· = 4) 15 ∧ ¬ changes (machine false) (· = 15) 4 :=
  III.p2 _ ground powers (evidence _ _) dates registeredBody
    passage explanation rfl rfl (calculable 4) (calculable 15)

theorem source : Root frame 0 := by
  obtain ⟨g,rt⟩ := root ground
  exact Witness.only rt.1.1.1 ▸ rt

/-- On the two histories all the moving parts vary in unison. -/
def record : History frame Bool Prop where
  initial := true
  source _ := 0
  divine _ := source.1.1
  present _ _ := True
  acts w x a := a = (x ≠ 0 ∧ w = true)
  event x _ := x
  precedes w := EventOrder frame (fun x _ => x) (fun x a => a = (x ≠ 0 ∧ w = true))

theorem operates (cross) : Operation powers record (machine cross) where
  law := by
    intro w x a
    have input : Readout record (machine cross) w (previous cross x) () True ↔ w = true := by
      change (∃ b : Prop, b = (previous cross x ≠ 0 ∧ w = true) ∧ b = True) ↔ w = true
      constructor
      · rintro ⟨_,rfl,eq⟩
        exact (Eq.mpr eq trivial).2
      · intro yes
        exact ⟨_,rfl,eq_true ⟨positive _ _,yes⟩⟩
    have law : (machine cross).answer 0 x () (Readout record (machine cross) w) =
        (x ≠ 0 ∧ w = true) := by
      change (x ≠ 0 ∧ Readout record (machine cross) w (previous cross x) () True) = _
      rw [propext input]
    exact ⟨fun eq => ⟨trivial,fun _ => (show a = _ from eq).trans law.symm⟩,
      fun yes => (yes.2 ()).trans law⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨(machine cross).answer g x () u,fun _ => rfl⟩
  separate _ _ all := all ()
  manifest _ _ _ := trivial

theorem effective (cross) {x : Nat} (ne : x ≠ 0) {actors : Nat → Prop}
    (input : actors (previous cross x)) : changes (machine cross) actors x := by
  refine ⟨0,source,(),fun z _ _ => z = previous cross x,fun _ _ _ => False,?_,?_⟩
  · intro z _ _ absent _
    exact iff_of_false (fun eq => absent (eq.symm ▸ input)) id
  · exact fun eq => (Eq.mp eq ⟨ne,rfl⟩).2

/-- Perfect agreement on every recorded action does not identify
the determining input. At 4 the first law responds to body 5.
The second law allows both directions of cross-attribute control. -/
theorem indistinguishable :
    Operation powers record (machine false) ∧ Operation powers record (machine true) ∧
    (∀ w a, record.acts w 3 a ↔ record.acts w 4 a) ∧
    changes (machine false) (· = 5) 4 ∧
    changes (machine true) (modes powers ideas.extension) 3 ∧
    changes (machine true) (modes powers ideas.thought) 4 ∧
    ¬ BodilyDetermination.executable basis (machine true) 4 := by
  have crossed : changes (machine true) (modes powers ideas.thought) 4 :=
    effective true (by decide) ⟨mode 3 (by decide),rfl⟩
  refine ⟨operates _,operates _,?_,effective _ (by decide) rfl,
    effective _ (by decide) ⟨mode 4 (by decide),rfl⟩,crossed,?_⟩
  · intro w a
    simp [record]
  · intro run
    exact ideas.distinct (oneAspect ground passage explanation (fun _ mem => mem)
      (mode 4 (by decide)) (b := ideas.extension) rfl run crossed)

/-- Select the response law separately at each recipient, leaving
the recorded history and the test of each act unchanged. -/
def mixed (pick : Nat → Bool) : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses s e := (machine (pick e.1)).uses s e
  causal s e := (machine (pick e.1)).causal s e
  answer g x := (machine (pick x)).answer g x
  localAnswer g x := (machine (pick x)).localAnswer g x

theorem mixedOperation (pick) : Operation powers record (mixed pick) where
  law w x := (operates (pick x)).law w x
  realizes _ _ _ := trivial
  represent g x := (operates (pick x)).represent g x
  separate _ _ all := all ()
  manifest _ _ _ := trivial

/-- Neither of the two calculation premises follows from the other
or from the observer's actions. Vary the input to the mind at 15
or to the body at 4, keeping every act in both histories fixed. -/
theorem independentLaws :
    let mental := mixed (fun x => decide (x = 15))
    let physical := mixed (fun x => decide (x = 4))
    Operation powers record mental ∧ Operation powers record physical ∧
    BodilyDetermination.executable basis mental 4 ∧
    BodilyDetermination.executable basis physical 15 ∧
    changes mental (modes powers ideas.extension) 15 ∧
    changes physical (modes powers ideas.thought) 4 ∧
    ¬ BodilyDetermination.executable basis mental 15 ∧
    ¬ BodilyDetermination.executable basis physical 4 := by
  intro mental physical
  have left : changes mental (modes powers ideas.extension) 15 :=
    effective true (by decide) ⟨mode 16 (by decide),rfl⟩
  have right : changes physical (modes powers ideas.thought) 4 :=
    effective true (by decide) ⟨mode 3 (by decide),rfl⟩
  exact ⟨mixedOperation _,mixedOperation _,calculable 4,calculable 15,left,right,
    fun run => excludes ground passage explanation (y := 15) (b := ideas.thought) (by rfl) run ideas.distinct.symm left,
    fun run => excludes ground passage explanation (y := 4) (b := ideas.extension) (by rfl) run ideas.distinct right⟩

/-- A calculation excludes the rival inputs exactly for the
unmixed law. These mechanisms have only two kinds of input. -/
theorem exactCost (cross) :
    BodilyDetermination.executable basis (machine cross) 4 ↔
      ¬ changes (machine cross) (modes powers ideas.thought) 4 := by
  have modal (z j k) (use : (machine cross).uses (z,j) (4,k)) : ¬ Substance frame z :=
    mode z (fun eq => positive cross 4 (use.2.symm.trans eq))
  have more : enlargement basis (machine cross) 4 := by
    intro z _ _ _ c missing eq
    exact missing (fun _ form => eq ▸ form)
  rw [calculationIff ground passage explanation (y := 4) (b := ideas.extension) (by rfl) modal more]
  refine ⟨fun all => all _ ideas.distinct,?_⟩
  intro safe a ne effect
  obtain ⟨z,⟨_,expr⟩,_⟩ := edge effect
  change (if z % 3 = 0 then 0 else 1) = a at expr
  split at expr
  · subst a; exact safe effect
  · exact ne expr.symm

/-- Both kinds of link are declared. Only the original input is
read, but the extra links admit an infinite path from 4 through 3. -/
def padded : Mechanism frame Prop Unit Prop :=
  { machine false with
    uses := fun s e => (machine false).uses s e ∨ (machine true).uses s e
    causal := fun s e edge => edge.elim ((machine false).causal s e) ((machine true).causal s e)
    localAnswer := fun g x k u v same => (machine false).localAnswer g x k u v
      (fun z j used => same z j (.inl used)) }

theorem paddedOp : Operation powers record padded :=
  ⟨(operates false).law,(operates false).realizes,(operates false).represent,
    (operates false).separate,(operates false).manifest⟩

theorem confinedThought : confined padded (modes powers ideas.thought) := by
  apply confinement ground passage explanation
  intro y _ c absent
  obtain ⟨stock,works,lacks⟩ := calculable y c absent
  exact ⟨stock,fun g rt k u v fixed =>
    works g rt k u v (fun z j edge => fixed z j (.inl edge)),lacks⟩

def watch (s : Nat × Unit) := s.1 = 5

theorem missed :
    ¬ Covers padded.uses watch 4 ∧
    Covers (withoutControl (modes powers ideas.thought) padded.uses) watch 4 := by
  constructor
  · intro cover
    let chain := fun n : Nat => (if n % 2 = 0 then 4 else 3,())
    have step (n) : padded.uses (chain (n+1)) (chain n) := by
      right
      have flip : (n+1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
      by_cases even : n % 2 = 0
      · simp only [chain,ite_eq_left even,ite_eq_right (mt flip.mp (fun no => no even))]
        exact ⟨by decide,rfl⟩
      · simp only [chain,ite_eq_right even,ite_eq_left (flip.mpr even)]
        exact ⟨by decide,rfl⟩
    obtain ⟨n,hit⟩ := cover chain rfl step
    unfold watch chain at hit
    split at hit <;> contradiction
  · intro chain start links
    have first := links 0
    have out : ¬ modes powers ideas.thought (chain 0).1 := by
      rw [start]
      exact fun mem => (by decide : (1 : Nat) ≠ 0) mem.2
    have next := first.2 out
    rcases first.1 with yes | no
    · exact ⟨1,show (chain 1).1 = 5 from yes.2.trans (congrArg (previous false) start)⟩
    · have eq : (chain 1).1 = 3 := no.2.trans (congrArg (previous true) start)
      exact (next (eq.symm ▸ (show modes powers ideas.thought 3 from ⟨mode 3 (by decide),rfl⟩))).elim

theorem variation :
    ∃ chain : Nat → Nat × Unit, (chain 0).1 = 4 ∧ ∀ n,
      ¬ modes powers ideas.thought (chain n).1 ∧ padded.uses (chain (n+1)) (chain n) ∧
      Varies record padded true false (chain n) := by
  exact traceOutside ground paddedOp confinedThought (x := 4) (w := true) (v := false)
    (by intro mem; have eq := mem.2; change (1 : Nat) = 0 at eq; contradiction)
    (left := (4 ≠ 0 ∧ true = true)) (right := (4 ≠ 0 ∧ false = true))
    rfl rfl (fun eq => Bool.false_ne_true (Eq.mp eq ⟨by decide,rfl⟩).2)

theorem sameOrder :
    Form.bearer ideas 15 = Form.bearer ideas 4 ∧
    (∀ w u, clock.present 4 w u ↔ clock.present 15 w u) ∧
    ∀ z, PartII.Path frame.cause z 4 ↔ PartII.Path (IdeaOrder frame ideas) (ideas.idea z) 15 :=
  parallel ground dates (x := 4) rfl ⟨mode 4 (by decide),fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
    (CausalReading.onTargets (f := frame) EndeavourTests.back _)

def motions : Scope frame Nat := { clock with
  via := fun y x => x ≠ 0 ∧ y = previous false x }

theorem motionLaw : DatedLaws motions where
  absolute := laws.absolute
  transmits := by
    rintro y x ⟨_,rfl⟩ v u present
    exact .inr (present.resolve_left (positive false x))

theorem moving : LiveAt motions (true,0) 0 := by
  intro x mx _
  have ne : x ≠ 0 := fun eq => mx (eq.symm ▸ Witness.sub)
  have other : previous false x ≠ x := by
    unfold previous
    repeat' first | omega | split
  have cause := (edge (effective false ne (actors := (· = previous false x)) rfl))
  obtain ⟨_,rfl,link⟩ := cause
  exact .inr ⟨_,⟨other,mode _ (positive _ _),⟨ne,rfl⟩,link⟩,.inr ⟨rfl,Nat.zero_le _⟩⟩

theorem bodilyChain :
    ∃ chain : Nat → Nat, chain 0 = 4 ∧ ∀ n,
      motions.present (chain n) (true,0) 0 ∧ modes powers ideas.extension (chain n) ∧
      Link motions (chain (n+1)) (chain n) ∧ changes (machine false) (· = chain (n+1)) (chain n) := by
  have finite : ModeWithGap motions 4 := ⟨mode 4 (by decide),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
  apply movement ground passage explanation motionLaw moving finite (.inr ⟨rfl,Nat.zero_le _⟩) rfl
    (fun y _ _ _ => calculable y)
  intro y z _ _ _ link
  exact effective false link.2.2.1.1 link.2.2.1.2.symm

/-- Give the idea of k token 0. Choosing k = 4 identifies the
first idea with substance, while k = 15 does so one level later.
Either choice preserves the dates of the observed event 3. -/
def collapsedAt (k : Nat) : Ideas frame := { ideas with
  idea := fun x => if x = k then 0 else ideas.idea x
  object := fun y => if y = 0 then k else ideas.object y
  faithful := by
    intro x
    by_cases e : x = k
    · subst x; simp
    · have nz : ideas.idea x ≠ 0 := by change 3*x+3 ≠ 0; omega
      simp only [ite_eq_right e,ite_eq_right nz,ideas.faithful]
  thinking := by intro x; split; · rfl
                 exact ideas.thinking x }

abbrev collapsed := collapsedAt 4

def trial (k : Nat) : Observer (collapsedAt k) (Bool × Nat) where
  act y := y = (collapsedAt k).idea 4
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := (true,0)
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad (congrArg _ ((collapsedAt k).faithful 4))).elim
  focus := by intro z eq; simpa only [(collapsedAt k).faithful] using congrArg (collapsedAt k).object eq
  absent := (viewer (fun _ => 0) 0).absent
  object := (· = 4)
  includes := rfl
  view _ v := v

abbrev mistaken := trial 4

private theorem misregistered {k : Nat} (keep : 3 ≠ k) : Registration (trial k) account SecondOrderTests.event where
  dated := by
    rintro _ _ _ ⟨rfl,rfl⟩ v
    change frame.holds v (if 3 = k then 0 else ideas.idea 3) ↔ _
    rw [ite_eq_right keep]
    exact (evidence (fun _ => 0) 0).reg.dated 4 3 rfl ⟨rfl,rfl⟩ v
  active := (evidence (fun _ => 0) 0).reg.active
  stable := by
    intro _ _ _ _ _ live v same
    change (true,0) = v at same
    subst v
    exact live

def trialEvidence {k : Nat} (keep : 3 ≠ k) : BodyEvidence (trial k) powers account 4 Unit where
  event := SecondOrderTests.event
  domain := (· = 4)
  q := SecondOrderTests.probe
  reg := misregistered keep
  locality := SecondOrderTests.evidence.locality
  readable := (evidence (fun _ => 0) 0).readable
  covered := SecondOrderTests.evidence.covered
  realized := SecondOrderTests.evidence.realized
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,p12 _ ground (misregistered keep) 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if e % 3 = 0 then 0 else 1) = 1 ∨ (if e % 3 = 0 then 0 else 1) = 0
    split <;> simp
  add := SecondOrderTests.evidence.add
  channels := SecondOrderTests.evidence.channels
  identify := SecondOrderTests.evidence.identify

abbrev mistakenEvidence := trialEvidence (by decide : 3 ≠ 4)

def rootFree : Concepts frame powers.express Nat := { basis with
  form := fun x stock => x = 0 ∨ basis.form x stock }

theorem rootPass : Passage rootFree := by
  refine formerPassage rootFree ?_ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
  rintro x a _ (rfl : ideas.aspect x = a) _ formed
  exact .inr formed

def rootExplanation : ExplanationBy rootFree where
  via role x := x ≠ 0 ∧ role = .inl (ideas.aspect x)
  coverage _ x _ _ ns := ⟨_,fun eq => ns (eq.symm ▸ source.1.1.1),rfl⟩
  a4 := by rintro _ x ⟨nz,rfl⟩ _ formed; exact formed.resolve_left nz

def fromRoot : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses s _ := s.1 = 0
  causal _ _ e := .inl e
  answer _ _ _ u := u 0 () True
  localAnswer _ _ _ _ _ fixed := propext (fixed _ _ rfl _)

theorem runRoot (x) : BodilyDetermination.executable rootFree fromRoot x := by
  apply byCalculation
  intro stock _ g _ k u v fixed
  exact propext (fixed 0 () rfl (.inl rfl) True)

theorem misidentified :
    let mind := collapsed.idea mistaken.subject
    First mistaken.toActivity mind ∧ Form.bearer collapsed mind = Form.bearer collapsed 4 ∧
    Substance frame mind ∧ (∀ w, frame.holds w mind) ∧
    ¬ changes fromRoot (modes powers collapsed.extension) mind ∧
    ¬ changes fromRoot (modes powers collapsed.thought) 4 ∧ changes fromRoot (· = mind) 4 := by
  obtain ⟨_,first,_,_,same,_⟩ := II.p21 mistaken ground powers mistakenEvidence
  refine ⟨first,same,source.1.1.1,fun _ => .inl rfl,
    excludes ground rootPass rootExplanation (y := 0) (b := collapsed.thought) rfl
      (runRoot 0) collapsed.distinct.symm,
    excludes ground rootPass rootExplanation (y := 4) (b := collapsed.extension) rfl
      (runRoot 4) collapsed.distinct,
    0,source,(),(fun _ _ _ => True),(fun _ _ _ => False),?_,?_⟩
  · intro z j used outside; exact (outside used).elim
  · exact fun eq => Eq.mp eq trivial

/-- The frame gap route still works if only the second idea is
mistaken for substance. The first idea is 15 as before. No choice
of clock can now meet both demands of the temporal argument. -/
theorem secondCollapse :
    (∃ w, ¬ frame.holds w ((collapsedAt 15).idea 4)) ∧
    First (trial 15).toActivity 15 ∧
    ¬ changes (machine false) (· = 4) 15 ∧ ¬ changes (machine false) (· = 15) 4 ∧
    Substance frame (Form.level (collapsedAt 15) 4 2) ∧
    ∀ {T : Type} (q : Scope frame T), Dating (collapsedAt 15) q → ¬ Registers q 4 := by
  have gap : ∃ w, ¬ frame.holds w ((collapsedAt 15).idea 4) :=
    ⟨(false,0),fun here => Bool.false_ne_true (here.resolve_left (by decide : (15 : Nat) ≠ 0))⟩
  obtain ⟨_,first,_,_,_,left,right⟩ :=
    III.p2OfGap (trial 15) ground powers (trialEvidence (by decide)) gap
      passage explanation rfl rfl (calculable 4) (calculable 15)
  refine ⟨gap,first,left,right,source.1.1.1,?_⟩
  intro T q d record
  exact ((record.apart (trial 15).absent).series d 2).1.limited.1 source.1.1.1

/-- Keep the observer's dates but allow its idea to belong to the
frame even when there is no dated occurrence of that idea. -/
def lasting : Frame Nat Nat (Bool × Nat) := { frame with
  holds := fun w x => x = 0 ∨ x = 15 ∨ w.1 = true }

theorem foundation : Ground lasting where
  classification := ground.classification
  cognition := ground.cognition
  existing := ⟨(true,0),4,.inr (.inr rfl),fun _ _ => .inr (.inr rfl)⟩
  reasons := ⟨(sourceAccount lasting 0 (fun w x => x = 15 ∨ w.1 = true)
    (fun _ => .inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

def formalIdeas : Ideas lasting :=
  ⟨ideas.thought,ideas.extension,ideas.distinct,ideas.idea,ideas.object,
    ideas.faithful,ideas.aspect,ideas.thinking⟩

def life : Scope lasting Nat := ⟨clock.present,clock.direct,clock.via⟩

def occurrence : Dating formalIdeas life :=
  ⟨dates.dated,dates.sound,dates.complete,dates.realized⟩

def activity : Activity formalIdeas where
  act y := y = formalIdeas.idea 4
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := (true,0)
  actual _ _ := .inr (.inr rfl)
  fidelity _ _ := .inr (.inr rfl)

theorem formalPresence :
    Registers life 4 ∧ (∀ w, lasting.holds w 15) ∧
    First activity 15 ∧ ModeOf lasting 15 0 ∧
    life.present 15 (true,0) 0 ∧ ¬ life.present 15 (false,0) 0 ∧
    ∀ n, ¬ Substance lasting (Form.level formalIdeas 4 n) := by
  have gap : ∃ w, ¬ lasting.holds w 4 := ⟨(false,0),by simp [lasting]⟩
  have record : Registers life 4 := by
    intro w
    exact ⟨0,by simp [life,clock,lasting],fun _ sub => .inl (Witness.only sub)⟩
  have active : A3 activity := by rintro _ rfl bad; exact (bad rfl).elim
  have focus : Focus activity 4 := by
    intro z eq
    simpa only [formalIdeas.faithful] using congrArg formalIdeas.object eq
  obtain ⟨first,_,_,g,rt,_,mode⟩ := firstInTime activity foundation
    ⟨powers.express,powers.articulate,powers.efficacy⟩ active focus gap occurrence record
  exact ⟨record,fun _ => .inr (.inl rfl),first,Witness.only rt.1.1.1 ▸ mode,
    .inr ⟨rfl,Nat.le_refl _⟩,by simp [life,clock],
    (calendarIff Nat formalIdeas 4 gap).mp ⟨life,⟨occurrence⟩,record⟩⟩

end Responses

section Speech
open DispositionTests

/-- The minimal affirmation attached to a presented idea. The
internal question has only one answer on each topic. -/
def assent : Acts ideas Unit Unit where
  will z := ∃ x, ideas.idea x = z
  topic := ideas.object
  affirms _ := true
  conceived _ _ := True
  meaning _ _ := True
  question _ _ := true

theorem prior : assent.RequiresIdea := by
  rintro _ ⟨x,rfl⟩
  change assent.Involves _ (ideas.idea (ideas.object (ideas.idea x)))
  rw [ideas.faithful]
  exact fun _ => id

theorem decided : assent.Suspension := by
  intro t x yes none
  exact (none ⟨_,⟨x,rfl⟩,ideas.faithful x,yes⟩).elim

theorem unique : assent.IndividuatesActs := by
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ eq _
  change ideas.object (ideas.idea x) = ideas.object (ideas.idea y) at eq
  rw [ideas.faithful,ideas.faithful] at eq
  exact congrArg _ eq

theorem utteranceRequires : frame.cause 4 6 ∧ ∀ w, frame.holds w 6 → frame.holds w 4 := by
  have input : inputs 6 4 := .inr (.inl ⟨by decide,by decide,.inr (.inr (.inl rfl))⟩)
  exact ⟨.inr input,fun w said => account.present w 4 6 (required w 6 said 4 input)⟩

/-- Read state 4 as the recalled word and output 6 as its utterance.
The affirmation of 4 accompanies the bodily disposition exactly.
That disposition is required in producing 6 but also occurs without
it. The idea of a disposition and the idea of its execution differ. -/
theorem speech :
    (∀ w, frame.holds w 24 ↔ frame.holds w 4) ∧
    (∀ w, frame.holds w 6 → frame.holds w 4) ∧
    frame.holds (some (false,false)) 6 ∧
    frame.holds (some (false,true)) 24 ∧ ¬ frame.holds (some (false,true)) 6 ∧
    frame.cause 4 6 ∧ ¬ frame.cause 24 6 := by
  have same : ∀ w, frame.holds w 24 ↔ frame.holds w 4 :=
    decree assent prior ⟨fun _ _ => ⟨(),trivial⟩,fun _ _ _ _ => rfl⟩ unique decided
      (v := 24) ⟨4,rfl⟩ (agrees 4 (by decide))
  refine ⟨same,utteranceRequires.2,
    .inr ⟨_,rfl,.inr (.inr (.inl rfl))⟩,
    (same _).mpr (.inr ⟨_,rfl,.inr (.inl rfl)⟩),?_,utteranceRequires.1,?_⟩
  · simp [frame,live,state,internal,output]
  · simp [frame,inputs]

/-- Keep the disposition, utterance, and all their dates. Use
names from 40 upwards for the canonical ideas. Both additional
thoughts refer to the disposition, but 26 occurs only on speaking. -/
def names : Ideas frame :=
  { ideas with
    idea := fun x => x+40
    object := fun y => if y = 24 ∨ y = 26 then 4 else y-40
    faithful := by intro x; split <;> omega
    thinking := by intro x; change (if 20 ≤ x+40 then 0 else 1) = 0; simp [show 20 ≤ x+40 by omega] }

def answers (extra : Nat) : Acts names Unit Unit where
  will z := (∃ x, names.idea x = z) ∨ z = extra
  topic := names.object
  affirms _ := true
  conceived _ _ := True
  meaning _ _ := True
  question _ _ := true

theorem datesOfFour : IdeaEvents.agrees names 4 :=
  fun w => (agrees 24 (by decide) w).trans (agrees 4 (by decide) w)

theorem responds (e) : (answers e).Decides := by
  intro v _ d here
  exact ⟨_,.inl ⟨_,rfl⟩,names.faithful _,here⟩

theorem requiresFour {e} (choice : e = 24 ∨ e = 26) : (answers e).RequiresIdea := by
  rintro _ (⟨x,rfl⟩|rfl)
  · change (answers e).Involves _ (names.idea (names.object (names.idea x)))
    rw [names.faithful]
    exact fun _ => id
  · rintro (w|_) here
    · rcases choice with rfl | rfl
      · exact (datesOfFour w).mpr ((agrees 4 (by decide) w).mp here)
      · exact (datesOfFour w).mpr (utteranceRequires.2 w ((agrees 6 (by decide) w).mp here))
    · trivial

/-- Both versions answer on precisely the dates of the disposition.
The first extra act accompanies it throughout without being unique.
The second misses the silent date although it really occurs. -/
theorem twoDecrees :
    (∀ e, e = 24 ∨ e = 26 →
      (¬ (answers e).IndividuatesActs) ∧
      ∀ w, (∃ v, (answers e).will v ∧ (answers e).topic v = 4 ∧ frame.holds w v) ↔
        frame.holds w 4) ∧
    (∀ w, frame.holds w 24 ↔ frame.holds w 4) ∧
    frame.holds (some (false,false)) 26 ∧
    frame.holds (some (false,true)) 44 ∧ ¬ frame.holds (some (false,true)) 26 ∧
    ¬ (∀ w, frame.holds w 26 ↔ frame.holds w 4) := by
  have said : frame.holds (some (false,false)) 6 := .inr ⟨_,rfl,.inr (.inr (.inl rfl))⟩
  have voiced := (agrees 6 (by decide) _).mpr said
  have recalled : frame.holds (some (false,true)) 4 := .inr ⟨_,rfl,.inr (.inl rfl)⟩
  have silent : ¬ frame.holds (some (false,true)) 26 := by
    intro live26
    have spoken := (agrees 6 (by decide) _).mp live26
    simp [frame,live,state,internal,output] at spoken
  refine ⟨?_,?_,voiced,(datesOfFour _).mpr recalled,silent,fun same =>
    silent ((same _).mpr recalled)⟩
  · intro e choice
    have topic : (answers e).topic e = 4 := by rcases choice with rfl|rfl <;> rfl
    refine ⟨fun single => ?_,?_⟩
    · have eq := single e 44 (.inr rfl) (.inl ⟨4,rfl⟩) topic rfl
      omega
    · exact someDecree _ (requiresFour choice) (responds e) (v := 44) (.inl ⟨4,rfl⟩) datesOfFour
  · have req := requiresFour (e := 24) (.inl rfl)
    apply (decreeIff _ req (responds _) (v := 24) (.inr rfl) datesOfFour).mpr
    intro u act same w live
    apply (agrees 4 (by decide) w).mpr
    apply (datesOfFour w).mp
    change (answers 24).topic u = 4 at same
    rw [← same]
    exact req u act (.inl w) live

end Speech

end Ethica.Proofs.III.BodilyDeterminationTests
