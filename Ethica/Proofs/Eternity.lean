import Ethica.Proofs.Intuition
import Ethica.Proofs.EmbodiedIdeas

namespace Ethica.Proofs.V

open PartIII PartIV
variable {X A W H Act S O V : Type} {f : I.Frame X A W} {i : II.Ideas f}

structure Memory (X : Type) where
  embodied : Nat → Prop
  traces : Nat → X → Prop
  bodily : ∀ t x, traces t x → embodied t
  image : Nat → X → Prop
  traceOf : ∀ t x, image t x → traces t x

def Remember (mem : Memory X) (t : Nat) (x : X) :=
  mem.image t x ∧ ∃ s, s < t ∧ mem.traces s x

theorem traceReport (mem : Memory X) (t : Nat) (ended : ¬ mem.embodied t) :
    ∀ x, ¬ mem.image t x ∧ ¬ Remember mem t x := by
  have no (x) (seen : mem.image t x) := ended (mem.bodily t x (mem.traceOf t x seen))
  exact fun x => ⟨no x, fun remembered => no x remembered.1⟩

def Timeless (o : I.Order f H Act) (x : X) :=
  ∃ a, ∀ w, o.acts w x a ∧ ∀ b, o.acts w x b → b = a

variable {T Move N : Type} {world : World X} {l : III.Life world T Move}
  {o : I.Order f H Act} {p : I.Production f} (d : III.Dynamics l o N)

/-- A body's formal content is tested by its contributions in every
setting. The test names no particular instant or duration. -/
def formalContent (m : II.Mind i) :=
  d.response (d.essence (i.object m.mind))

def constituent (m : II.Mind i) (n : N) :=
  ∃ y, II.First m.toActivity y ∧ III.Striving d (i.object y) n

/-- The same contribution profile must be prescribed by the
source's law, and realized by that law in every lawful history. -/
def fromSource (g x : X) (profile : Option X → Move) :=
  f.cause g x ∧ f.needs x g ∧ profile = d.perform (o.law g x) ∧
  ∀ w, ∃ a, o.acts w x a ∧ ∀ r, o.acts w x r → d.perform r = profile

/-- What the order fixes before we identify any act with an essence.
The act of the represented thing can be recovered from its idea
by taking the object. No rule for reading the idea's own act enters. -/
theorem ideaPrescription (h : I.Ground f) (real : I.Realizes p o) (i : II.Ideas f) :
    ∃ g, I.Root f g ∧ ∀ x, I.Follows p g x ∧ f.inside (i.idea x) g ∧
      i.object (i.idea x) = x ∧ Timeless o (i.idea x) ∧
      ∀ w a, o.acts w (i.object (i.idea x)) a ↔ a = o.law g x := by
  obtain ⟨g,r,_,all⟩ := II.ideasInOrder h p o real i
  obtain ⟨z,rz,_,range,_⟩ := I.p16 h p.express
  have produced := range.mp p.articulate
  rw [r.1.2 z rz.1.1.1] at produced
  obtain ⟨_,_,invariant⟩ := I.fixedActions h p o real
  refine ⟨g,r,fun x => ?_⟩
  obtain ⟨a,law⟩ := invariant (i.idea x)
  refine ⟨produced x,(all x).1,(all x).2.1,⟨a,fun w => ⟨(law w).1.1,(law w).2⟩⟩,?_⟩
  intro w b
  rw [i.faithful,o.rule,r.1.2 _ (o.divine w).1]
  exact ⟨And.right,fun eq => ⟨real _ _ (produced x),eq⟩⟩

/-- An additional test for reading through the idea's act alone.
The exact obstruction is a pair of ideas with the same act whose
objects act differently. The decoder is only required on actual inputs. -/
theorem decoderIff (h : I.Ground f) (real : I.Realizes p o) (i : II.Ideas f)
    {g : X} (root : I.Root f g) :
    (∃ read : Act → Act, ∀ w x a, o.acts w (i.idea x) a → o.acts w x (read a)) ↔
    ∀ x y, o.law g (i.idea x) = o.law g (i.idea y) → o.law g x = o.law g y := by
  classical
  obtain ⟨z,rz,all⟩ := ideaPrescription h real i
  rw [root.1.2 z rz.1.1.1] at all
  have acts (w x a) : o.acts w x a ↔ a = o.law g x := by
    simpa only [i.faithful] using (all x).2.2.2.2 w a
  constructor
  · rintro ⟨read,correct⟩ x y same
    have eq (v) := (acts o.initial v _).mp
      (correct o.initial v _ ((acts _ _ _).mpr rfl))
    rw [← eq x,← eq y,same]
  · intro stable
    have existsRead (a : Act) : ∃ b, ∀ x, a = o.law g (i.idea x) → b = o.law g x := by
      by_cases used : ∃ y, a = o.law g (i.idea y)
      · obtain ⟨y,eq⟩ := used
        exact ⟨o.law g y,fun x hit => stable y x (eq.symm.trans hit)⟩
      exact ⟨a,fun x hit => (used ⟨x,hit⟩).elim⟩
    exact ⟨fun a => Classical.choose (existsRead a),fun w x a input =>
      (acts w x _).mpr (Classical.choose_spec (existsRead a) x ((acts w _ _).mp input))⟩

/-- A candidate response may be tested one setting at a time, even
in different histories. Identifying the resulting response with
the body's essence still uses the nature law in Dynamics. -/
theorem p22 (h : I.Ground f) (real : I.Realizes p o) (i : II.Ideas f) :
    ∃ g, I.Root f g ∧ ∀ x, I.Follows p g x ∧ f.inside (i.idea x) g ∧
      i.object (i.idea x) = x ∧ Timeless o (i.idea x) ∧
      fromSource d g x (d.response (d.essence (i.object (i.idea x)))) ∧
      ∀ profile : Option X → Move,
        (∀ c, III.Exercise d (i.object (i.idea x)) c (profile c)) ↔
          profile = d.response (d.essence x) := by
  obtain ⟨g,r,all⟩ := ideaPrescription h real i
  refine ⟨g,r,fun x => ?_⟩
  obtain ⟨follows,inside,obj,fixed,acts⟩ := all x
  obtain ⟨cause,needs,nature⟩ := sourceLaw d h p r x
  rw [obj] at acts
  refine ⟨follows,inside,obj,fixed,?_⟩
  rw [obj,nature]
  refine ⟨⟨cause,needs,rfl,fun w => ⟨_,(acts w _).mpr rfl,
    fun a yes => congrArg d.perform ((acts w a).mp yes)⟩⟩,fun profile => ?_⟩
  constructor
  · intro tested
    funext c
    obtain ⟨w,a,yes,answer⟩ := tested c
    rw [(acts w a).mp yes] at answer
    exact answer.symm
  · rintro rfl c
    exact ⟨o.initial,_,(acts o.initial _).mpr rfl,rfl⟩

/-- One biography gives a physical calendar, a dating of ideas
and a set of affections of the body. Content may vary freely.
There are no traces or implications from memory to presence. -/
structure Biography (m : II.Mind i) where
  scope : I.Scope f Nat
  dating : II.Dating i scope
  causes : I.CausalAccount f
  calendar : Nat → W
  mode : X → Prop
  content : Nat → X → X → Prop
  possible : ∀ e, mode e → ∃ req, causes.rule e req
  requires : III.PowerVariation.requiresBody causes m.body mode
  during : ∀ t, f.holds (calendar t) m.body ↔ scope.present m.body m.now t
  align : ∀ e, mode e → ∀ t,
    (f.holds (calendar t) (i.idea e) → scope.present (i.idea e) m.now t) ∧
    (scope.present e m.now t → f.holds (calendar t) e)
  anchor : ∃ t, calendar t = m.now
  ends : ∃ t, ¬ f.holds (calendar t) m.body

namespace Biography

variable {m : II.Mind i} (s : Biography m)

def book : Register X W := ⟨m.body,s.calendar,s.mode⟩
def embodied (n : Nat) := f.holds (s.calendar n) m.body
def image := s.book.image i s.content
def remembers := Register.recollection s.image

theorem living (h : I.Ground f) : ∃ n, s.embodied n := by
  obtain ⟨n,now⟩ := s.anchor
  exact ⟨n,by rw [embodied,now]; exact (II.bodyReport m h).2.2.1⟩

/-- The gap in the body's life forces a gap for each of its
affections. I.6 excludes their substantiality from a possible
production. Different affections can occur on different dates. -/
theorem modeWithGap (a4 : I.A4 f) (e : X) (hit : s.mode e) : I.ModeWithGap s.scope e := by
  obtain ⟨req,law⟩ := s.possible e hit
  have own := s.requires e hit req law
  refine ⟨fun sub => I.p6 f a4 sub (s.causes.external _ _ law _ own)
    (s.causes.produces _ _ law _ own),?_⟩
  intro always
  obtain ⟨n,gone⟩ := s.ends
  have present := (s.align e hit n).2 (always m.now n)
  obtain ⟨used,rule,acts⟩ := s.causes.covers _ _ present
  exact gone (s.causes.present _ _ _ (acts _ (s.requires e hit used rule)))

/-- The biography does not assume that the ideas of its affections
are soundly dated. This follows from II.8C for the modes just found. -/
theorem sound (a4 : I.A4 f) : s.book.sound i :=
  s.book.ofDating i s.dating m.now (s.modeWithGap a4) s.align

theorem silence (a4 : I.A4 f) {n : Nat} (ended : ¬ s.embodied n) :
    ∀ x, ¬ s.image n x ∧ ¬ s.remembers n x := by
  have need : s.book.required s.causes := s.requires
  exact fun _ => ⟨fun hit => ended (p21 s.book (s.sound a4) need s.content (.inl hit)).1,
    fun hit => ended (p21 s.book (s.sound a4) need s.content (.inr hit)).1⟩

end Biography

/-- The criterion for being a constituent uses no dates, images,
memory or comparison between biographies. -/
theorem profileIff (b : III.Embodiment l o p) (m : II.Mind i) :
    ∀ n, constituent d m n ↔ d.response n = d.response (d.essence m.body) := by
  have obj := (II.bodyReport m b.ground).1
  have first (y) : II.First m.toActivity y ↔ y = m.mind :=
    II.firstIdea m.toActivity m.a3 m.focus y
  intro n
  unfold constituent
  simp only [first,exists_eq_left,obj,III.strivingProfile d b]

theorem bodyIdea (h : I.Ground f) (m : II.Mind i) : i.idea m.body = m.mind := by
  rw [← (II.bodyReport m h).1]
  exact congrArg i.idea (i.faithful _)

/-- The idea that expresses this body's essence in V.22 is
the mind's first idea. The identification needs no biography. -/
theorem formalSource (h : I.Ground f) (real : I.Realizes p o) (m : II.Mind i) :
    ∃ g, I.Root f g ∧ f.inside m.mind g ∧ Timeless o m.mind ∧
      fromSource d g m.body (formalContent d m) := by
  obtain ⟨g,r,all⟩ := p22 d h real i
  obtain ⟨_,inside,_,eternal,profile,_⟩ := all m.body
  have same := bodyIdea h m
  rw [same] at inside eternal profile
  exact ⟨g,r,inside,eternal,profile⟩

/-- V.23, the undated claim. The source prescribes exactly the
responses belonging to a constituent, even if powers with distinct
names have that response. There is at least one such constituent. -/
theorem prescribedIff (b : III.Embodiment l o p) (m : II.Mind i) :
    ∃ g, I.Root f g ∧ Timeless o m.mind ∧ constituent d m (d.essence m.body) ∧
      ∀ n, constituent d m n ↔ fromSource d g m.body (d.response n) := by
  obtain ⟨g,r,_,fixed,profile⟩ := formalSource d b.ground b.real m
  have criterion := profileIff d b m
  refine ⟨g,r,fixed,(criterion _).mpr rfl,fun n => ?_⟩
  unfold formalContent at profile
  rw [(II.bodyReport m b.ground).1] at profile
  rw [criterion]
  exact ⟨fun eq => eq.symm ▸ profile,fun law => law.2.2.1.trans profile.2.2.1.symm⟩

/-- The first idea has a uniquely identifiable content even
when neither it nor its object has a dated occurrence. -/
theorem p23 (b : III.Embodiment l o p)
    (m : II.Mind i) (story : Biography m) :
    (∃ g, I.Root f g ∧ f.inside m.mind g ∧ Timeless o m.mind ∧
      fromSource d g m.body (formalContent d m)) ∧
    (∀ n, constituent d m n ↔ d.response n = d.response (d.essence m.body)) ∧
    (∀ t, story.embodied t ↔ story.scope.present m.mind m.now t) ∧
    ∀ t, ¬ story.embodied t →
      ¬ story.dating.dated m.mind m.now t ∧ ¬ story.scope.present m.mind m.now t ∧
      constituent d m (d.essence m.body) ∧ ∀ x, ¬ story.remembers t x := by
  have same := bodyIdea b.ground m
  have part := profileIff d b m
  obtain ⟨last,ended⟩ := story.ends
  have finite : I.ModeWithGap story.scope m.body :=
    ⟨(II.bodyReport m b.ground).2.2.2,fun always => ended ((story.during last).mpr (always _ _))⟩
  have sync (t) : story.embodied t ↔ story.scope.present m.mind m.now t := by
    rw [Biography.embodied,story.during,← same,story.dating.realized _ finite]
    exact ⟨story.dating.complete _ _ _,fun seen => by
      simpa only [i.faithful] using story.dating.sound _ _ _ seen⟩
  refine ⟨formalSource d b.ground b.real m,part,sync,fun t dead => ?_⟩
  have absent := mt (story.during t).mpr dead
  obtain ⟨_,_,_,undated⟩ := II.undatedIdea b.ground p i story.scope story.dating.dated
    story.dating.sound absent
  rw [same] at undated
  exact ⟨undated,mt (sync t).mpr dead,(part _).mpr rfl,fun x => (story.silence b.ground.cognition dead x).2⟩

/-- Recover the stronger identity of names exactly when the
particular body admits no rival name for its prescription. -/
theorem namedContentIff (b : III.Embodiment l o p) (m : II.Mind i) :
    (∀ n, constituent d m n ↔ n = d.essence m.body) ↔
    ∀ n, d.response n = d.response (d.essence m.body) → n = d.essence m.body := by
  have eq := profileIff d b m
  exact ⟨fun names n same => (names n).mp ((eq n).mpr same),
    fun unique n => (eq n).trans ⟨unique n,congrArg d.response⟩⟩

def StrictGain (coarse fine : S → O) :=
  IV.Refines fine coarse ∧ ¬ IV.Refines coarse fine

theorem p28 (j : II.Judgment S O V) (origin : PartII.Kind)
    (earlier : origin ≠ .intuition)
    (imagination : origin = .imagination → III.Passive j)
    (active : III.Active j) : origin = .reason := by
  apply PartV.e5p28 origin earlier
  exact fun first => (IV.reportLimits j (imagination first)).1 active

theorem p30 (h : I.Ground f) (m : II.Mind i) (knows : X → Prop)
    (body : knows m.body)
    (closed : ∀ x y, knows x → f.needs x y → knows y) :
    ∃ g, I.Root f g ∧ knows g ∧ f.inside m.mind g ∧ f.needs m.body g := by
  obtain ⟨g, r, all⟩ := commonGround h i
  have mode := (II.bodyReport m h).2.2.2
  have need := (all m.body).2.resolve_left (fun eq => mode (eq.symm ▸ r.1.1.1))
  exact ⟨g, r, closed _ _ body need, (r.2 _).1, need⟩

theorem passionReport (mem : Memory X) (passion : Nat → Prop)
    (images : ∀ t, passion t → ∃ x, mem.image t x) :
    ∀ t, passion t → mem.embodied t := by
  intro t passive
  obtain ⟨x, image⟩ := images t passive
  exact Classical.byContradiction fun ended => (traceReport mem t ended x).1 image

/-- The binary event is continued life at a given horizon. A fear
episode is the painful forecast of its failure under a particular
history and cue. Compare identical cues and histories throughout. -/
structure Reminder (F : Type) where
  date : Int
  future : 0 < date
  history : Nat → F ⊕ (Int × Affect) → Prop
  time : Nat
  image : F → Prop

def fears {F : Type} (j : II.Judgment S O Bool) (s : S) (r : Reminder F) :=
  III.anticipation j s r.date false r.history r.time r.image

/-- Count exposure to harms by the adverse outcomes left open by
the evidence. A settled harm can still cause pain. -/
def exposed (view : S → O) (s : S) (harm : S → Prop) :=
  ∃ u v, view s = view u ∧ view s = view v ∧ harm u ∧ ¬ harm v

theorem fewerThreats (old new : II.Judgment S O Bool) (s : S)
    (same : old.reality = new.reality) (retains : IV.Refines new.signal old.signal)
    (doubt : II.CanDoubt old s) (settled : II.ClearAt new s) :
    IV.adds old.signal new.signal ∧ IV.extendsPower (exposed new.signal s) (exposed old.signal s) := by
  obtain ⟨⟨u,first,loss⟩,⟨v,second,life⟩⟩ := (III.alternatives old s false).mp doubt
  have diff : old.reality u ≠ old.reality v :=
    fun eq => Bool.false_ne_true (loss.symm.trans (eq.trans life))
  have split : ¬ IV.Refines old.signal new.signal := by
    intro reverse
    apply diff
    rw [same]
    exact (settled u (reverse _ _ first.symm)).symm.trans (settled v (reverse _ _ second.symm))
  refine ⟨(IV.rationalQuestions _ _).2.2.2.mpr ⟨retains,split⟩,?_,fun t => old.reality t = false,
    ⟨u,v,first.symm,second.symm,loss,fun dead => diff (loss.trans dead.symm)⟩,?_⟩
  · rintro harm ⟨a,b,l,r,yes,no⟩
    exact ⟨a,b,retains _ _ l,retains _ _ r,yes,no⟩
  · rintro ⟨a,b,l,r,yes,no⟩
    have equal : old.reality a = old.reality b := by
      rw [same]
      exact (settled _ l).symm.trans (settled _ r)
    exact no (equal.symm.trans yes)

theorem p38 {F : Type} (cue : F) (old new : II.Judgment S O Bool) (s : S)
    (same : old.reality = new.reality) (retains : IV.Refines new.signal old.signal) :
    (∀ r : Reminder F, fears new s r → fears old s r) ∧
    (IV.extendsPower (fears (F := F) new s) (fears old s) ↔
      II.CanDoubt old s ∧ II.ClearAt new s) ∧
    (∀ r : Reminder F, fears old s r → ∀ a, IV.attends old s a → ¬ IV.goodInItself a) ∧
    (III.Passive new → III.Passive old) ∧
    (II.CanDoubt old s → II.ClearAt new s → IV.adds old.signal new.signal ∧
      IV.extendsPower (exposed new.signal s) (exposed old.signal s)) := by
  have transfer (b) (candidate : II.Candidates new (new.signal s) b) :
      II.Candidates old (old.signal s) b := by
    obtain ⟨t,eq,yes⟩ := candidate
    exact ⟨t,retains t s eq,by rwa [same]⟩
  have fewer (r : Reminder F) (fear : fears new s r) : fears old s r :=
    ⟨fear.1,fear.2.1,transfer _ fear.2.2.1,transfer _ fear.2.2.2⟩
  refine ⟨fewer,⟨?_,?_⟩,fun r episode a attention =>
    (IV.feltAlternatives old s r.date false r.history r.time r.image episode a attention).2.1,?_,fewerThreats old new s same retains⟩
  · rintro ⟨_,r,thenFear,nowCalm⟩
    have settled : ¬ II.CanDoubt new s := fun doubt =>
      nowCalm ⟨thenFear.1,thenFear.2.1,(III.alternatives new s false).mp doubt⟩
    have stable (t) (eq : new.signal s = new.signal t) :
        new.reality t = new.interpret (new.signal s) :=
      Classical.byContradiction fun diff => settled ⟨_,⟨t,eq.symm,rfl⟩,diff⟩
    exact ⟨(III.alternatives old s false).mpr thenFear.2.2,
      fun t eq => (stable s rfl).trans (stable t eq).symm⟩
  · rintro ⟨doubt,clear⟩
    obtain ⟨h,n,earlier,_⟩ := (III.recalledForecast old s 1 cue false).mpr ⟨by decide,doubt⟩
    exact ⟨fewer,⟨1,by decide,h,n,fun y => y = cue⟩,earlier,III.certain new s clear _ _ _ _ _⟩
  · rintro ⟨u,v,eq,ne⟩
    exact ⟨u,v,retains u v eq,by rwa [same]⟩

theorem numericalConversion {i : II.Ideas f} (h : I.Ground f) (m : II.Mind i) {small large : Nat}
    (majority : small < large) (events : Fin large → X)
    (distinct : ∀ x y, events x = events y → x = y) (occurs : ∀ n, m.event m.body (events n))
    (eternal : Nat) (convert : ∀ ideas : Fin large → X, (∀ n, m.sees (ideas n)) →
      (∀ x y, ideas x = ideas y → x = y) → large ≤ eternal) :
    small + large - eternal < eternal := by
  obtain ⟨ideas, seen, _, diff⟩ := II.capacityReport m h events distinct occurs
  exact PartV.e5p39 large eternal (small+large) (by omega) (convert ideas seen diff)

theorem numericalPerfection (total first second : Nat) (room : second ≤ total)
    (perfect : Nat → Nat) (step : ∀ n, perfect n < perfect (n+1)) :
    (perfect first < perfect second ↔ first < second) ∧
    (first < second ↔ total - second < total - first) := by
  refine ⟨⟨?_, fun lt => e4p38 lt perfect step⟩, PartV.e5p40 first second total room⟩
  intro rise
  rcases Nat.lt_trichotomy first second with lt | eq | gt
  · exact lt
  · subst first; exact (Nat.lt_irrefl _ rise).elim
  · exact (Nat.lt_asymm rise (e4p38 gt perfect step)).elim

theorem restraint (j : II.Judgment S O V) (joy : II.Adequate j)
    (temptation : S → S → Prop)
    (conflict : ∀ s t, temptation s t → j.signal s = j.signal t → j.reality s ≠ j.reality t) :
    III.Active j ∧ ¬ III.Passive j ∧
      ∀ s t, j.signal s = j.signal t → ¬ temptation s t := by
  obtain ⟨act, calm⟩ := activeOfClear j joy
  exact ⟨act, calm, fun s t same threat => calm ⟨s, t, same, conflict s t threat same⟩⟩

def PeaceOrder (peace : (S → S) → Nat) :=
  (∀ fine coarse, IV.Refines fine coarse → peace coarse ≤ peace fine) ∧
  ∀ coarse, StrictGain coarse id → peace coarse < peace id

theorem fullInformation (j : II.Judgment S S S) (world : j.reality = id)
    (peace : (S → S) → Nat) (order : PeaceOrder peace) :
    (Best peace j.signal ↔ III.Active j) ∧
    (Best peace j.signal → ¬ III.Passive j ∧
      ∀ response : S → Bool, IV.Available j.signal response) := by
  have adequate (best : Best peace j.signal) : II.Adequate j := by
    intro s t same
    rw [world]
    apply Classical.byContradiction
    intro diff
    have gain : StrictGain j.signal id :=
      ⟨fun _ _ eq => congrArg j.signal eq, fun rev => diff (rev s t same)⟩
    exact Nat.not_lt_of_ge (best id) (order.2 _ gain)
  refine ⟨⟨fun best => (activeOfClear j (adequate best)).1, ?_⟩, ?_⟩
  · intro active other
    apply order.1
    intro x y same
    have eq := (III.reportIff j).1.mp active x y same
    rw [world] at eq
    exact congrArg other eq
  · intro best
    obtain ⟨⟨solve, works⟩, calm⟩ := activeOfClear j (adequate best)
    rw [world] at works
    exact ⟨calm, fun response => ⟨fun obs => response (solve obs),
      fun s => congrArg response (works s)⟩⟩

namespace Restraint

abbrev Situation := Bool × Bool

def limited : II.Judgment Situation Situation Situation where
  signal s := (s.1, false)
  reality := id
  interpret := id
  supported s := ⟨(s.1, false), rfl, rfl⟩

noncomputable def peace (signal : Situation → Situation) : Nat := by
  classical
  exact if IV.Refines signal id then 1 else 0

theorem ordered : PeaceOrder peace := by
  classical
  have full : IV.Refines (id : Situation → Situation) id := fun _ _ same => same
  constructor
  · intro fine coarse refines
    by_cases h : IV.Refines coarse id
    · have also : IV.Refines fine id := fun s t same => h _ _ (refines s t same)
      simp [peace, h, also]
    · simp [peace, h]
  · intro coarse gain
    simp [peace, gain.2, full]

theorem singleSuccess :
    IV.Available limited.signal Prod.fst ∧ ¬ IV.Available limited.signal Prod.snd ∧
    ¬ Best peace limited.signal := by
  have missed : ¬ IV.Available limited.signal Prod.snd := by
    rintro ⟨law, works⟩
    exact Bool.false_ne_true ((works (false, false)).symm.trans (works (false, true)))
  exact ⟨⟨Prod.fst, fun _ => rfl⟩, missed,
    fun best => missed (((fullInformation limited rfl peace ordered).2 best).2 Prod.snd)⟩

end Restraint
end Ethica.Proofs.V
