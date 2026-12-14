import Ethica.Proofs.TraceBoundary
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II.BodilyPresence
open I PartII ConstitutiveActs ConstituentBody PerceptualRange InTheObject
  AnswerParts AnswerOrder III.EssentialInputs EssenceProduction Contribution
variable {X A W T Act K D N B : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body e x : X} {now w : W} {clock : Clock i q part}

/-- Direct access to the occurrence of the first act would settle
existence even when no ideas of affections are consulted. -/
theorem firstOnly (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body) (w : W) :
    Knows (fun u v => clock.occurs u (i.idea body) ↔ clock.occurs v (i.idea body))
      (fun v => f.holds v body) w ↔ f.holds w body := by
  refine ⟨fun yes => yes w Iff.rfl,fun live v eq => ?_⟩
  have same := (clock.presence away obj).2
  exact (same v).mpr ((obj.2 v).mp (eq.mp ((obj.2 w).mpr ((same w).mp live))))

/-- Match the presence and absence of ideas in any fixed selection
of perceptions. No readout of the first act is provided. -/
def same (view : W → X → Prop) (select : X → Prop) (u v : W) :=
  ∀ z, select z → (view u z ↔ view v z)

/-- All alternatives without the body have a silent record. Thus
there are exactly two ways to settle existence using a background
report and access to a selection of the perceived ideas. -/
theorem alternatives (ex : Exercises i q t m)
    (away : ∃ v, ¬ f.holds v person) (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (base : W → W → Prop) (select : X → Prop) (w : W) :
    Knows (fun u v => base u v ∧ same (Perceived clock m now) select u v)
      (fun v => f.holds v body) w ↔
    Knows base (fun v => f.holds v body) w ∨ ∃ y, select y ∧ Perceived clock m now w y := by
  have live {u y} (hit : Perceived clock m now u y) :=
    ((clock.presence away obj).2 u).mpr (living ex obj first hit)
  constructor
  · intro known
    by_cases positive : ∃ y, select y ∧ Perceived clock m now w y
    · exact .inr positive
    left
    intro v related
    apply Classical.byContradiction
    intro no
    apply no
    refine known v ⟨related,fun y use => ?_⟩
    exact ⟨fun yes => (positive ⟨y,use,yes⟩).elim,fun yes => (no (live yes)).elim⟩
  rintro (known|⟨y,use,hit⟩) v ⟨base,report⟩
  · exact known v base
  exact live ((report y use).mp hit)

theorem oneIff (ex : Exercises i q t m)
    (away : ∃ v, ¬ f.holds v person) (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (select : X → Prop) (w : W) :
    Knows (same (Perceived clock m now) select) (fun v => f.holds v body) w ↔
      ∃ y, select y ∧ Perceived clock m now w y := by
  have no : ¬ Knows (fun _ _ => True) (fun v => f.holds v body) w := by
    have constit := (clock.presence away obj).2
    obtain ⟨v,gone⟩ := away
    exact fun yes => gone ((constit v).mp (yes v trivial))
  simpa only [true_and,no,false_or] using
    alternatives ex away obj first (fun _ _ => True) select w

/-- Any report that reveals whether the first act is occurring
suffices to bypass all selected perceptions. At a living state it
suffices even to exclude alternatives lacking that act. -/
theorem bypass (away : ∃ v, ¬ f.holds v person) (obj : Object clock person body)
    (base : W → W → Prop) (w : W) :
    Knows base (fun v => f.holds v body) w ↔
      ∀ v, base w v → clock.occurs v (i.idea body) := by
  have pair := (clock.presence away obj).2
  exact ⟨fun k v h => (obj.2 v).mpr ((pair v).mp (k v h)),
    fun k v h => (pair v).mpr ((obj.2 v).mp (k v h))⟩

/-- The sensation axiom only says that the idea of some affection
exercises a constituent act. The clock and input comparison make the
body's own contribution available through the first act. -/
theorem felt (h : Ground f) (book : EssenceProduction.Account p N)
    (ex : Exercises i q t m) (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body)
    (first : ∀ y, Initial clock.occurs part now y ↔ y = i.idea body)
    (a4 : Sensation clock m person body) (w : W) :
    f.holds w body ↔ ∃ e, Happens q m w (clock.time w) body e ∧
      Perceived clock m now w (i.idea e) ∧ IncludesNature f e body := by
  obtain ⟨gap,base⟩ := clock.presence away obj
  constructor
  · intro here
    obtain ⟨e,_,_,⟨mental,_⟩,j,k,test⟩ := a4 w ((base w).mp here)
    have occurs : clock.occurs w e := by
      apply Classical.byContradiction
      intro no
      have lost : Apart q e := ⟨w,clock.time w,no,fun g s => clock.sources g s w⟩
      exact no ((clock.dates.agreement lost.limited w _).mpr mental)
    have hit : Happens q m w (clock.time w) body e := ⟨occurs,j,k,test⟩
    have copy := (contribution h book ex.law ex.dates ex.positive ex.reflects clock.dates gap hit).2.1
    exact ⟨e,hit,⟨congrArg i.idea (i.faithful e),_,(first _).mpr rfl,copy⟩,
      natureOfCause h.cognition (m.causal _ _ (III.EssentialInputs.necessary test))⟩
  rintro ⟨_,_,perceived,_⟩
  exact (base w).mpr (living ex obj first perceived)

theorem reflectedBack (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body) (copy : Copies i m e)
    {j k} (hit : sensitive m (i.idea body,j) (i.idea e,k)) :
    sensitive m (body,j) (e,k) := by
  obtain ⟨g,r,u,v,agree,diff⟩ := hit
  have ne : g ≠ i.idea body := by
    obtain ⟨w,gone⟩ := away
    rintro rfl
    exact gone ((obj.2 w).mp (clock.sources _ r.1.1.1 w))
  refine ⟨g,r,pull i.idea u,pull i.idea v,?_,?_⟩
  · intro y d distinct
    exact agree _ _ fun eq => distinct (Prod.ext
      (by simpa only [i.faithful] using congrArg i.object (congrArg Prod.fst eq))
      (Prod.mk.inj eq).2)
  intro eq
  have fixed : u g = v g := funext fun _ => agree _ _ fun e => ne (congrArg Prod.fst e)
  have yes := copy g r k u v eq (u g)
  rw [asGiven,fixed,asGiven] at yes
  exact diff yes

theorem toEvent (away : ∃ v, ¬ f.holds v person) (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (copy : Copies i m e) (seen : Perceived clock m now w (i.idea e)) :
    Happens q m w (clock.time w) body e := by
  have here := TraceBoundary.actual seen
  obtain ⟨_,z,start,_,j,k,src⟩ := seen
  rw [(first _).mp start] at src
  exact ⟨here,j,k,reflectedBack away obj copy src⟩

/-- Postulate IV at the level of intervention tests. Dependence
on two other extended modes is enough. Neither has to be a part,
and together they need not suffice to produce the body. -/
def Supplier (i : Ideas f) (m : Mechanism f Act K D) (body x : X) :=
  x ≠ body ∧ i.aspect x = i.extension ∧ ¬ Substance f x ∧
    ∃ j k, sensitive m (x,j) (body,k)

def Renewal (i : Ideas f) (m : Mechanism f Act K D) (body : X) :=
  ∃ x y, x ≠ y ∧ Supplier i m body x ∧ Supplier i m body y

/-- Fix the background report and interrupt all but at most one
supplier. Neither absence nor a verdict of ignorance is specified. -/
def Interruption (clock : Clock i q part) (m : Mechanism f Act K D)
    (body : X) (base : W → B) (v : W) :=
  ∃ w, base v = base w ∧ ∀ x y, Supplier i m body x → Supplier i m body y →
    clock.occurs w x → clock.occurs w y → x = y

theorem exercised (ex : Exercises i q t m) (obj : Object clock person body)
    (src : Supplier i m body x) (w : W) (here : f.holds w body) :
    clock.occurs w x ∧ clock.occurs w (i.idea x) ∧
      f.cause x body ∧ f.cause (i.idea x) (i.idea body) := by
  obtain ⟨_,_,_,j,k,hit⟩ := src
  have mental := reflection ex.reflects hit
  have live := (clock.objects body obj.1 w).mpr here
  have mind := clock.entries body obj.1 w (clock.dates.complete body w _ live)
  exact ⟨requires ex.dates ex.positive hit _ _ live,
    requires ex.dates ex.positive mental _ _ mind,
    m.causal _ _ (necessary hit),m.causal _ _ (necessary mental)⟩

/-- A supplier's idea is needed at every living state. If it were
a constituent act, its object would be a second object of this mind. -/
theorem outside (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body) (src : Supplier i m body x) :
    ¬ part (i.idea x) := by
  intro member
  have obj := (only _).mpr rfl
  apply src.1
  apply (only x).mp
  refine ⟨member,fun w => ⟨fun active => (thinks w).mpr ⟨_,member,active⟩,?_⟩⟩
  intro alive
  obtain ⟨_,_,_,_,_,hit⟩ := src
  exact requires ex.dates ex.positive (reflection ex.reflects hit) _ _ ((obj.2 w).mpr alive)

/-- Even an extra row added to all the constituent acts does
not suffice to determine answers at the first idea. -/
theorem incomplete (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body)
    (many : Renewal i m body) (z : X) :
    ¬ Relative m (i.idea body) (fun y => part y ∨ y = z) := by
  intro enough
  have one (a) (src : Supplier i m body a) : i.idea a = z := by
    have missing := outside ex thinks only src
    obtain ⟨_,_,_,j,k,hit⟩ := src
    exact (JointContact.essential (stock := fun y => part (i.idea y) ∨ i.idea y = z)
      hit (down ex.reflects enough)).resolve_left missing
  obtain ⟨a,b,ne,left,right⟩ := many
  apply ne
  simpa only [i.faithful] using congrArg i.object ((one a left).trans (one b right).symm)

theorem unaided (ex : Exercises i q t m) (obj : Object clock person body)
    (many : Renewal i m body) {base : W → B} (loss : Interruption clock m body base w) :
    ¬ Knows (fun s t => base s = base t) (fun v => f.holds v body) w := by
  rintro known
  obtain ⟨a,b,ne,left,right⟩ := many
  obtain ⟨v,eq,few⟩ := loss
  have here := known v eq
  exact ne (few a b left right (exercised ex obj left v here).1 (exercised ex obj right v here).1)

/-- Only proper extended objects are eligible in the comparison.
Selection may be partial or even empty. The definition never tests
whether the body actually contributes. -/
def monitor (i : Ideas f) (body : X) (select : X → Prop) (y : X) :=
  select y ∧ i.object y ≠ body ∧ i.aspect (i.object y) = i.extension

def accessible (clock : Clock i q part) (m : Mechanism f Act K D)
    (now : W) (body : X) (base : W → B) (select : X → Prop) (u v : W) :=
  base u = base v ∧ same (Perceived clock m now) (monitor i body select) u v

/-- An exercised bodily input and its perception at the same instant.
The conceptual involvement is proved from that input. -/
def AffectionEvidence (clock : Clock i q part) (m : Mechanism f Act K D)
    (now : W) (body : X) (select : X → Prop) (v : W) :=
  ∃ e, select (i.idea e) ∧ e ≠ body ∧ i.aspect e = i.extension ∧
    Happens q m v (clock.time v) body e ∧ Perceived clock m now v (i.idea e) ∧
    IncludesNature f e body

variable {select : X → Prop} {base : W → B}

theorem evidenceIff (a4 : A4 f) (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (copy : ∀ e, monitor i body select (i.idea e) → Copies i m e) :
    AffectionEvidence clock m now body select w ↔
      ∃ y, monitor i body select y ∧ Perceived clock m now w y := by
  constructor
  · rintro ⟨e,chosen,proper,extended,_,seen,_⟩
    exact ⟨_,by simpa only [monitor,i.faithful] using And.intro chosen ⟨proper,extended⟩,seen⟩
  rintro ⟨y,chosen,seen⟩
  have take : monitor i body select (i.idea (i.object y)) := by rwa [seen.1]
  have active : Perceived clock m now w (i.idea (i.object y)) := by rwa [seen.1]
  have hit := toEvent away obj first (copy _ take) active
  refine ⟨_,take.1,chosen.2.1,chosen.2.2,hit,active,?_⟩
  obtain ⟨_,_,_,src⟩ := hit
  exact natureOfCause a4 (m.causal _ _ (necessary src))

/-- A candidate bodily trait must survive every indistinguishable
alternative. Test this by physical events, including omissions. -/
def Separates (clock : Clock i q part) (m : Mechanism f Act K D)
    (body : X) (base : W → B) (select : X → Prop) (w : W) (claim : W → Prop) :=
  ∀ v, base w = base v → ¬ claim v → ∃ e, monitor i body select (i.idea e) ∧
    ¬ (Happens q m w (clock.time w) body e ↔ Happens q m v (clock.time v) body e)

theorem tests (h : Ground f) (book : Account p N) (ex : Exercises i q t m)
    (away : ∃ v, ¬ f.holds v person) (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (copy : ∀ e, monitor i body select (i.idea e) → Copies i m e)
    (w : W) (claim : W → Prop) :
    Knows (accessible clock m now body base select) claim w ↔
      Separates clock m body base select w claim := by
  have agrees (v e) (take : monitor i body select (i.idea e)) :
      Happens q m v (clock.time v) body e ↔ Perceived clock m now v (i.idea e) := by
    refine ⟨fun hit => ?_,toEvent away obj first (copy e take)⟩
    have gap := (clock.presence away obj).1
    have seen := (contribution h book ex.law ex.dates ex.positive ex.reflects clock.dates gap hit).2.1
    exact ⟨congrArg i.idea (i.faithful e),_,(first _).mpr rfl,seen⟩
  constructor
  · intro known v fixed no
    apply Classical.byContradiction
    intro none
    apply no
    apply known v
    refine ⟨fixed,fun y chosen => ?_⟩
    by_cases eq : i.idea (i.object y) = y
    · have take : monitor i body select (i.idea (i.object y)) := by rwa [eq]
      have sameHit := Classical.byContradiction (fun diff => none ⟨_,take,diff⟩)
      have sameIdea := (agrees w _ take).symm.trans (sameHit.trans (agrees v _ take))
      rwa [eq] at sameIdea
    exact ⟨fun see => (eq see.1).elim,fun see => (eq see.1).elim⟩
  rintro separate v ⟨fixed,report⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨e,take,diff⟩ := separate v fixed no
  exact diff ((agrees w _ take).trans ((report _ take).trans (agrees v _ take).symm))

end Ethica.Proofs.II.BodilyPresence

namespace Ethica.Proofs.II
open I PartII ConstitutiveActs ConstituentBody PerceptualRange InTheObject
  AnswerParts EssenceProduction Contribution BodilyPresence
variable {X A W T Act K D N B : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}

/-- II.19 on the clock of II.13. The causes needed for a complete
answer are distinct from the information settling existence. The
loss of supplies is used only against unaided information. -/
theorem p19 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (many : Renewal i m body) (base : W → B) (w : W)
    (loss : Interruption clock m body base w) (select : X → Prop)
    (copy : ∀ e, monitor i body select (i.idea e) → Copies i m e) :
    (∀ x, Object clock person x ↔ x = body) ∧
    (∀ x, Supplier i m body x → ¬ part (i.idea x) ∧
      ∀ v, f.holds v body → clock.occurs v x ∧ clock.occurs v (i.idea x) ∧
        f.cause x body ∧ f.cause (i.idea x) (i.idea body)) ∧
    (∀ y, ¬ Relative m (i.idea body) (fun z => part z ∨ z = y)) ∧
    ¬ Knows (fun s t => base s = base t) (fun v => f.holds v body) w ∧
    (Knows (accessible clock m now body base select) (fun v => f.holds v body) w ↔
      AffectionEvidence clock m now body select w) ∧
    ∀ claim : W → Prop, (∀ v, claim v → f.holds v body) →
      (Knows (accessible clock m now body base select) claim w ↔
        AffectionEvidence clock m now body select w ∧ Separates clock m body base select w claim) := by
  obtain ⟨only,first,_⟩ := p13 h book minimal read ex life typed eligible extended a4 a5 free
  have obj := (only _).mpr rfl
  have no := unaided ex obj many loss
  have via : Knows (accessible clock m now body base select) (fun v => f.holds v body) w ↔
      AffectionEvidence clock m now body select w := by
    unfold accessible
    rw [alternatives ex life.away obj first,or_iff_right no,
      evidenceIff h.cognition life.away obj first copy]
  refine ⟨only,fun _ src => ⟨outside ex life.thinks only src,exercised ex obj src⟩,
    incomplete ex life.thinks only many,no,via,?_⟩
  intro claim entails
  have sep := tests (base := base) h book ex life.away obj first copy w claim
  exact ⟨fun know => ⟨via.mp (fun v matchView => entails v (know v matchView)),sep.mp know⟩,
    fun answer => sep.mpr answer.2⟩

end Ethica.Proofs.II
