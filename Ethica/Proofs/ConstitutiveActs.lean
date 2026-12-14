import Ethica.Proofs.ConstitutiveDates

namespace Ethica.Proofs.II.ConstitutiveActs
open I HumanEssence
variable {X A W T : Type} {f : Frame X A W} {i : Ideas f}
  {m : W → X → Prop} {person : X} {part : X → Prop} {now : W} {q : Scope f T}

/-- Tokens of this individual's thinking. The individual thinks
whenever present. Any one of these acts requires this individual. -/
def Thinking (f : Frame X A W) (m : W → X → Prop) (person : X) (part : X → Prop) :=
  ∀ w, f.holds w person ↔ ∃ y, part y ∧ m w y

/-- Read natural priority by asymmetric dependence in exercise. -/
def Prior (m : W → X → Prop) (y z : X) :=
  (∀ w, m w z → m w y) ∧ ∃ w, m w y ∧ ¬ m w z

/-- Both directions matter. The dependent act cannot occur alone.
Its idea can occur in this individual without that act. -/
def Dependence (i : Ideas f) (m : W → X → Prop) (part : X → Prop) :=
  ∀ z, part z → i.idea (i.object z) ≠ z → ∃ x, part (i.idea x) ∧ Prior m (i.idea x) z

/-- A finite list of alternatives. Any one state may contain many
other acts, even infinitely many. -/
def Cover (f : Frame X A W) (m : W → X → Prop) (person : X) (part : X → Prop) :=
  ∃ l : List X, ∀ w, f.holds w person → ∃ y ∈ l, part y ∧ m w y

/-- Combining omissions must leave a possible state of the same
person. Only tokens of that individual are compared. -/
def Reduce (f : Frame X A W) (m : W → X → Prop) (person : X) (part : X → Prop) :=
  ∀ u v, f.holds u person → f.holds v person →
    ∃ w, f.holds w person ∧ ∀ y, part y → m w y → m u y ∧ m v y

/-- Only one possible state has to admit a finite inventory.
None of its members is designated as the basis of the mind. -/
def FiniteState (f : Frame X A W) (m : W → X → Prop) (person : X) (part : X → Prop) :=
  ∃ v, f.holds v person ∧ ∃ l : List X, ∀ y, part y → m v y → y ∈ l

theorem coverOfState (thinks : Thinking f m person part)
    (small : FiniteState f m person part)
    (reduce : Reduce f m person part) : Cover f m person part := by
  obtain ⟨v,hv,l,all⟩ := small
  refine ⟨l,fun u hu => ?_⟩
  obtain ⟨w,hw,both⟩ := reduce v u hv hu
  obtain ⟨y,part,hit⟩ := (thinks w).mp hw
  exact ⟨y,all y part (both _ part hit).1,part,(both _ part hit).2⟩

def Essential (f : Frame X A W) (m : W → X → Prop) (person : X) (part : X → Prop) (y : X) :=
  part y ∧ ∀ w, m w y ↔ f.holds w person

theorem together (live : f.holds now person) (reduce : Reduce f m person part)
    (l : List X) (optional : ∀ y ∈ l, part y → ∃ v, f.holds v person ∧ ¬ m v y) :
    ∃ v, f.holds v person ∧ ∀ y ∈ l, part y → ¬ m v y := by
  induction l with
  | nil => exact ⟨now,live,by simp⟩
  | cons y l ih =>
    obtain ⟨u,hu,except⟩ := ih (fun z hz => optional z (List.mem_cons_of_mem _ hz))
    by_cases yes : part y
    · obtain ⟨v,hv,gone⟩ := optional y (by simp) yes
      obtain ⟨w,hw,sub⟩ := reduce u v hu hv
      refine ⟨w,hw,fun z mem act has => ?_⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact gone (sub _ act has).2
      exact except z tail act (sub _ act has).1
    refine ⟨u,hu,fun z mem act => ?_⟩
    exact except z ((List.mem_cons.mp mem).resolve_left (fun eq => yes (eq ▸ act))) act

/-- Under reduction the finite cover is exactly the remaining cost
of an essential act. No idea or priority relation occurs here. -/
theorem coverIff (live : f.holds now person) (thinks : Thinking f m person part)
    (reduce : Reduce f m person part) :
    Cover f m person part ↔ ∃ y, Essential f m person part y := by
  constructor
  · rintro ⟨l,all⟩
    apply Classical.byContradiction
    intro none
    have miss (y) (_ : y ∈ l) (act : part y) : ∃ v, f.holds v person ∧ ¬ m v y := by
      apply Classical.byContradiction
      intro no
      exact none ⟨y,act,fun v => ⟨fun here => (thinks v).mpr ⟨y,act,here⟩,
        fun here => Classical.byContradiction fun bad => no ⟨v,here,bad⟩⟩⟩
    obtain ⟨v,hv,empty⟩ := together live reduce l miss
    obtain ⟨y,mem,act,here⟩ := all v hv
    exact empty y mem act here
  rintro ⟨y,act,each⟩
  exact ⟨[y],fun v here => ⟨y,by simp,act,(each v).mpr here⟩⟩

theorem idea (thinks : Thinking f m person part) (dep : Dependence i m part)
    {y} (base : Essential f m person part y) : i.idea (i.object y) = y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,act,_,v,yes,gone⟩ := dep y base.1 no
  exact gone ((base.2 v).mpr ((thinks v).mpr ⟨_,act,yes⟩))

/-- The exact cost of identifying a unique constituent is that two
distinct ideas cannot both persist through every state of the person. -/
def Distinguish (i : Ideas f) (m : W → X → Prop) (person : X) (part : X → Prop) :=
  ∀ x y, part (i.idea x) → part (i.idea y) → x ≠ y →
    ∃ v, f.holds v person ∧ ¬ (m v (i.idea x) ∧ m v (i.idea y))

theorem uniqueIff (thinks : Thinking f m person part) (dep : Dependence i m part) :
    Distinguish i m person part ↔
      ∀ y z, Essential f m person part y → Essential f m person part z → y = z := by
  constructor
  · intro distinguish y z one two
    have a := idea thinks dep one
    have b := idea thinks dep two
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,live,no⟩ := distinguish _ _ (a.symm ▸ one.1) (b.symm ▸ two.1)
      (fun eq => ne (a.symm.trans ((congrArg i.idea eq).trans b)))
    exact no ⟨a.symm ▸ (one.2 v).mpr live,b.symm ▸ (two.2 v).mpr live⟩
  intro single x y hx hy ne
  apply Classical.byContradiction
  intro none
  have both (v) (here : f.holds v person) :=
    Classical.byContradiction fun no => none ⟨v,here,no⟩
  have eq := single _ _ ⟨hx,fun v => ⟨fun yes => (thinks v).mpr ⟨_,hx,yes⟩,
    fun here => (both v here).1⟩⟩ ⟨hy,fun v => ⟨fun yes => (thinks v).mpr ⟨_,hy,yes⟩,
    fun here => (both v here).2⟩⟩
  exact ne (by simpa only [i.faithful] using congrArg i.object eq)

/-- First among the acts exercised now, ordered by dependence across states. -/
def Initial (m : W → X → Prop) (part : X → Prop) (now : W) (y : X) :=
  (part y ∧ m now y) ∧ ∀ z, (part z ∧ m now z) → y = z ∨ Prior m y z

theorem agrees (a : Activity i) (active : ∀ z, a.act z ↔ part z ∧ m now z)
    (order : ∀ y z, a.before y z ↔ Prior m y z) (y : X) :
    First a y ↔ Initial m part now y := by
  simp only [First, Initial, active, order]

theorem priorAsymm (y z : X) (p : Prior m y z) : ¬ Prior m z y := by
  obtain ⟨_,w,yes,no⟩ := p
  exact fun rev => no (rev.1 w yes)

theorem first (live : f.holds now person) (thinks : Thinking f m person part)
    (dep : Dependence i m part)
    (cover : Cover f m person part) (reduce : Reduce f m person part)
    (sep : Distinguish i m person part) :
    ∃ x, Essential f m person part (i.idea x) ∧
      ∀ z, Initial m part now z ↔ z = i.idea x := by
  obtain ⟨y,base⟩ := (coverIff live thinks reduce).mp cover
  have hit : Initial m part now y := by
    refine ⟨⟨base.1,(base.2 now).mpr live⟩,?_⟩
    rintro z ⟨belongs,_⟩
    by_cases eq : y = z
    · exact .inl eq
    refine .inr ⟨fun v yes => (base.2 v).mpr ((thinks v).mpr ⟨_,belongs,yes⟩),?_⟩
    apply Classical.byContradiction
    intro none
    exact eq ((uniqueIff thinks dep).mp sep y z base ⟨belongs,fun v =>
      ⟨fun yes => (thinks v).mpr ⟨_,belongs,yes⟩,fun here =>
        Classical.byContradiction fun no => none ⟨v,(base.2 v).mpr here,no⟩⟩⟩)
  refine ⟨i.object y,?_⟩
  rw [idea thinks dep base]
  refine ⟨base,fun z => ⟨fun other => ?_,fun eq => eq.symm ▸ hit⟩⟩
  exact (other.2 _ hit.1).resolve_right fun before =>
    (hit.2 _ other.1).elim (fun eq => by rw [eq] at before
                                         exact priorAsymm _ _ before before)
      (priorAsymm _ _ before)

/-- Only the objects of this person's ideas must be registered.
For these ideas, a dated entry suffices for exercise. A gap in the
object's dates will give the converse by II.8. -/
structure Clock (i : Ideas f) (q : Scope f T) (part : X → Prop) where
  dates : Dating i q
  time : W → T
  objects : ∀ x, part (i.idea x) → ∀ w, q.present x w (time w) ↔ f.holds w x
  entries : ∀ x, part (i.idea x) → ∀ w,
    dates.dated (i.idea x) w (time w) → q.present (i.idea x) w (time w)
  sources : ∀ g, Substance f g → ∀ w, q.present g w (time w)

def Clock.occurs (c : Clock i q part) (w : W) (y : X) := q.present y w (c.time w)

theorem Clock.presence (c : Clock i q part) (away : ∃ w, ¬ f.holds w person)
    {x : X} (base : Essential f c.occurs person part (i.idea x)) :
    Apart q x ∧ Constitutes f x person := by
  obtain ⟨w,gone⟩ := away
  have missing : Apart q x := ⟨w,c.time w,fun yes => gone ((base.2 w).mp
    (c.entries x base.1 w (c.dates.complete x w _ yes))),fun g sub => c.sources g sub w⟩
  exact ⟨missing,fun v => (c.objects x base.1 v).symm.trans
    ((SecondOrder.sameDate c.dates missing.limited v _).trans (base.2 v))⟩

/-- The identification of an actual object and of both modes does
not yet require an independently recorded limit in kind. -/
theorem identified (h : Ground f) (p : Production f) (clock : Clock i q part)
    (live : f.holds now person) (away : ∃ w, ¬ f.holds w person)
    (thinks : Thinking f clock.occurs person part)
    (mental : ∀ y, part y → p.express y i.thought)
    (dep : Dependence i clock.occurs part)
    (small : FiniteState f clock.occurs person part)
    (reduce : Reduce f clock.occurs person part)
    (sep : Distinguish i clock.occurs person part) :
    ∃ g x, Root f g ∧ Essential f clock.occurs person part (i.idea x) ∧
      (∀ z, Initial clock.occurs part now z ↔ z = i.idea x) ∧
      ModeOf f (i.idea x) g ∧ p.express (i.idea x) i.thought ∧ Included p i g x ∧
      f.holds now x ∧ ModeOf f x g ∧ ModeWithGap q x := by
  obtain ⟨x,base,initial⟩ := ConstitutiveActs.first live thinks dep
    (coverOfState thinks small reduce) reduce sep
  obtain ⟨apart,same⟩ := clock.presence away base
  obtain ⟨g,r,each⟩ := modifications h p ⟨now,live⟩ away
  obtain ⟨⟨s,rs,inside⟩,mindGap⟩ := apart.next h p clock.dates
  rw [r.1.2 s rs.1.1.1] at inside
  obtain ⟨z,md⟩ := (h.classification _).resolve_left mindGap.limited.1
  exact ⟨g,x,r,base,initial,r.1.2 z md.1 ▸ md,mental _ base.1,inside,(same now).mpr live,
    (each x same).1,apart.limited⟩

/-- A gap rules out any finite sequence of immediate and mediate
consequences of the divine nature. -/
theorem notFromNature (h : Ground f) (laws : DatedLaws q) {x g : X}
    (gap : ¬ Unbounded q x) : ¬ FromNature q g x := by
  intro forced
  obtain ⟨_,_,path⟩ := (traceNature q _ _).mp forced
  exact gap ((deriveConsequence h path).2.2 laws)

def Kind (p : Production f) (x : X) (a : A) := ¬ Substance f x ∧ p.express x a

/-- In every inhabited kind of mode some mode follows from the
attribute alone. The witness may itself be mediated. -/
def Seeds (p : Production f) (q : Scope f T) :=
  ∀ x a, Kind p x a → ∃ y, Kind p y a ∧ FromAttribute q a y

/-- A scope closed under consequences can contain the seed and
omit the object. Recording this separation gives I.D2 limitation. -/
theorem limited (h : Ground f) (p : Production f) (laws : DatedLaws q)
    (record : RecordsLimits q (Kind p)) (seeds : Seeds p q) {x g : X}
    (mode : ModeOf f x g) (gap : ModeWithGap q x) :
    ∃ a, Limited f (Kind p) a x := by
  obtain ⟨a,hit⟩ := p.articulate _ _ mode.1 mode.2.2.1
  have own : Kind p x a := ⟨gap.1,hit⟩
  obtain ⟨y,hy,seed⟩ := seeds _ _ own
  have no : ¬ FromAttribute q a x := fun alone =>
    gap.2 ((deriveConsequence h ((traceAttribute q a x).mp alone)).2.2 laws)
  have diff : y ≠ x := fun eq => no (eq ▸ seed)
  have closed : AdmissibleUnder q a (FromAttribute q a) :=
    ⟨fun _ rule => (I.p21 h q rule).1,fun _ _ edge prior => ((I.p22 h q edge).2 a prior).1⟩
  exact ⟨a,y,diff,own,hy,record a x y diff own hy _ closed seed no⟩

end Ethica.Proofs.II.ConstitutiveActs

namespace Ethica.Proofs.II
open I HumanEssence ConstitutiveActs
variable {X A W T : Type} {f : Frame X A W} {i : Ideas f}
  {person : X} {part : X → Prop} {now : W} {q : Scope f T}

/-- II.11. A token required throughout this person's possible life
is an idea. Its object occurs now and can be absent. Both the idea
and its object are modes of one substance. The proof of limitation
in kind uses the separate I.D2 premises. -/
theorem p11 (h : Ground f) (p : Production f) (clock : Clock i q part)
    (live : f.holds now person) (away : ∃ w, ¬ f.holds w person)
    (thinks : Thinking f clock.occurs person part)
    (mental : ∀ y, part y → p.express y i.thought)
    (dep : Dependence i clock.occurs part)
    (small : FiniteState f clock.occurs person part)
    (reduce : Reduce f clock.occurs person part)
    (sep : Distinguish i clock.occurs person part)
    (laws : DatedLaws q) (record : RecordsLimits q (Kind p)) (seeds : Seeds p q) :
    ∃ g x, Root f g ∧ Essential f clock.occurs person part (i.idea x) ∧
      (∀ z, Initial clock.occurs part now z ↔ z = i.idea x) ∧
      ModeOf f (i.idea x) g ∧ p.express (i.idea x) i.thought ∧ Included p i g x ∧
      f.holds now x ∧ ModeOf f x g ∧ ModeWithGap q x ∧
      ¬ FromNature q g x ∧ ∃ a, Limited f (Kind p) a x := by
  obtain ⟨g,x,r,base,initial,mind,thought,inside,here,mode,gap⟩ :=
    identified h p clock live away thinks mental dep small reduce sep
  exact ⟨g,x,r,base,initial,mind,thought,inside,here,mode,gap,
    notFromNature h laws gap.2,limited h p laws record seeds mode gap⟩

end Ethica.Proofs.II
