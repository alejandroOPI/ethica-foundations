import Ethica.Proofs.CausalPower

namespace Ethica.Proofs.I

variable {X A W H Act K V : Type} {f : Frame X A W}

def PowersOf (p : Production f) (g : X) (a : A) :=
  ∀ x, p.express x a → f.cause g x

/-- Complete a profile by admitting every attribute whose entire
range is accounted for already. This construction only uses effects. -/
def completeProfile (expr : X → A → Prop) (s : A → Prop) (a : A) :=
  ∀ x, expr x a → Effects expr s x

def Saturated (expr : X → A → Prop) (s : A → Prop) :=
  ∀ a, completeProfile expr s a → s a

theorem completion (expr : X → A → Prop) (s : A → Prop) :
    Effects expr (completeProfile expr s) = Effects expr s ∧
    Saturated expr (completeProfile expr s) ∧
    ∀ u, Effects expr u = Effects expr s → ∀ a, u a → completeProfile expr s a := by
  have eq : Effects expr (completeProfile expr s) = Effects expr s := by
    funext x
    apply propext
    exact ⟨fun ⟨_,covers,hit⟩ => covers x hit,
      fun ⟨a,yes,hit⟩ => ⟨a,fun _ output => ⟨a,yes,output⟩,hit⟩⟩
  refine ⟨eq,?_,?_⟩
  · intro a all x hit
    exact Eq.mp (congrFun eq x) (all x hit)
  · intro u same a own x hit
    exact Eq.mp (congrFun same x) ⟨a,own,hit⟩

theorem saturatedIff (expr : X → A → Prop) :
    (∀ s, Saturated expr s) ↔ Distinctive expr := by
  rw [← recoverProfile]
  constructor
  · intro all u v same
    funext a
    exact propext ⟨fun hu => all v a ((completion expr v).2.2 u same a hu),
      fun hv => all u a ((completion expr u).2.2 v same.symm a hv)⟩
  · intro recover s
    have eq := recover (completion expr s).1
    exact fun a covered => Eq.mp (congrFun eq a) covered

/-- The part shared by both arguments. This calculation makes
no use of the identity of existence with essence. -/
theorem rangeOfPower (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ Power f g = Follows p g ∧ PowersOf p g = f.has g := by
  obtain ⟨g,r,same⟩ := causalProfile h p
  have total : ∀ a, PowersOf p g a := fun a x =>
    p.efficacy g x a r.1.1.1 (r.1.1.2.1 a)
  exact ⟨g,r,same,funext fun a => propext ⟨fun _ => r.1.1.2.1 a,fun _ => total a⟩⟩

/-- I.34. The formal range, the attributes and the identity of
the nature through which everything is produced are separate claims.
Only the last needs I.20 and the causal reading of "through". -/
theorem p34 (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ Power f g = Follows p g ∧ PowersOf p g = f.has g ∧
      ∀ {N : Type} (c : Constitution f N), Individuates c → ∀ n,
        CausalPower.Universal c n ↔ n = c.essence g := by
  obtain ⟨g,r,same,attrs⟩ := rangeOfPower h p
  refine ⟨g,r,same,attrs,?_⟩
  intro N c unique n
  obtain ⟨s,rs,causes⟩ := (p16Cor h p.express p.articulate).mp p.efficacy
  obtain ⟨t,rt,identity⟩ := p20 h c unique
  rw [r.1.2 s rs.1.1.1] at causes
  rw [r.1.2 t rt.1.1.1] at identity
  rw [identity]
  exact CausalPower.actual h.cognition r.1.1.1 causes c n

/-- The same nature in I.34 and the determination of a particular
action in I.26. The positive supplier premise remains necessary here.
All actual bearers of the rule are taken in the very same frame. -/
theorem CausalPower.exercise {N : Type} {t : History f H Act} {m : Mechanism f Act K V}
    (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (law : Governed t m) (positive : ∀ w x a, t.acts w x a → Determination.Supplied t m w x) :
    ∃ g, Root f g ∧ ∀ n w x a,
      (CausalPower.Universal d.constitution n ∧ t.acts w x a ↔
        n = d.constitution.essence g ∧ Determination.Directs t m d.makes w g x a) := by
  obtain ⟨g,r,_,_,identity⟩ := p34 h p
  obtain ⟨s,rs,acts⟩ := p26 h p d law positive
  rw [r.1.2 s rs.1.1.1] at acts
  exact ⟨g,r,fun n w x a => and_congr (identity _ d.unique n) (acts w x a).1⟩

/-- The separate attempt to identify an independently named power
solely from the range of its effects. -/
theorem profilePower (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ Power f g = Follows p g ∧ PowersOf p g = f.has g ∧
      ∀ {N : Type} (c : Constitution f N), Individuates c → ∀ n,
        Effects p.express (c.components n) = Power f g →
        (n = c.essence g ↔ Saturated p.express (c.components n)) ∧
        c.essence g = c.existence g := by
  obtain ⟨g,r,same,attrs⟩ := rangeOfPower h p
  refine ⟨g,r,same,attrs,?_⟩
  have total : ∀ a, PowersOf p g a := fun a => Eq.mpr (congrFun attrs a) (r.1.1.2.1 a)
  intro N c unique n gives
  obtain ⟨s,rs,identity⟩ := p20 h c unique
  rw [r.1.2 s rs.1.1.1] at identity
  refine ⟨⟨?_,?_⟩,identity⟩
  · intro eq
    rw [eq,c.d4 g r.1.1.1]
    exact fun a _ => r.1.1.2.1 a
  · intro saturated
    apply unique
    rw [c.d4 g r.1.1.1]
    exact funext fun a => propext ⟨fun _ => r.1.1.2.1 a,
      fun _ => saturated a fun x hit => Eq.mpr (congrFun gives x) (total a x hit)⟩

theorem privatePower {N : Type} (h : Ground f) (p : Production f) (c : Constitution f N)
    (separates : Distinctive p.express) (unique : Individuates c) (power : X → N)
    (productive : ∀ g, Divine f g → Effects p.express (c.components (power g)) = Power f g) :
    ∃ g, Root f g ∧ power g = c.essence g ∧ c.essence g = c.existence g := by
  obtain ⟨g,r,_,_,identify⟩ := profilePower h p
  obtain ⟨iff,eq⟩ := identify c unique _ (productive g r.1.1)
  exact ⟨g,r,iff.mpr ((saturatedIff _).mpr separates _),eq⟩

variable {t : History f H Act} {m : Mechanism f Act K V}

/-- Each answer is possible in isolation. A joint act is not
part of this definition. -/
def Conceivable (m : Mechanism f Act K V) (g x : X) :=
  m.enabled g x ∧ ∀ k u, ∃ a, m.test a k = m.answer g x k u

def Acting (t : History f H Act) (w : H) (x : X) :=
  t.present w x ∧ ∃ a, t.acts w x a

/-- Joint realization is required only at recorded inputs. This
allows mechanisms whose tests fail to distinguish actions. -/
structure ExerciseLaw (t : History f H Act) (m : Mechanism f Act K V) : Prop where
  rule : Governed t m
  joint : ∀ w x, m.enabled (t.source w) x →
    (∀ k, ∃ a, m.test a k = m.answer (t.source w) x k (Readout t m w)) →
    ∃ a, Fits t m w x a
  present : ∀ w x, (∃ a, t.acts w x a) → t.present w x

theorem Order.exerciseLaw (o : Order f H Act) : ExerciseLaw o.history o.mechanism where
  rule w x a := (o.rule w x a).trans
    ⟨fun ⟨en,eq⟩ => ⟨en,fun _ => eq⟩,fun ⟨en,fit⟩ => ⟨en,fit ()⟩⟩
  joint w x _ _ := ⟨o.law (o.source w) x,fun _ => rfl⟩
  present _ _ yes := yes

theorem Operation.exercise {p : Production f} (op : Operation p t m) : ExerciseLaw t m :=
  ⟨op.law,fun w x en _ => op.represent _ x en (Readout t m w),op.manifest⟩

theorem Operation.possible {p : Production f} (op : Operation p t m)
    {g x : X} (expressed : Follows p g x) : Conceivable m g x := by
  have en := op.realizes g x expressed
  refine ⟨en,fun k u => ?_⟩
  obtain ⟨a,fit⟩ := op.represent g x en u
  exact ⟨a,fit k⟩

/-- The gap between expression and ability to act concerns which
expressions are enabled and which individual answers are possible. -/
def Available (p : Production f) (m : Mechanism f Act K V) (g : X) :=
  ∀ x, Follows p g x → Conceivable m g x

theorem fromAbility (law : ExerciseLaw t m) {g : X} (r : Root f g)
    (x : X) (able : Conceivable m g x) (w : H) : Acting t w x := by
  rw [← r.1.2 _ (t.divine w).1] at able
  obtain ⟨a,fit⟩ := law.joint w x able.1 (fun k => able.2 k (Readout t m w))
  have acts := (law.rule w x a).mpr ⟨able.1,fit⟩
  exact ⟨law.present w x ⟨a,acts⟩,a,acts⟩

/-- I.35 restricted to a record of histories. Their presence
relation need not represent existence in every world of the frame. -/
theorem exerciseInHistories (h : Ground f) (p : Production f) (law : ExerciseLaw t m) :
    ∃ g, Root f g ∧ (∀ x, Conceivable m g x → ∀ w, Acting t w x) ∧
      (Available p m g → ∀ x, Power f g x → ∀ w, Acting t w x) := by
  obtain ⟨g,r,identity,_⟩ := p34 h p
  exact ⟨g,r,fromAbility law r,fun ready x power =>
    fromAbility law r x (ready x (Eq.mp (congrFun identity x) power))⟩

/-- Even observations of every history may leave some combinations
of inputs untested. This weaker capacity asks only about those seen. -/
def Tested (t : History f H Act) (m : Mechanism f Act K V) (g x : X) :=
  m.enabled g x ∧ ∀ w k, ∃ a, m.test a k = m.answer g x k (Readout t m w)

theorem testedIff (law : ExerciseLaw t m) {g : X} (r : Root f g) (x : X) :
    Tested t m g x ↔ ∀ w, Acting t w x := by
  constructor
  · rintro ⟨enabled,answers⟩ w
    have en : m.enabled (t.source w) x := by rw [r.1.2 _ (t.divine w).1]; exact enabled
    have localAnswers := answers w
    rw [← r.1.2 _ (t.divine w).1] at localAnswers
    obtain ⟨a,fit⟩ := law.joint w x en localAnswers
    have existsAct : ∃ b, t.acts w x b := ⟨a,(law.rule w x _).mpr ⟨en,fit⟩⟩
    exact ⟨law.present _ _ existsAct,existsAct⟩
  · intro actual
    obtain ⟨a,now⟩ := (actual t.initial).2
    have en := ((law.rule _ _ _).mp now).1
    rw [r.1.2 _ (t.divine t.initial).1] at en
    refine ⟨en,fun w k => ?_⟩
    obtain ⟨b,acts⟩ := (actual w).2
    rw [← r.1.2 _ (t.divine w).1]
    exact ⟨b,((law.rule _ _ _).mp acts).2 k⟩

/-- For the earlier functional reading the law supplies an act
at every enabled input. Availability at the divine source costs
exactly the universal exercise of each formal power. -/
theorem availabilityIff (h : Ground f) (p : Production f) (o : Order f H Act) :
    ∃ g, Root f g ∧ (Available p o.mechanism g ↔
      ∀ x, Power f g x → ∀ w, Acting o.history w x) := by
  obtain ⟨g,r,_,all⟩ := exerciseInHistories h p o.exerciseLaw
  obtain ⟨s,rs,agreement,_⟩ := p34 h p
  rw [r.1.2 s rs.1.1.1] at agreement
  refine ⟨g,r,⟨all,?_⟩⟩
  intro live x hit
  have power := Eq.mpr (congrFun agreement x) hit
  have tested := (testedIff o.exerciseLaw r x).mpr (live x power)
  exact ⟨tested.1,fun _ _ => ⟨o.law g x,rfl⟩⟩

/-- Switch on a group of contributions and ask a family of questions
about each output. Neither inputs nor answers need be lawful histories. -/
abbrev Probe (X TestIndex : Type) := (X → Prop) → X → TestIndex → Prop

def LocalProbe (f : Frame X A W) (q : Probe X K) :=
  ∀ (u v : X → Prop) y, (∀ x, f.cause x y → (u x ↔ v x)) → ∀ k, q u y k ↔ q v y k

def Displays (p : Production f) (u : X → Prop) (a : A) :=
  ∃ x, u x ∧ p.express x a

/-- Recover only the attributes expressed by the contributors.
Two groups may be indistinguishable without having the same members. -/
def ReadsPower (p : Production f) (domain : X → Prop) (q : Probe X K) :=
  ∀ g, Root f g → ∀ (u v : X → Prop), (∀ x, u x → domain x) → (∀ x, v x → domain x) →
    (∀ y k, q u y k ↔ q v y k) → ∀ a, PowersOf p g a → (Displays p u a ↔ Displays p v a)

def DifferentOutput (q : Probe X K) (x y : X) :=
  ∃ k, ¬ (q (· = x) y k ↔ q (fun _ => False) y k)

theorem producer {q : Probe X K} (locality : LocalProbe f q)
    {x y : X} (diff : DifferentOutput q x y) : f.cause x y := by
  obtain ⟨k,no⟩ := diff
  apply Classical.byContradiction
  intro idle
  exact no (locality (· = x) (fun _ => False) y (fun z cause =>
    ⟨fun eq => idle (eq ▸ cause),False.elim⟩) k)

/-- I.25 corollary as in I.16, followed by I.34. The input that
consists of x alone expresses some attribute of divine power.
Silence under every output test would equate it with no input. -/
theorem probeEffect (h : Ground f) (p : Production f) {domain : X → Prop} {q : Probe X K}
    (locality : LocalProbe f q) (readable : ReadsPower p domain q) :
    ∀ x, domain x → ∃ y, DifferentOutput q x y ∧ f.cause x y ∧ f.needs y x := by
  obtain ⟨g,r,_,attrs,_⟩ := p34 h p
  obtain ⟨s,rs,_,range,_⟩ := p16 h p.express
  rw [r.1.2 s rs.1.1.1] at range
  intro x here
  obtain ⟨a,has,express⟩ := range.mp p.articulate x
  have someOutput : ∃ y, DifferentOutput q x y := by
    apply Classical.byContradiction
    intro none
    have empty := readable g r (· = x) (fun _ => False)
      (fun z eq => eq.symm ▸ here) (fun _ => False.elim)
      (fun y k => Classical.byContradiction fun no => none ⟨y,k,no⟩)
      a (Eq.mpr (congrFun attrs a) has)
    obtain ⟨_,bad,_⟩ := empty.mp ⟨x,rfl,express⟩
    exact bad
  obtain ⟨y,diff⟩ := someOutput
  have cause := producer locality diff
  exact ⟨y,diff,cause,h.cognition x y cause⟩

theorem existingEffect (h : Ground f) (p : Production f) {q : Probe X K}
    (locality : LocalProbe f q) (readable : ReadsPower p (fun x => ∃ w, f.holds w x) q)
    {w : W} {x : X} (here : f.holds w x) : ∃ y, f.cause x y := by
  obtain ⟨y,_,cause,_⟩ := probeEffect h p locality readable x ⟨w,here⟩
  exact ⟨y,cause⟩

def ObservedPower (p : Production f) (domain : X → Prop) :=
  ∃ q : Probe X X, LocalProbe f q ∧ ReadsPower p domain q

/-- Existence of an unspecified family of tests costs exactly as
much as productivity. The reverse construction consults cause
itself and cannot supply an independent explanation. -/
theorem probeCost (h : Ground f) (p : Production f) (domain : X → Prop) :
    ObservedPower p domain ↔ ∀ x, domain x → ∃ y, f.cause x y := by
  constructor
  · rintro ⟨q,locality,readable⟩ x here
    obtain ⟨y,_,cause,_⟩ := probeEffect h p locality readable x here
    exact ⟨y,cause⟩
  · intro productive
    let q : Probe X X := fun u y x => u x ∧ f.cause x y
    refine ⟨q,?_,?_⟩
    · intro u v y same k
      exact ⟨fun ⟨yes,link⟩ => ⟨(same k link).mp yes,link⟩,
        fun ⟨yes,link⟩ => ⟨(same k link).mpr yes,link⟩⟩
    · intro _ _ u v left right agree a _
      constructor
      · rintro ⟨x,yes,hit⟩
        obtain ⟨y,link⟩ := productive x (left x yes)
        exact ⟨x,((agree y x).mp ⟨yes,link⟩).1,hit⟩
      · rintro ⟨x,yes,hit⟩
        obtain ⟨y,link⟩ := productive x (right x yes)
        exact ⟨x,((agree y x).mpr ⟨yes,link⟩).1,hit⟩

/-- A specific probe from the event model. It consults the act
record and the event map, independently of the causal relation. -/
def eventProbe (t : History f H Act) : Probe X X :=
  fun u y x => u x ∧ ∃ w a, t.acts w x a ∧ t.event x a = y

theorem eventLocalIff (t : History f H Act) :
    LocalProbe f (eventProbe t) ↔ ∀ w x a, t.acts w x a → f.cause x (t.event x a) := by
  constructor
  · intro locality w x a act
    apply producer locality
    exact ⟨x,fun iff => (iff.mp ⟨rfl,w,a,act,rfl⟩).1⟩
  · intro effective u v y same k
    have link : (∃ w a, t.acts w k a ∧ t.event k a = y) → f.cause k y := by
      rintro ⟨w,a,act,rfl⟩
      exact effective w k a act
    exact ⟨fun ⟨hit,ev⟩ => ⟨(same k (link ev)).mp hit,ev⟩,
      fun ⟨hit,ev⟩ => ⟨(same k (link ev)).mpr hit,ev⟩⟩

theorem eventReading (h : Ground f) (p : Production f) (law : ExerciseLaw t m)
    (enabled : ∀ g, Root f g → Available p m g) :
    ReadsPower p (fun _ => True) (eventProbe t) := by
  obtain ⟨g,r,_,real⟩ := exerciseInHistories h p law
  obtain ⟨s,rs,all⟩ := p18 h p
  rw [r.1.2 s rs.1.1.1] at all
  intro _ _ u v _ _ agree a _
  have same (x) : u x ↔ v x := by
    obtain ⟨act,yes⟩ := (real (enabled g r) x (all x).1 t.initial).2
    have ev : ∃ w b, t.acts w x b ∧ t.event x b = t.event x act :=
      ⟨t.initial,act,yes,rfl⟩
    exact ⟨fun hit => ((agree _ x).mp ⟨hit,ev⟩).1,fun hit => ((agree _ x).mpr ⟨hit,ev⟩).1⟩
  exact ⟨fun ⟨x,hit,expr⟩ => ⟨x,(same x).mp hit,expr⟩,
    fun ⟨x,hit,expr⟩ => ⟨x,(same x).mpr hit,expr⟩⟩

theorem fromEvents (h : Ground f) (p : Production f) {o : Order f H Act} (real : Realizes p o)
    (effective : ∀ w x a, o.acts w x a → f.cause x (o.event x a)) :
    ObservedPower p (fun _ => True) := by
  have op := Order.operation real
  exact ⟨eventProbe o.history,(eventLocalIff _).mpr effective,
    eventReading h p op.exercise (fun _ _ _ follows => op.possible follows)⟩

end Ethica.Proofs.I
