import Ethica.Proofs.FiniteAnswers

namespace Ethica.Proofs.I
namespace Conception
variable {X A W H N Act K V : Type} {f : Frame X A W} {c : Constitution f N}
  {m : Mechanism f Act K V} {t : History f H Act} {n : N} {x : X}

def Asked (m : Mechanism f Act K V) (ks : List K) (x y : X) :=
  ∃ k ∈ ks, ∃ j, m.uses (y,j) (x,k)

def table (m : Mechanism f Act K V) (offers : X → Act → Prop) (x : X) (k : K) (v : V) :=
  ∃ a, offers x a ∧ m.test a k = v

/-- A demonstration of the capacity to act. Each finite challenge can appeal to
previously established capacities of consulted causes. The proposed response
can depend on the offered inputs. No history or presence enters this test. -/
inductive Proof (c : Constitution f N) (m : Mechanism f Act K V) (n : N) : X → Prop
  | byInputs {x : X} (enabled : ∀ g, c.essence g = n → m.enabled g x)
      (need : List K → X → Prop)
      (uses : ∀ ks y, need ks y → Asked m ks x y)
      (previous : ∀ ks y, need ks y → Proof c m n y)
      (answers : ∀ g, c.essence g = n → ∀ ks (offers : X → Act → Prop),
        (∀ y, need ks y → ∃ a, offers y a) →
        ∃ a, ∀ k ∈ ks, m.test a k = m.answer g x k (table m offers)) : Proof c m n x

/-- A group each of whose members can be disabled or defeated on
a finite examination even with every outside supplier available.
The offers and examination may vary from one failure to the next. -/
def Obstruction (c : Constitution f N) (m : Mechanism f Act K V) (n : N) (s : X → Prop) :=
  ∀ x, s x → ∃ g, c.essence g = n ∧ (¬ m.enabled g x ∨
    ∃ (ks : List K) (offers : X → Act → Prop),
      (∀ y, Asked m ks x y → ¬ s y → ∃ a, offers y a) ∧
      ¬ ∃ a, ∀ k ∈ ks, m.test a k = m.answer g x k (table m offers))

theorem avoids {s : X → Prop} (dead : Obstruction c m n s) (proof : Proof c m n x) :
    ¬ s x := by
  induction proof with
  | @byInputs x enabled need uses previous answers ih =>
    intro member
    obtain ⟨g,name,reason⟩ := dead x member
    obtain ⟨ks,offers,outside,fail⟩ := reason.resolve_left (fun no => no (enabled g name))
    exact fail (answers g name ks offers fun y req =>
      outside y (uses _ _ req) (ih ks y req))

theorem obstructionIff :
    ¬ Proof c m n x ↔ ∃ s, Obstruction c m n s ∧ s x := by
  refine ⟨fun no => ⟨fun y => ¬ Proof c m n y,?_,no⟩,?_⟩
  · intro z cannot
    apply Classical.byContradiction
    intro none
    apply cannot
    refine .byInputs ?_ (fun ks y => Asked m ks z y ∧ Proof c m n y)
      (fun _ _ need => need.1) (fun _ _ need => need.2) ?_
    · intro g name
      apply Classical.byContradiction
      intro off
      exact none ⟨g,name,.inl off⟩
    · intro g name ks offers supplied
      apply Classical.byContradiction
      intro fail
      exact none ⟨g,name,.inr ⟨ks,offers,fun y use prev =>
        supplied y ⟨use,Classical.byContradiction prev⟩,fail⟩⟩
  · rintro ⟨_,dead,inside⟩ yes
    exact avoids dead yes inside

/-- A stronger, familiar way to discharge the finite test. An arbitrary
answer on each single question suffices if answers can be recombined.
There is then no need to appeal to a prior supplier. -/
theorem separate (start : Act) (edit : Recombine m.test)
    (can : ∀ g, c.essence g = n → Conceivable m g x) : Proof c m n x := by
  refine .byInputs (fun g name => (can g name).1) (fun _ _ => False)
    (fun _ _ => False.elim) (fun _ _ => False.elim) ?_
  intro g name ks offers _
  exact fitList start edit (answers := fun k => m.answer g x k (table m offers))
    (fun k => (can g name).2 k _) ks

/-- A rival reading takes any effect reached through divine power
to be conceivable in that power. Even insisting on a finite causal
trace makes the unrestricted claim equivalent to necessitating
every object, including every mode. -/
theorem collapse (h : Ground f) (p : Production f) (c : Constitution f N)
    (unique : Individuates c) :
    (∀ n, CausalPower.Universal c n → ∀ y, CausalPower.Trace c n y → Necessary f y) ↔
      ∀ y, Necessary f y := by
  obtain ⟨g,_,_,_,identity⟩ := p34 h p
  have power := (identity c unique _).mpr rfl
  exact ⟨fun all y => all _ power y (CausalPower.traceIff.mp power y),fun all _ _ y _ => all y⟩

/-- Only the forward force of a determining cause is used. An act
with all the prescribed answers must occur when enabled. -/
def Enacts (t : History f H Act) (m : Mechanism f Act K V) :=
  ∀ i y a, m.enabled (t.source i) y → Fits t m i y a → t.acts i y a

theorem enacts (rule : Governed t m) : Enacts t m :=
  fun i y a on fit => (rule i y a).mpr ⟨on,fit⟩

/-- Trace a failure through actual consultations, including the
zero-step case where the subject itself cannot answer all the tests. -/
inductive Upstream (m : Mechanism f Act K V) (x : X) : X → Prop
  | here : Upstream m x x
  | step {y z k j} : Upstream m x y → m.uses (z,j) (y,k) → Upstream m x z

theorem causal {y : X} (path : Upstream m x y) :
    y = x ∨ PartII.Path f.cause y x := by
  induction path with
  | here => exact .inl rfl
  | step _ link ih =>
    have edge := m.causal _ _ link
    rcases ih with rfl | earlier
    · exact .inr (.edge edge)
    · exact .inr (.step edge earlier)

def demand (t : History f H Act) (m : Mechanism f Act K V) (i : H) (y : X) (k : K) :=
  m.answer (t.source i) y k (Readout t m i)

/-- No closure of arbitrary answer tables is required. It suffices
to assemble finite answers at this exercise and its suppliers. -/
theorem realize (law : Enacts t m) (proof : Proof c m n x) (i : H)
    (name : c.essence (t.source i) = n)
    (join : ∀ y, Upstream m x y → m.enabled (t.source i) y →
      FiniteFit m.test (demand t m i y) → ∃ a, m.test a = demand t m i y) :
    ∃ a, t.acts i x a := by
  suffices ∀ y, Proof c m n y → Upstream m x y → ∃ a, t.acts i y a from this x proof .here
  intro y why
  induction why with
  | @byInputs z enabled need uses previous answers ih =>
    intro path
    have on := enabled _ name
    have fit : FiniteFit m.test (demand t m i z) := by
      intro ks
      apply answers _ name ks (t.acts i)
      intro b req
      obtain ⟨k,_,j,edge⟩ := uses ks b req
      exact ih ks b req (.step path edge)
    obtain ⟨a,yes⟩ := join z path on fit
    exact ⟨a,law i z a on (fun k => congrFun yes k)⟩

/-- If the exercise fails, locate an enabled, causally relevant
demand passing every finite test that no single act can meet. -/
theorem failure (law : Enacts t m) (proof : Proof c m n x) (i : H)
    (name : c.essence (t.source i) = n) (silent : ¬ ∃ a, t.acts i x a) :
    ∃ y, (y = x ∨ PartII.Path f.cause y x) ∧ m.enabled (t.source i) y ∧
      FiniteFit m.test (demand t m i y) ∧ ¬ ∃ a, m.test a = demand t m i y := by
  apply Classical.byContradiction
  intro none
  apply silent
  apply realize law proof i name
  intro y path on fit
  exact Classical.byContradiction fun no => none ⟨y,causal path,on,fit,no⟩

end Conception

open Conception

variable {X A W H N Act K V : Type} {f : Frame X A W}
  {m : Mechanism f Act K V} {t : History f H Act} {n : N} {x : X}

/-- I.35. Interpret conceiving a thing in divine power as exhibiting
a productive explanation under that nature. The history index need
not coincide with the worlds of the frame. -/
theorem p35 (h : Ground f) (p : Production f) (c : Constitution f N)
    (unique : Individuates c) (power : CausalPower.Universal c n)
    (proof : Proof c m n x) (law : Enacts t m) (closed : ClosedAnswers m.test)
    (world : H → W) (cover : Function.Surjective world)
    (manifest : ∀ i y a, t.acts i y a → f.holds (world i) y) :
    Necessary f x ∧ ∀ i, ∃ a, t.acts i x a := by
  obtain ⟨g,r,_,_,identity⟩ := p34 h p
  have each (i : H) : ∃ a, t.acts i x a := by
    apply realize law proof i
    · rw [r.1.2 _ (t.divine i).1]
      exact ((identity c unique n).mp power).symm
    · exact fun y _ _ => closed _
  refine ⟨?_,each⟩
  intro w
  obtain ⟨i,rfl⟩ := cover w
  exact (each i).elim (manifest i x)

namespace Conception

/-- Fix the frame, constitution and tests. Ask whether every mechanism
with these tests gives the existence conclusion for all sound records,
even restricting to records that satisfy both directions of the rule. -/
def Guarantee (c : Constitution f N) (test : Act → K → V) :=
  ∀ (m : Mechanism f Act K V) (t : History f W Act), m.test = test →
    Governed t m → (∀ w y a, t.acts w y a → f.holds w y) →
    ∀ n x, CausalPower.Universal c n → Proof c m n x → Necessary f x

/-- If one mode can be absent, even that restricted guarantee costs
full closure. For a missing limit of finite answers, enable only
the mode in question and ask it for those answers with no inputs. -/
theorem guaranteeIff (h : Ground f) (p : Production f) (c : Constitution f N)
    (unique : Individuates c) (test : Act → K → V) :
    Guarantee c test ↔ ClosedAnswers test ∨ ∀ y, Necessary f y := by
  constructor
  · intro guarantee
    apply Classical.or_iff_not_imp_right.mpr
    intro gap
    intro answers fits
    apply Classical.byContradiction
    intro miss
    obtain ⟨g,r,_,_,identity⟩ := p34 h p
    obtain ⟨w,_⟩ := h.existing
    apply gap
    intro y
    let request : Mechanism f Act K V := {
      test := test
      enabled := fun _ z => z = y
      uses := fun _ _ => False
      causal := fun _ _ edge => edge.elim
      answer := fun _ _ k _ => answers k
      localAnswer := fun _ _ _ _ _ _ => rfl }
    let silent : History f W Act := {
      initial := w
      source := fun _ => g
      divine := fun _ => r.1.1
      acts := fun _ _ _ => False
      present := fun _ _ => False
      event := fun z _ => z
      precedes := fun _ _ _ => False }
    have rule : Governed silent request :=
      fun _ _ a => ⟨False.elim,fun given => miss ⟨a,funext given.2⟩⟩
    apply guarantee request silent rfl rule (fun _ _ _ => False.elim)
      (c.essence g) y ((identity c unique _).mpr rfl)
    exact .byInputs (fun _ _ => rfl) (fun _ _ => False)
      (fun _ _ => False.elim) (fun _ _ => False.elim) (fun _ _ ks _ _ => fits ks)
  · rintro (closed | always) m t same rule sound n y power proof
    · rw [← same] at closed
      exact (p35 h p c unique power proof (enacts rule) closed id
        (fun w => ⟨w,rfl⟩) sound).1
    · exact always y

end Conception
end Ethica.Proofs.I
