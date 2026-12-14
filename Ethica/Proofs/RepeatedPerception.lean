import Ethica.Proofs.BodilyPresence

namespace Ethica.Proofs.II.RepeatedPerception
open I PartII Form ConstitutiveActs ConstituentBody InTheObject
  PerceptualRange BodilyPresence III.EssentialInputs AnswerParts
variable {X A W T Act K D B : Type} {f : Frame X A W}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body e y : X} {now w : W} {clock : Clock i q part}

/-- The same relation to the represented object holds at each step
from body to mind and from mind to idea of mind. Dates coincide,
even at a gap. Distinct mental names express one individual. -/
theorem united (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body) (ext : i.aspect body = i.extension) (n : Nat) :
    Represents i (level i body (n+1)) (level i body n) ∧
    (∀ v, clock.occurs v (level i body (n+1)) ↔ clock.occurs v (level i body n)) ∧
    (∀ v, clock.occurs v (level i body n) ↔ f.holds v person) ∧
    bearer i (level i body (n+1)) = bearer i (level i body n) ∧
    level i body (n+1) ≠ level i body n ∧
    expression i (level i (i.idea body) n) = expression i (i.idea body) := by
  have gap := (clock.presence away obj).1
  have step (d : Nat) : level i (i.idea body) d = level i body (d+1) := by
    induction d with
    | zero => rfl
    | succ _ ih => exact congrArg i.idea ih
  have dates (d v) : clock.occurs v (level i body d) ↔ f.holds v person :=
    ((gap.series clock.dates d).2 v _).trans ((clock.objects _ obj.1 v).trans
      ((clock.presence away obj).2 v))
  refine ⟨⟨i.faithful _,rfl⟩,fun v => (dates (n+1) v).trans (dates n v).symm,dates n,
    (underlying ext (n+1)).trans (underlying ext n).symm,
    fun eq => Nat.succ_ne_self _ (Form.unique ext ext (n+1) n eq).2,?_⟩
  rw [step]
  exact (thought ext n).trans (thought ext 0).symm

theorem lifted (reflects : IdeaInputs.Reflects i m) {j k}
    (hit : sensitive m (body,j) (e,k)) (n : Nat) :
    sensitive m (level i body n,j) (level i e n,k) := by
  induction n with
  | zero => exact hit
  | succ _ ih => exact reflection reflects ih

/-- Once the mental act is exercised at any date, each higher act
draws on the corresponding order of the same mind at exactly the
dates of that perception. -/
theorem series (ex : Exercises i q t m) (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (ext : i.aspect body = i.extension) (seen : Perceived clock m now w y)
    (n : Nat) :
    expression i (level i (i.idea body) n) = expression i (i.idea body) ∧
    Represents i (level i y (n+1)) (level i y n) ∧
    ∀ v, (Perceived clock m now v y ↔
      Happens q m v (clock.time v) (level i (i.idea body) n) (level i y n)) ∧
      (clock.occurs v (level i y n) ↔ Perceived clock m now v y) := by
  obtain ⟨canon,z,init,_,j,k,hit⟩ := seen
  rw [(first z).mp init] at hit
  obtain ⟨s,no⟩ := away
  have gap : Apart q y :=
    ⟨s,clock.time s,fun live => no ((obj.2 s).mp (requires ex.dates ex.positive hit _ _ live)),
       fun g sub => clock.sources g sub s⟩
  have same := (united ⟨s,no⟩ obj ext n).2.2.2.2.2
  refine ⟨same,⟨i.faithful _,rfl⟩,?_⟩
  intro v
  have eq := (gap.series clock.dates n).2 v (clock.time v)
  have active : clock.occurs v (level i y n) ↔ Perceived clock m now v y :=
    ⟨fun hv => ⟨canon,_,(first _).mpr rfl,eq.mp hv,j,k,hit⟩,
     fun ⟨_,_,_,hv,_⟩ => eq.mpr hv⟩
  exact ⟨⟨fun h => ⟨active.mpr h,j,k,lifted ex.reflects hit n⟩,
    fun h => active.mp h.1⟩,active⟩

theorem settled (ex : Exercises i q t m) (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (ext : i.aspect body = i.extension) (seen : Perceived clock m now w y)
    {select : X → Prop} (use : monitor i body select y) (base : W → B)
    (n : Nat) (v : W) :
    Knows (accessible clock m now body base select)
      (fun u => clock.occurs u (level i y n)) v ↔ Perceived clock m now v y := by
  have same := (series ex away obj first ext seen n).2.2
  exact ⟨fun know => (same v).2.mp (know v ⟨rfl,fun _ _ => Iff.rfl⟩),
    fun yes u h => (same u).2.mpr ((h.2 y use).mp yes)⟩

/-- On the other hand, the *name* of the first act cannot supply a
sensitive input directly to the idea of an idea if both steps copy
answers and the human body is extended. -/
theorem blocked (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (ext : i.aspect body = i.extension)
    (one : Copies i m e) (two : Copies i m (i.idea e)) :
    ¬ Perceived clock m now w (i.idea (i.idea e)) := by
  rintro ⟨_,z,act,_,j,k,hit⟩
  rw [(first _).mp act] at hit
  obtain ⟨g,r,u,v,rest,diff⟩ := reflectedBack away obj two hit
  have stock : Relative m (i.idea e) (fun z => ∃ x, z = i.idea x) := by
    apply up one
    intro a ra d s t same
    have eq : s = t := funext (fun y => same y ⟨y,rfl⟩)
    rw [eq]
  have ne : body ≠ g := fun eq =>
    (clock.presence away obj).1.limited.1 (eq.symm ▸ r.1.1.1)
  apply diff
  apply stock g r
  · exact funext fun _ => rest _ _ fun eq => ne (congrArg Prod.fst eq).symm
  rintro _ ⟨x,rfl⟩
  exact funext fun _ => rest _ _ fun eq => notIdea ext x (congrArg Prod.fst eq).symm


/-- A reflected encounter involves the same expression of thought
and settles occurrence of its own object. It does not stipulate
perception at the lower level. -/
def ReflectsAt (clock : Clock i q part) (m : Mechanism f Act K D)
    (now : W) (body : X) (base : W → B) (select : X → Prop) (w : W) (n : Nat) :=
  ∃ y, monitor i body select y ∧ i.idea (i.object y) = y ∧
    expression i (level i (i.idea body) n) = expression i (i.idea body) ∧
    Happens q m w (clock.time w) (level i (i.idea body) n) (level i y n) ∧
    Knows (accessible clock m now body base select) (fun v => clock.occurs v (level i y n)) w

theorem back (ex : Exercises i q t m) (away : ∃ v, ¬ f.holds v person)
    (obj : Object clock person body) {base : W → B} {select : X → Prop} {n : Nat}
    (seen : ReflectsAt clock m now body base select w n) :
    Knows (accessible clock m now body base select) (fun v => f.holds v person) w := by
  obtain ⟨y,_,_,_,⟨_,j,k,hit⟩,knows⟩ := seen
  obtain ⟨s,no⟩ := away
  have gap : Apart q (i.idea body) :=
    ⟨s,clock.time s,fun live => no ((obj.2 s).mp live),fun g sub => clock.sources g sub s⟩
  intro v test
  have active := requires ex.dates ex.positive hit v (clock.time v) (knows v test)
  exact (obj.2 v).mp (((gap.series clock.dates n).2 v _).mp active)

open EssenceProduction Contribution
variable {p : Production f} {N : Type}

/-- At any finite order above an affection, the two directions
use different ingredients. The forward argument goes through II.19,
the reverse through the exercised mental input. -/
theorem self (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (many : Renewal i m body) (base : W → B) (w : W)
    (loss : Interruption clock m body base w) (select : X → Prop)
    (copy : ∀ e, monitor i body select (i.idea e) → Copies i m e) :
    ¬ Knows (fun s t => base s = base t) (fun v => clock.occurs v (i.idea body)) w ∧
    ∀ n : Nat, (Knows (accessible clock m now body base select)
      (fun v => clock.occurs v (i.idea body)) w ↔ ReflectsAt clock m now body base select w (n+1)) ∧
    ∀ claim : W → Prop, (∀ v, claim v → clock.occurs v (i.idea body)) →
      (Knows (accessible clock m now body base select) claim w ↔
       ReflectsAt clock m now body base select w (n+1) ∧ Separates clock m body base select w claim) := by
  obtain ⟨only,_,_,no,via,claims⟩ := II.p19 h book minimal read ex life typed eligible extended a4 a5 free
    many base w loss select copy
  have obj := (only _).mpr rfl
  have same (v) := (obj.2 v).trans ((clock.presence life.away obj).2 v).symm
  have first := (II.p13 h book minimal read ex life typed eligible extended a4 a5 free).2.1
  refine ⟨fun knows => no (fun v eq => (same v).mp (knows v eq)),?_⟩
  intro n
  have test : AffectionEvidence clock m now body select w ↔
      ReflectsAt clock m now body base select w (n+1) := by
    constructor
    · intro ev
      obtain ⟨y,use,see⟩ := (evidenceIff h.cognition life.away obj first copy).mp ev
      have all := series ex life.away obj first extended see (n+1)
      exact ⟨y,use,see.1,all.1,((all.2.2 w).1.mp see),
        (settled ex life.away obj first extended see use base (n+1) w).mpr see⟩
    intro hit
    exact via.mp fun v eq => ((clock.presence life.away obj).2 v).mpr
      (back ex life.away obj hit v eq)
  refine ⟨⟨fun known => test.mp (via.mp fun v eq => (same v).mp (known v eq)),
    fun hit v eq => (obj.2 v).mpr (back ex life.away obj hit v eq)⟩,?_⟩
  intro claim presupposes
  exact (claims claim (fun v yes => (same v).mp (presupposes v yes))).trans
    (and_congr test Iff.rfl)

end Ethica.Proofs.II.RepeatedPerception
