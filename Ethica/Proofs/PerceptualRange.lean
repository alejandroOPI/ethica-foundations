import Ethica.Proofs.ConstituentBody
import Ethica.Proofs.Capacity

namespace Ethica.Proofs.II.PerceptualRange
open I EssenceProduction ConstitutiveActs ConstituentBody InTheObject III.EssentialInputs
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body e : X} {now : W} {clock : Clock i q part}

/-- Postulate III. The locus of an affection is a physical datum.
Sensitivity to two inputs alone does not say which body is affected. -/
def Received (clock : Clock i q part) (m : Mechanism f Act K D)
    (atBody : X → X → Prop) (body : X) (v : W) (e : X) :=
  atBody body e ∧ i.aspect e = i.extension ∧ Happens q m v (clock.time v) body e ∧
    ∃ x, x ≠ body ∧ i.aspect x = i.extension ∧ Happens q m v (clock.time v) x e

/-- Range over ideas drawing on the first act. No restriction to
ideas of affections or to the objects of external contacts. -/
def Perceived (clock : Clock i q part) (m : Mechanism f Act K D)
    (now v : W) (y : X) :=
  i.idea (i.object y) = y ∧ ∃ z, Initial clock.occurs part now z ∧
    Happens q m v (clock.time v) z y

def possible (events : W → X → Prop) (S : W → Prop) (e : X) := ∃ v, S v ∧ events v e

def fresh (events : W → X → Prop) (S U : W → Prop) (e : X) :=
  possible events U e ∧ ¬ possible events S e

/-- Every physically received event has an idea with exactly the
same distribution across states, even outside the initial sample. -/
def Tracks (i : Ideas f) (B M : W → X → Prop) :=
  ∀ e, (∃ v, B v e) → ∀ v, B v e ↔ M v (i.idea e)

/-- Availability is constrained by the person's life. No state is
removed from the calendar to enforce this restriction. -/
theorem living (ex : Exercises i q t m) (base : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    {v y} (see : Perceived clock m now v y) : f.holds v person := by
  obtain ⟨_,z,init,here,j,k,change⟩ := see
  have active := requires ex.dates ex.positive change v (clock.time v) here
  rw [(first _).mp init] at active
  exact (base.2 v).mp active

theorem tracks (h : Ground f) (book : Account p N) (ex : Exercises i q t m)
    (away : ∃ w, ¬ f.holds w person) (base : Object clock person body)
    (first : ∀ z, Initial clock.occurs part now z ↔ z = i.idea body)
    (atBody : X → X → Prop) :
    Tracks i (Received clock m atBody body) (Perceived clock m now) := by
  rintro e ⟨u,place,ext,hit,x,ne,kind,other⟩ v
  have gap := (clock.presence away base).1
  obtain ⟨miss,_⟩ := contribution h book ex.law ex.dates ex.positive ex.reflects
    clock.dates gap hit
  constructor
  · rintro ⟨_,_,current,_⟩
    have mental := (contribution h book ex.law ex.dates ex.positive ex.reflects
      clock.dates gap current).2.1
    exact ⟨congrArg i.idea (i.faithful e),_,(first _).mpr rfl,mental⟩
  rintro ⟨_,_,_,active,_⟩
  have here := (clock.dates.agreement miss.limited v (clock.time v)).mpr active
  exact ⟨place,ext,⟨here,hit.2⟩,x,ne,kind,here,other.2⟩

variable {B M : W → X → Prop} {S U : W → Prop} {n k : Nat}

theorem breadth (law : Tracks i B M) (many : III.Fits (possible B S) n) :
    III.Fits (possible M S) n := by
  obtain ⟨a,inside,inj⟩ := many
  refine ⟨fun j => i.idea (a j),?_,fun _ _ eq => inj (by
    simpa only [i.faithful] using congrArg i.object eq)⟩
  intro j
  obtain ⟨v,yes,hit⟩ := inside j
  exact ⟨v,yes,(law _ ⟨v,hit⟩ v).mp hit⟩

/-- Replacing the circumstances may lose other perceptions. Still
every new affection contributes a previously unavailable idea. -/
theorem novelty (law : Tracks i B M) (gain : fresh B S U e) :
    fresh M S U (i.idea e) := by
  obtain ⟨⟨v,yes,hit⟩,no⟩ := gain
  have eq := law _ ⟨v,hit⟩
  exact ⟨⟨v,yes,(eq v).mp hit⟩,fun ⟨w,old,seen⟩ => no ⟨w,old,(eq w).mpr seen⟩⟩

/-- Retain the earlier circumstances. Any k distinct new affections
can be added to any n older perceptions, including the extras. -/
theorem growth (law : Tracks i B M) (kept : ∀ w, S w → U w)
    (old : III.Fits (possible M S) n) (gain : III.Fits (fresh B S U) k) :
    III.Fits (possible M U) (n+k) := by
  obtain ⟨a,earlier,one⟩ := old
  obtain ⟨b,later,two⟩ := gain
  have plus (j) := novelty law (later j)
  have disjoint (j l) : a j ≠ i.idea (b l) := fun eq => (plus l).2 (eq ▸ earlier j)
  let both : Fin (n+k) → X := Fin.addCases a (fun l => i.idea (b l))
  refine ⟨both,?_,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left j =>
      obtain ⟨w,yes,seen⟩ := earlier j
      simpa [both] using (show possible M U (a j) from ⟨w,kept w yes,seen⟩)
    | right j => simpa [both] using (plus j).1
  intro j l eq
  cases j using Fin.addCases <;> cases l using Fin.addCases <;> simp [both] at eq ⊢
  · exact congrArg (Fin.castAdd k) (one eq)
  · exact (disjoint _ _ eq).elim
  · exact (disjoint _ _ eq.symm).elim
  exact congrArg (Fin.natAdd n) (two (by simpa only [i.faithful] using congrArg i.object eq))

/-- Postulate VI. Compare responses to the same external tests.
The whole bodily profile can matter. No single affection need
determine a response, and different tests may distinguish each pair. -/
def Controls (B : W → X → Prop) (out : W → X → X → Prop) :=
  ∀ v w, (∀ e, B v e ↔ B w e) → ∀ x y, out v x y ↔ out w x y

theorem outward (law : Tracks i B M) {out : W → X → X → Prop}
    (physical : Controls B out) : Controls M out := by
  intro v w same
  apply physical
  intro e
  constructor
  · intro hit
    have eq := law e ⟨v,hit⟩
    exact (eq w).mpr ((same _).mp ((eq v).mp hit))
  intro hit
  have eq := law e ⟨w,hit⟩
  exact (eq v).mpr ((same _).mpr ((eq w).mp hit))

end Ethica.Proofs.II.PerceptualRange

namespace Ethica.Proofs.II
open I EssenceProduction Contribution ConstitutiveActs ConstituentBody PerceptualRange
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}

/-- II.14. One history for sensation, the identification of the
body, all external contacts and all exercises of the first idea. -/
theorem p14 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (atBody : X → X → Prop) {S : W → Prop} {n : Nat}
    (many : III.Fits (possible (Received clock m atBody body) S) n) :
    let B := Received clock m atBody body
    let M := Perceived clock m now
    III.Fits (possible M S) n ∧ Tracks i B M ∧
    (∀ V U e, fresh B V U e → fresh M V U (i.idea e)) ∧
    (∀ V U a k, (∀ w, V w → U w) → III.Fits (possible M V) a →
      III.Fits (fresh B V U) k → III.Fits (possible M U) (a+k)) ∧
    (∀ out, Controls B out → Controls M out) ∧
    (∀ v y, M v y → f.holds v person) := by
  obtain ⟨obj,first,_⟩ := p13 h book minimal read ex life typed eligible extended a4 a5 free
  have law := tracks h book ex life.away ((obj body).mpr rfl) first atBody
  exact ⟨breadth law many,law,fun _ _ _ => novelty law,fun _ _ _ _ => growth law,
    fun _ => outward law,fun _ _ => living ex ((obj body).mpr rfl) first⟩

end Ethica.Proofs.II
