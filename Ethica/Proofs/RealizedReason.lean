import Ethica.Proofs.FixedSource
import Ethica.Proofs.NecessityOfReason

namespace Ethica.Proofs.II.RealizedReason
open I PartII LocalKinds ConstitutiveAnswer NecessityOfReason

variable {X A W Act L D V K U : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f W Act} {l : Mechanism f Act L D} {x : X} {k : L} {target : W → V}
  {b : EvidenceBook i W K} {stock : K → Prop} {can : (K → Prop) → Prop}
  {domains : U → W → Prop} {w : W}

/-- The answer table alone needs no separation of entire acts.
At an active point we only have to check matching silent rows
for a change in the interpreted value. -/
theorem localCost (h : Ground f) (law : Governed t l) (read : expresses t l x k target)
    (active : ∃ a, t.acts w x a) :
    (∀ a, required t l x k target w a ↔ target w = a) ↔
      ∀ v, inputs t l x k w v → (¬ ∃ a, t.acts v x a) → target v = target w := by
  obtain ⟨_,r⟩ := I.root h
  have source (v) (_ : inputs t l x k w v) : t.source w = t.source v :=
    (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  rw [← silentCost law source read active]
  refine ⟨fun all => (all _).mpr rfl,fun yes a => ⟨fun hit => hit w (fun _ _ _ _ => Iff.rfl),?_⟩⟩
  rintro rfl
  exact yes

/-- All three clauses of II.44. The action clause forces the
remaining existence premise, which only concerns this actor on
actual rows. No answers on unrealized tables are required. -/
theorem cost (h : Ground f) (p : Production f) (law : Governed t l)
    (sep : ∀ a c, (∀ j, l.test a j = l.test c j) → a = c)
    (read : expresses t l x k target) (ok : EncounterJudgment.sound b can w)
    (route : Origin b stock domains w .reason target) (use : can stock) :
    (Origin b stock domains w .reason (required t l x k target) ∧
    (∀ a, ¬ b.excluded can (fun v => target v = a) w ↔ required t l x k target w a) ∧
    ∃ g, Root f g ∧ Necessary f g ∧ Follows p g x ∧
      ∀ v, ∃ act, I.Determines t v g x act ∧ ∀ c, t.acts v x c → c = act) ↔
    ∀ v, ∃ act, t.acts v x act := by
  constructor
  · rintro ⟨_,_,_,_,_,_,all⟩ v
    obtain ⟨a,hit,_⟩ := all v
    exact ⟨a,hit.1⟩
  intro active
  have eq : required t l x k target = fun v a => target v = a :=
    funext fun v => funext fun a => propext
      ((localCost h law read (active v)).mpr (fun u _ no => (no (active u)).elim) a)
  rw [eq]
  have high : Kind.reason ≠ .imagination := by intro same; cases same
  refine ⟨route.transform high (fun z a => z = a),fun a => ⟨fun yes =>
    (EncounterJudgment.answerAt b can w ok ⟨stock,use,route.fixed h high⟩ yes).symm,?_⟩,?_⟩
  · rintro same ⟨ks,allowed,no⟩
    exact no w (ok ks allowed) same
  obtain ⟨g,r,always,effects,_⟩ := I.p16 h p.express
  obtain ⟨d,rd,acts⟩ := I.eventCause h p t
  rw [r.1.2 _ rd.1.1.1] at acts
  refine ⟨g,r,always,effects.mp p.articulate x,fun v => ?_⟩
  obtain ⟨a,hit⟩ := active v
  exact ⟨a,(acts v x a).1.mp hit,fun c present => sep c a fun j =>
    (((law v x c).mp present).2 j).trans (((law v x a).mp hit).2 j).symm⟩

open JointFoundation IdentitySynthesis BodilyJudgment
open PrivationTests (sun both viewer)

theorem governed : Governed living mechanism :=
  fun w => BodilyJudgment.law (w,true)

/-- For a fixed topic, the proposition reported by the body is
readable from a single actual test. Trial indices select questions,
never two different states of a fixed key. -/
theorem reply (s : Bool) :
    let q := sun.about s true
    let value := fun _ : Bool => IdentitySynthesis.observe viewer.body s
    let domains := fun x t => sun.about t true = x
    (∀ w a, required living mechanism (literal.idea viewer.body) (.report q) value w a ↔
      (s = true) = a) ∧
    Origin sun (· = true) domains s .reason
      (required living mechanism (literal.idea viewer.body) (.report q) value) ∧
    (∀ a, ¬ sun.excluded both (fun v => value v = a) s ↔
      required living mechanism (literal.idea viewer.body) (.report q) value s a) ∧
    ∃ g, Root F g ∧ Necessary F g ∧ Follows shared g viewer.body ∧
      ∀ v, ∃ act, I.Determines living v g viewer.body act ∧
        ∀ c, living.acts v viewer.body c → c = act := by
  intro q value domains
  have active (w) : ∃ a, living.acts w viewer.body a := ⟨_,.inr rfl,rfl⟩
  have read : expresses living mechanism viewer.body (.report q) value := by
    refine ⟨fun z => Sum.elim (fun _ => False) id z,fun v a hit => ?_⟩
    rw [show a = output true viewer.body from hit.2]
    rfl
  have method : Origin sun (· = true) domains s .reason value :=
    (Origin.prior s JointVerdict.route).transform (by intro eq; cases eq) (fun _ => IdentitySynthesis.observe viewer.body s)
  refine ⟨fun w a => ?_,(cost foundation shared governed separate read
    (can := both) (codedHere (fun _ _ _ _ => rfl)) method trivial).mpr active⟩
  exact ((localCost foundation governed read (active w)).mpr
    (fun u _ no => (no (active u)).elim) a).trans
      (iff_of_eq (congrArg (· = a) (propext (IdentitySynthesis.measured s))))

/-- Even the complete actual readouts agree. Pulling the necessity
table back along the measured questions, by contrast, recovers the
trial index. This uses the nonconstant measurement route itself. -/
def diagonal (s : Bool) : Prop :=
  required living mechanism (literal.idea viewer.body) (.report (sun.about s true))
    (fun _ => IdentitySynthesis.observe viewer.body s) s True

theorem discriminate (s : Bool) :
    Readout living mechanism false = Readout living mechanism true ∧
    (diagonal s ↔ s = true) ∧ ¬ (diagonal s ↔ diagonal (!s)) ∧
    Origin sun (· = true) (fun x t => sun.about t true = x) s .reason diagonal ∧
    ¬ Profiles.Settled (fun t => sun.about t false) diagonal s := by
  have eq (t) : diagonal t ↔ t = true := ((reply t).1 t True).trans ⟨of_eq_true,eq_true⟩
  have diff : ¬ (diagonal s ↔ diagonal (!s)) := by
    rw [eq,eq]
    cases s <;> decide
  have all : diagonal = (fun t => t = true) := funext fun t => propext (eq t)
  refine ⟨rfl,eq s,diff,?_,fun settled => diff (settled (!s) rfl).to_iff⟩
  rw [all]
  exact (Origin.prior s JointVerdict.route).transform (by intro h; cases h) (fun t => t = true)

/-- Both dates of an actual world. The active name by itself
cannot tell whether silence has intervened. The readiness test
uses a supplier whose name disappears on that very date. -/
def day (w : Bool) : History F Bool BodilyJudgment.Act where
  initial := true
  source u := series.source (w,u)
  divine u := series.divine (w,u)
  present u := series.present (w,u)
  acts u := series.acts (w,u)
  event := series.event
  precedes u := series.precedes (w,u)

theorem silence (w : Bool) :
    expresses (day w) mechanism 4 .name (@id Bool) ∧
    expresses (day w) mechanism 4 .check (@id Bool) ∧
    ¬ required (day w) mechanism 4 .name id true true ∧
    required (day w) mechanism 4 .check id true true ∧
    ¬ ∃ a, (day w).acts false 4 a := by
  have read (k : Key) : expresses (day w) mechanism 4 k (@id Bool) :=
    ⟨fun _ => true,fun _ _ act => act.1.resolve_left (by decide)⟩
  refine ⟨read _,read _,fun req => Bool.false_ne_true (req false (fun _ _ h => h.2.elim)),
    fun v same => ?_,fun ⟨_,hit⟩ => Bool.false_ne_true (hit.1.resolve_left (by decide))⟩
  obtain ⟨_,act,_⟩ := (same 5 .name ⟨.inr ⟨by decide,show 4 < 5 by decide⟩,rfl⟩ (.inl 5)).mp
    ⟨output true 5,⟨.inr rfl,rfl⟩,rfl⟩
  exact act.1.resolve_left (by decide)

end Ethica.Proofs.II.RealizedReason
