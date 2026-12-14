import Ethica.Proofs.LocalKinds

namespace Ethica.Proofs.II

open I PartII LocalKinds ConstitutiveAnswer

variable {X A W Act L D V K U : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {x : X} {k : L} {target : W → V}
  {b : EvidenceBook i W K} {stock : K → Prop} {can : (K → Prop) → Prop}
  {domains : U → W → Prop} {w : W}

namespace NecessityOfReason

/-- Hold fixed just the causes of this test. The other tests on the
same subject and the observer's evidence may both change. -/
def inputs (t : History f W Act) (l : Mechanism f Act L D) (x : X) (k : L) (w v : W) :=
  ∀ y j, l.uses (y,j) (x,k) → ∀ z, Readout t l w y j z ↔ Readout t l v y j z

def required (t : History f W Act) (l : Mechanism f Act L D) (x : X) (k : L)
    (target : W → V) (w : W) (a : V) :=
  ∀ v, inputs t l x k w v → target v = a

/-- I.29 restricted to the exercise at issue. At fixed source and matching inputs
the law fixes every active answer. The exact remaining obstruction
to necessity is a different answer on a silent occasion. -/
theorem silentCost (law : Governed t l)
    (source : ∀ v, inputs t l x k w v → t.source w = t.source v)
    (read : expresses t l x k target) (here : ∃ a, t.acts w x a) :
    required t l x k target w (target w) ↔
      ∀ v, inputs t l x k w v → (¬ ∃ a, t.acts v x a) → target v = target w := by
  refine ⟨fun all v same _ => all v same,?_⟩
  intro silent v same
  by_cases active : ∃ a, t.acts v x a
  · obtain ⟨left,start⟩ := here
    obtain ⟨right,finish⟩ := active
    obtain ⟨interpret,reads⟩ := read
    rw [reads v _ finish,reads w _ start,((law v x right).mp finish).2 k,
      ((law w x left).mp start).2 k,source v same,l.localAnswer _ _ _ _ _ same]
  exact silent v same active

/-- I.29 (total) gives an exercise in every case. The local law in I.27
then suffices for one key, even if the whole exercise varies. -/
theorem necessaryIff (h : Ground f) (op : Operation p t l)
    (read : expresses t l x k target) (w : W) (a : V) :
    required t l x k target w a ↔ target w = a := by
  refine ⟨fun yes => yes w (fun _ _ _ _ => Iff.rfl),?_⟩
  rintro rfl
  obtain ⟨_,r,all⟩ := I.totalOperation h p op
  have source (v) : t.source w = t.source v :=
    (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  have active (v) : ∃ a, t.acts v x a := by
    obtain ⟨a,act,_⟩ := (all v x).2
    exact ⟨a,act.1⟩
  exact (silentCost op.law (fun v _ => source v) read (active w)).mpr fun v _ no => (no (active v)).elim

/-- The stronger conclusion across histories is exactly constancy
of the interpreted response to all *realized* inputs. -/
theorem globalIff (h : Ground f) (op : Operation p t l)
    {decode : D → V} (meaning : ∀ v a, t.acts v x a → target v = decode (l.test a k))
    (a : V) :
    (∀ v, target v = a) ↔ ∀ v, decode (l.answer (t.source v) x k (Readout t l v)) = a := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  apply forall_congr'
  intro v
  obtain ⟨act,yes,_⟩ := (all v x).2
  rw [meaning v _ yes.1,((op.law v x act).mp yes.1).2 k]

/-- II.44C1. Rival answers survive only under the first kind,
whether the test concerns yesterday or tomorrow. No claim that
every use of imagination leaves a rival open. -/
theorem rivals {kind : Kind} (h : Ground f) (fit : FullAccount.Fit b can w)
    (route : Origin b stock domains w kind target) (use : can stock)
    {a c : V} (diff : a ≠ c)
    (one : ¬ b.excluded can (fun v => target v = a) w)
    (other : ¬ b.excluded can (fun v => target v = c) w) : kind = .imagination := by
  apply Classical.byContradiction
  intro high
  exact diff ((route.unrefuted h fit use high one).trans (route.unrefuted h fit use high other).symm)

end NecessityOfReason

open NecessityOfReason

/-- II.44. The same method that yields a response also yields
its table of necessary answers. Agreement of unrefuted answers
with this table uses II.41. No restriction on regress length. -/
theorem necessityAt (h : Ground f) (op : Operation p t l)
    (read : expresses t l x k target) (ok : EncounterJudgment.sound b can w)
    (route : Origin b stock domains w .reason target) (use : can stock) :
    Origin b stock domains w .reason (required t l x k target) ∧
    (∀ a, ¬ b.excluded can (fun v => target v = a) w ↔ required t l x k target w a) ∧
    ∃ g, Root f g ∧ Necessary f g ∧ Follows p g x ∧
      ∀ v, ∃ act, I.Determines t v g x act ∧ ∀ c, t.acts v x c → c = act := by
  have high : Kind.reason ≠ .imagination := by intro eq; cases eq
  have table := route.transform high (fun value a => value = a)
  have identity : required t l x k target = fun v a => target v = a :=
    funext fun v => funext fun a => propext (necessaryIff h op read v a)
  rw [identity]
  refine ⟨table,fun a => ⟨fun yes => (EncounterJudgment.answerAt b can w ok ⟨stock,use,route.fixed h high⟩ yes).symm,?_⟩,?_⟩
  · rintro eq ⟨ks,allowed,no⟩
    exact no w (ok ks allowed) eq
  · obtain ⟨g,r,always,effects,_⟩ := I.p16 h p.express
    obtain ⟨d,rd,all⟩ := I.totalOperation h p op
    rw [r.1.2 _ rd.1.1.1] at all
    exact ⟨g,r,always,effects.mp p.articulate x,fun v => (all v x).2⟩

/-- Specialize to evidence identified by causal analysis. -/
theorem p44 (h : Ground f) (op : Operation p t l)
    (read : expresses t l x k target) (fit : FullAccount.Fit b can w)
    (route : Origin b stock domains w .reason target) (use : can stock) :
    Origin b stock domains w .reason (required t l x k target) ∧
    (∀ a, ¬ b.excluded can (fun v => target v = a) w ↔ required t l x k target w a) ∧
    ∃ g, Root f g ∧ Necessary f g ∧ Follows p g x ∧
      ∀ v, ∃ act, I.Determines t v g x act ∧ ∀ c, t.acts v x c → c = act :=
  necessityAt h op read (FullAccount.consulted b can w h fit) route use


namespace NecessityOfReason

/-- II.44C2. Hold the rule and the interpretation fixed. A single
function of the causal data, with no history argument, realizes
the table of necessary answers. For actual histories it is unique
on the realized rows. The observer need not know the whole rule. -/
theorem timeless (h : Ground f) (op : Operation p t l)
    (read : expresses t l x k target) (fit : FullAccount.Fit b can w)
    (route : Origin b stock domains w .reason target) (use : can stock) :
    ∃ g a, ∃ (rule : (X → L → D → Prop) → V),
      Root f g ∧ EternalAspect f g a ∧ p.express x a ∧
      (∀ u v, (∀ y j, l.uses (y,j) (x,k) → ∀ z, u y j z ↔ v y j z) → rule u = rule v) ∧
      (∀ v c, required t l x k target v c ↔ rule (Readout t l v) = c) ∧
      Origin b stock domains w .reason (fun v c => rule (Readout t l v) = c) ∧
      ∀ c, ¬ b.excluded can (fun v => target v = c) w ↔ rule (Readout t l w) = c := by
  obtain ⟨method,law,g,r,_,⟨a,_,aspect⟩,acts⟩ := p44 h op read fit route use
  obtain ⟨d,rd,_,eternal⟩ := I.p19 h
  rw [r.1.2 _ rd.1.1.1] at eternal
  obtain ⟨interpret,reads⟩ := read
  let rule := fun row => interpret (l.answer g x k row)
  have eq : required t l x k target = fun v c => rule (Readout t l v) = c := by
    funext v c
    obtain ⟨act,here,_⟩ := acts v
    rw [propext (necessaryIff h op ⟨interpret,reads⟩ v c),reads v _ here.1,
      ((op.law v x act).mp here.1).2 k,r.1.2 _ (t.divine v).1]
  rw [eq] at method law
  exact ⟨g,a,rule,r,eternal a,aspect,
    fun u v same => congrArg interpret (l.localAnswer g x k u v same),
    fun v c => by rw [eq],method,law⟩

end NecessityOfReason

end Ethica.Proofs.II
