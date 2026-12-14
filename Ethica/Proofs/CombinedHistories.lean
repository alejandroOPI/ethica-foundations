import Ethica.Proofs.Histories

namespace Ethica.Proofs.I

variable {X A W H Act K V : Type} {f : Frame X A W} {p : Production f}
  {t : History f H Act} {m : Mechanism f Act K V}

/-- Tests with distinct indices never feed one another. -/
def Synchronous (m : Mechanism f Act K V) :=
  ∀ i j, m.uses i j → i.2 = j.2

/-- Take one original history per test, uniformly across all actors.
A candidate act must display all the chosen answers together. -/
def columns (t : History f H Act) (m : Mechanism f Act K V)
    (pick : H → K → H) : History f H Act :=
  { t with acts := fun w x a => ∀ k, Readout t m (pick w k) x k (m.test a k) }

/-- The readout selected at each coordinate, before we know whether
any one history can exhibit the whole selection. -/
def mixed (t : History f H Act) (m : Mechanism f Act K V)
    (pick : H → K → H) (w : H) (x : X) (k : K) :=
  Readout t m (pick w k) x k

/-- Test the original equations on the selected inputs. This condition
only mentions the old history and the rule. -/
def Compatible (t : History f H Act) (m : Mechanism f Act K V) (pick : H → K → H) :=
  ∀ w x k, m.answer (t.source (pick w k)) x k (Readout t m (pick w k)) =
    m.answer (t.source w) x k (mixed t m pick w)

theorem readoutIff (h : Ground f) (op : Operation p t m) (w x k z) :
    Readout t m w x k z ↔ z = m.answer (t.source w) x k (Readout t m w) := by
  obtain ⟨_,_,all⟩ := totalOperation h p op
  obtain ⟨a,does,_⟩ := (all w x).2
  constructor
  · rintro ⟨b,acts,rfl⟩
    exact ((op.law _ _ _).mp acts).2 k
  intro yes
  exact ⟨a,does.1,(((op.law _ _ _).mp does.1).2 k).trans yes.symm⟩

/-- Representability for all inputs suffices. We never require an act
for every arbitrary vector of test values. -/
theorem assemble (h : Ground f) (op : Operation p t m) {pick : H → K → H}
    (ok : Compatible t m pick) :
    Operation p (columns t m pick) m ∧
    ∀ w x k z, Readout (columns t m pick) m w x k z ↔ mixed t m pick w x k z := by
  obtain ⟨_,_,all⟩ := totalOperation h p op
  have value (w x k z) : Readout t m (pick w k) x k z ↔
      z = m.answer (t.source w) x k (mixed t m pick w) := by
    rw [readoutIff h op,ok]
  have enabled (w x) : m.enabled (t.source w) x := by
    obtain ⟨a,does,_⟩ := (all w x).2
    exact ((op.law _ _ _).mp does.1).1
  have read (w x k z) : Readout (columns t m pick) m w x k z ↔ Readout t m (pick w k) x k z := by
    constructor
    · rintro ⟨a,acts,rfl⟩
      exact acts k
    intro original
    obtain ⟨a,test⟩ := op.represent _ x (enabled w x) (mixed t m pick w)
    exact ⟨a,fun j => (value w x j _).mpr (test j),(test k).trans ((value w x k z).mp original).symm⟩
  refine ⟨⟨?_,op.realizes,op.represent,op.separate,fun w x _ => (all w x).1⟩,read⟩
  intro w x a
  have eq : Readout (columns t m pick) m w = mixed t m pick w :=
    funext fun y => funext fun k => funext fun z => propext (read w y k z)
  unfold Fits
  rw [eq]
  exact ⟨fun acts => ⟨enabled w x,fun k => (value w x k _).mp (acts k)⟩,
    fun hit k => (value w x k _).mpr (hit.2 k)⟩

/-- Necessity holds even for a different history with the chosen
readouts. Its source agrees by uniqueness of the substance. -/
theorem realizationIff (h : Ground f) (op : Operation p t m) (pick : H → K → H) :
    (∃ u : History f H Act, Operation p u m ∧
      ∀ w x k z, Readout u m w x k z ↔ mixed t m pick w x k z) ↔ Compatible t m pick := by
  constructor
  · rintro ⟨u,law,reads⟩ w x k
    obtain ⟨_,rt,_⟩ := totalOperation h p op
    have source : t.source w = u.source w :=
      (rt.1.2 _ (t.divine w).1).trans (rt.1.2 _ (u.divine w).1).symm
    have eq : mixed t m pick w = Readout u m w :=
      funext fun y => funext fun j => funext fun z => propext (reads w y j z).symm
    rw [source,eq,← readoutIff h law,reads]
    exact (readoutIff h op _ _ _ _).mpr rfl
  intro ok
  exact ⟨_,assemble h op ok⟩

/-- If every test reads only its own index, selection is unrestricted. -/
theorem syncCompatible (h : Ground f) (op : Operation p t m)
    (sync : Synchronous m) (pick : H → K → H) : Compatible t m pick := by
  obtain ⟨_,rt,_⟩ := totalOperation h p op
  intro w x k
  rw [rt.1.2 _ (t.divine (pick w k)).1,rt.1.2 _ (t.divine w).1]
  apply m.localAnswer
  intro y j use z
  have same : j = k := sync _ _ use
  subst j
  exact Iff.rfl

end Ethica.Proofs.I
