import Ethica.Proofs.DatedNecessity
import Ethica.Proofs.CombinedHistories

namespace Ethica.Proofs.I.Chronicle

variable {X A W Point Act K V : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}

/-- Requiring total operation separately at every date rules out the
gap required for I.28. -/
theorem clash (h : Ground f) (p : Production f) (op : Operation p t m)
    (align : Acting.Dates q t) (x : X) : Unbounded q x := by
  obtain ⟨_,_,all⟩ := totalOperation h p op
  intro w u
  obtain ⟨b,act,_⟩ := (all (w,u) x).2
  exact (align x w u).mpr ⟨b,act.1⟩

def row (t : History f (W × Point) Act) (w : W) (x : X) (u : Point) :=
  t.acts (w,u) x

/-- A record of a life is an indexed family of exercises. Read the
whole subject as the result, and require at least one exercise for
its presence. The unique record alone implies no such exercise. -/
def whole (t : History f (W × Point) Act) : History f W (Point → Act → Prop) where
  initial := t.initial.1
  source w := t.source (w,t.initial.2)
  divine w := t.divine (w,t.initial.2)
  present w x := ∃ u a, t.acts (w,u) x a
  acts w x b := b = row t w x
  event x _ := x
  precedes w := EventOrder f (fun x _ => x) (fun x b => b = row t w x)

def extract (m : Mechanism f Act K V) (u : Point)
    (stock : X → Point → (Act → Prop) → Prop) (y : X) (j : K) (z : V) :=
  ∃ r, stock y u r ∧ ∃ a, r a ∧ m.test a j = z

/-- A test reads the entire set of actions at one date. Its rule
recomputes admissibility from the original inputs at that date. -/
def rules (m : Mechanism f Act K V) : Mechanism f (Point → Act → Prop) Point (Act → Prop) where
  test b u := b u
  enabled _ _ := True
  uses i j := i.2 = j.2 ∧ Acting.Input m i.1 j.1
  causal i j edge := by
    obtain ⟨_,k,l,link⟩ := edge
    exact m.causal _ _ link
  answer g x u stock b := m.enabled g x ∧
    ∀ k, m.test b k = m.answer g x k (extract m u stock)
  localAnswer := by
    intro g x u left right same
    funext b
    apply propext
    refine and_congr Iff.rfl (forall_congr' fun k => ?_)
    rw [m.localAnswer g x k (extract m u left) (extract m u right) ?_]
    intro y j edge z
    exact exists_congr fun r => and_congr (same y u ⟨rfl,j,k,edge⟩ r) Iff.rfl

theorem recover (t : History f (W × Point) Act) (m : Mechanism f Act K V) (w u) :
    extract m u (Readout (whole t) (rules m) w) = Readout t m (w,u) := by
  funext y j z
  change (∃ r, (∃ b, b = row t w y ∧ b u = r) ∧ ∃ a, r a ∧ m.test a j = z) = _
  simp [row,Readout]

theorem governs (h : Ground f) (w : W) (x : X) (b : Point → Act → Prop) :
    ((rules (Point := Point) m).enabled ((whole t).source w) x ∧ Fits (whole t) (rules m) w x b) ↔
    ∀ u a, b u a ↔ m.enabled (t.source (w,u)) x ∧ Fits t m (w,u) x a := by
  obtain ⟨g,r⟩ := root h
  refine ⟨fun ok u a => ?_,fun eq => ⟨trivial,fun u => ?_⟩⟩
  · have hit := congrFun (ok.2 u) a
    change b u a = (m.enabled ((whole t).source w) x ∧
      ∀ k, m.test a k = m.answer ((whole t).source w) x k
        (extract m u (Readout (whole t) (rules m) w))) at hit
    rw [recover,r.1.2 _ ((whole t).divine w).1,← r.1.2 _ (t.divine (w,u)).1] at hit
    exact Iff.of_eq hit
  · funext a
    change b u a = (m.enabled ((whole t).source w) x ∧
      ∀ k, m.test a k = m.answer ((whole t).source w) x k
        (extract m u (Readout (whole t) (rules m) w)))
    rw [recover,r.1.2 _ ((whole t).divine w).1,← r.1.2 _ (t.divine (w,u)).1]
    exact propext (eq u a)

theorem iffLaw (h : Ground f) : Governed (whole t) (rules m) ↔ Governed t m := by
  constructor
  · rintro big ⟨w,u⟩ x a
    exact (governs h w x (row t w x)).mp ((big _ _ _).mp rfl) u a
  · intro law w x b
    rw [governs h]
    exact ⟨fun (eq : b = row t w x) u a => eq.symm ▸ law (w,u) x a,
      fun hit => funext fun u => funext fun a => propext ((hit u a).trans (law (w,u) x a).symm)⟩

/-- The exact cost of a total operation on the records. No test
requires a nonempty set of exercises at every date. -/
theorem iffOperation (h : Ground f) (p : Production f) :
    Operation p (whole t) (rules m) ↔ Governed t m ∧ ∀ w x, ∃ u a, t.acts (w,u) x a := by
  constructor
  · exact fun op => ⟨(iffLaw h).mp op.law,fun w x => op.manifest _ _ ⟨row t w x,rfl⟩⟩
  · rintro ⟨law,somewhere⟩
    exact ⟨(iffLaw h).mpr law,fun _ _ _ => trivial,
      fun g x _ u => ⟨fun i => (rules (Point := Point) m).answer g x i u,fun _ => rfl⟩,
      fun _ _ agree => funext agree,fun w x _ => somewhere w x⟩

/-- Choose a world separately at each date, consistently for all actors.
Carry along its source, presence and order as well as its exercises. -/
def splice (t : History f (W × Point) Act) (pick : W → Point → W) :
    History f (W × Point) Act :=
  DatedNecessity.reindex t (fun i => (pick i.1 i.2, i.2))

theorem spliceLaw (law : Governed t m) (pick : W → Point → W) :
    Governed (splice t pick) m := fun i => law (pick i.1 i.2,i.2)

/-- Combining the answers of whole records gives the right acts.
The inherited presence field of columns is a separate matter. -/
theorem spliceActs (t : History f (W × Point) Act) (m : Mechanism f Act K V)
    (pick : W → Point → W) :
    (columns (whole t) (rules m) pick).acts = (whole (splice t pick)).acts := by
  funext w x b
  apply propext
  change (∀ u, ∃ c, c = row t (pick w u) x ∧ c u = b u) ↔ b = row (splice t pick) w x
  exact ⟨fun all => funext fun u => by
    obtain ⟨_,rfl,eq⟩ := all u
    exact eq.symm, fun eq u => ⟨_,rfl,(congrFun eq u).symm⟩⟩

/-- Recomputing presence after every possible selection preserves
total operation exactly when each actor has a date of activity
shared by all worlds. Different actors may need different dates. -/
theorem spliceIff (h : Ground f) (p : Production f) (law : Governed t m) :
    (∀ pick, Operation p (whole (splice t pick)) (rules m)) ↔
      ∀ x, ∃ u, ∀ w, ∃ a, t.acts (w,u) x a := by
  constructor
  · intro every x
    apply Classical.byContradiction
    intro none
    have gap (u : Point) : ∃ w, ¬ ∃ a, t.acts (w,u) x a := by
      apply Classical.byContradiction
      intro bad
      exact none ⟨u,fun w => Classical.byContradiction fun no => bad ⟨w,no⟩⟩
    let pick := fun (_ : W) i => Classical.choose (gap i)
    obtain ⟨u,a,hit⟩ := ((iffOperation h p).mp (every pick)).2 t.initial.1 x
    exact Classical.choose_spec (gap u) ⟨a,hit⟩
  · intro common pick
    apply (iffOperation h p).mpr
    refine ⟨spliceLaw law pick,fun w x => ?_⟩
    obtain ⟨u,all⟩ := common x
    exact ⟨u,all (pick w u)⟩

end Ethica.Proofs.I.Chronicle
