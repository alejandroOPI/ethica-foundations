import Ethica.Proofs.JointPerception
import Ethica.Proofs.AssociatedImages
import Ethica.Proofs.ResponseProfiles
import Ethica.Proofs.Regeneration

namespace Ethica.Proofs.II.ObserverAudit
open I PartII BodilyDispositions Imagery Coactivation Profiles
variable {X A W K V U Y T : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {o : Observer i V} {body cue e x : X} {t n : Nat}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}

/-- II.17. Delete the separate nonempty-mark assumption by locating
exactly the new failure case in the coverage argument. -/
theorem markCost (d : Trials o Nat) (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (later : t ≤ n)
    (clear : ¬ veto d body excludes n x) :
    presents d body (marks x) excludes t e n x ↔
      (∃ k, marks x e k) ∧ covered d body (marks x) e n := by
  constructor
  · intro shown
    have key := shown.2.2.2.2.2.2.1
    exact ⟨key,(p17 d h reg hit (.inr rfl) key later clear).mp shown⟩
  rintro ⟨key,all⟩
  exact (p17 d h reg hit (.inr rfl) key later clear).mpr all

/-- II.18. Fix a surviving encounter. Only marks of the named
companion matter. The physical coupling for every possible output
in II.18 is a sufficient way to produce these carriers. -/
theorem companion (d : Trials o Nat) (h : Ground f) (reg : d.Registered r body)
    (a : Archive X K) (recordedAt : recorded d r body a marks t)
    (met : a.met t x) (later : t < n) (clear : ¬ veto d body excludes n x) :
    ∃ z, contact d.event r d.date t body x z ∧
      (presents d body (marks x) excludes t z n x ↔
        ∀ k, a.code x k → carries d body (marks x) n k) := by
  obtain ⟨z,hit,code⟩ := recordedAt x met
  obtain ⟨k,key⟩ := a.nonempty x
  refine ⟨z,hit,?_⟩
  rw [markCost d h reg hit (Nat.le_of_lt later) clear]
  exact ⟨fun shown j mem => shown.2 j ((code j).mpr mem),
    fun all => ⟨⟨k,(code k).mpr key⟩,fun j mem => all j ((code j).mp mem)⟩⟩

/-- II.19. Under the physical postulate, a loss of the body can
fail to interrupt its suppliers if there is no sufficient rule
connecting the surviving pair. A direct implication at the accessible alternatives suffices. -/
theorem interruption (h : Ground f) {outside : X → Prop}
    (post : Regeneration.Postulate r i body outside)
    {w : W} (live : f.holds w body) (view : W → V)
    (retains : ∀ v, view w = view v → ∀ x y, outside x → outside y → x ≠ y → r.exerts v x body →
      r.exerts v y body → f.holds v body) :
    Regeneration.Interrupt r body outside view w ↔
      ¬ Knows (fun s t => view s = view t) (fun v => f.holds v body) w := by
  refine ⟨fun cut => (Regeneration.negative h post live view cut).2,fun no => ?_⟩
  apply Classical.byContradiction
  intro none
  apply no
  intro v same
  exact Classical.byContradiction fun gone => none ⟨v,same,fun x y ox oy a b =>
    Classical.byContradiction fun ne => gone (retains v same x y ox oy ne a b)⟩

/-- II.20. Select just one instant of bodily absence. The full
clock agreement on other worlds plays no part in finding a gap. -/
theorem firstGap (h : Ground f) (p : Production f) {q : Scope f T} (d : Dating i q)
    (v : W) (u : T) (miss : ¬ q.present body v u)
    (sub : ∀ g, Substance f g → q.present g v u) : ModeWithGap q (i.idea body) := by
  have apart : Apart q body := ⟨v,u,miss,sub⟩
  exact (apart.next h p d).2.limited

/-- II.21. The full display assumption is exact for transporting
all knowledge both ways. A fixed point makes the two views identical. -/
theorem viewCost (direct : W → V) (higher : W → U) (w : W) :
    (∀ P, Knows (fun s t => direct s = direct t) P w ↔
      Knows (fun s t => higher s = higher t) P w) ↔
    ∀ v, direct w = direct v ↔ higher w = higher v := by
  constructor
  · intro same v
    exact ⟨(SelfAccess.allClaims higher direct w).mp (fun P => (same P).mpr) v,
      (SelfAccess.allClaims direct higher w).mp (fun P => (same P).mp) v⟩
  intro eq P
  exact ⟨fun yes v same => yes v ((eq v).mpr same),
    fun yes v same => yes v ((eq v).mp same)⟩

/-- II.23 without unique aspect names. Only accessible alternatives
need agree on presence. No converse of A4 enters. -/
theorem self (reading : ModeIdentity.Reading f) (view : X → W → V) (w : W)
    (sync : ∀ v, view body w = view body v → (f.holds v body ↔ f.holds v (reading.idea body)))
    (reflects : ∀ v, view body w = view body v ↔
      view (reading.idea body) w = view (reading.idea body) v) :
    Knows (fun s t => view body s = view body t) (fun v => f.holds v body) w ↔
    Knows (fun s t => view (reading.idea body) s = view (reading.idea body) t)
      (fun v => f.holds v (reading.idea body)) w :=
  ⟨fun yes v eq => (sync v ((reflects v).mpr eq)).mp (yes v ((reflects v).mpr eq)),
   fun yes v eq => (sync v eq).mpr (yes v ((reflects v).mp eq))⟩

/-- II.25 and II.27 require variation only on the unobserved
coordinates that actually change the response. No injectivity
of every possible output is needed. -/
theorem contrast (signal : W → V) (profile : W → K → Y) (w : W) (tested : K)
    (read : Settled signal (fun v => profile v tested) w) :
    ¬ Settled signal profile w ↔
      ∃ v k, k ≠ tested ∧ signal w = signal v ∧ profile w k ≠ profile v k := by
  rw [unsettled]
  constructor
  · rintro ⟨v,same,ne⟩
    apply Classical.byContradiction
    intro none
    apply ne
    funext k
    by_cases eq : k = tested
    · exact eq.symm ▸ read v same
    exact Classical.byContradiction fun diff => none ⟨v,k,eq,same,diff⟩
  rintro ⟨v,k,_,same,diff⟩
  exact ⟨v,same,fun eq => diff (congrFun eq k)⟩


/-- The clock is a bridge, not a new cause. When the dated
entries coincide and the body is read accurately, accurate dating
of its idea is equivalent to agreement of presence at the two levels. -/
theorem clockCost (reading : ModeIdentity.Reading f) (q : Scope f T)
    (clock : W → T) (base : ∀ v, q.present body v (clock v) ↔ f.holds v body)
    (dates : ∀ v, q.present body v (clock v) ↔ q.present (reading.idea body) v (clock v)) :
    (∀ v, q.present (reading.idea body) v (clock v) ↔ f.holds v (reading.idea body)) ↔
    ∀ v, f.holds v body ↔ f.holds v (reading.idea body) :=
  ⟨fun higher v => (base v).symm.trans ((dates v).trans (higher v)),
    fun same v => (dates v).symm.trans ((base v).trans (same v))⟩

/-- Under the literal reading no additional clock or display law is
required for the self-claim. The signal may still be uninformative. -/
theorem identical (reading : ModeIdentity.Reading f) (fixed : reading.idea body = body)
    (view : X → W → V) (w : W) :
    Knows (fun s t => view body s = view body t) (fun v => f.holds v body) w ↔
    Knows (fun s t => view (reading.idea body) s = view (reading.idea body) t)
      (fun v => f.holds v (reading.idea body)) w :=
  self reading view w (fun _ _ => by rw [fixed]) (fun _ => by rw [fixed])

/-- The II.26 test cannot work at the source, even if an observer
knows its presence. The underlying issue is lack of a removal state. -/
theorem noRemoval (d : Trials o Nat) (h : Ground f) (s : Substance f x) :
    ExternalPresence.knows d n x ∧ ¬ Nonempty (ExternalPresence.Test d r body n x) := by
  obtain ⟨book⟩ := h.reasons
  have live := (I.p7 f h.cognition book s (h.realized s)).2
  refine ⟨fun v _ => live v,?_⟩
  rintro ⟨test⟩
  obtain ⟨v,missing,_⟩ := test.remove
  exact missing (live v)

open JointFoundation PrivationTests

/-- The same w-indexed clock works at every named reflective level
of this subject. At actor 1 the same alignment breaks down. -/
theorem clockBoundary :
    (∀ n w, calendar.present (Form.level sight viewer.body n) w w ↔
      F.holds w (Form.level sight viewer.body n)) ∧
    (∀ w g, Substance F g → calendar.present g w w) ∧
    calendar.present 1 false false ∧ ¬ F.holds false 1 := by
  refine ⟨fun n w => ?_,fun _ _ sub => .inl (by rw [Tests.sole _ sub]; decide),
    .inl (by decide),by change ¬ ((1 : Nat) = 0 ∨ false = true); decide⟩
  have high : 2 ≤ Form.level sight viewer.body n := by
    cases n with
    | zero => exact (by decide : 2 ≤ 4)
    | succ j => change 2 ≤ 3 * Form.level sight viewer.body j + 3; omega
  exact (work.dates _ w w).trans (align high w).symm

/-- The particular report need not support reflection after a lossy
recoding. Failed transfer is witnessed by the distance question itself. -/
theorem loss :
    ¬ (∀ P, Knows (fun s t => sun.about s = sun.about t) P false ↔
      Knows (fun s t => sun.about s false = sun.about t false) P false) ∧
    ∃ v k, k ≠ false ∧ sun.about false false = sun.about v false ∧
      sun.about false k ≠ sun.about v k := by
  have diff : sun.about false ≠ sun.about true := fun eq =>
    (by decide : (7 : Nat) ≠ 8) (congrFun eq true)
  refine ⟨fun all => diff (((viewCost sun.about (fun s => sun.about s false) false).mp all
    true).mpr rfl),?_⟩
  apply (contrast (fun s => sun.about s false) sun.about false false (fun _ same => same)).mp
  exact fun ok => diff (ok true rfl)


/-- Registration throughout the biography can be replaced by
registration at the original event and the current carriers. -/
theorem endpoints (d : Trials o Nat) (a4 : A4 f)
    (hit : contact d.event r d.date t body x e) (later : t ≤ n)
    (clear : ¬ veto d body excludes n x) (old : (d.during t).sees (i.idea e))
    (current : ∀ z, d.event n body z → (d.during n).sees (i.idea z)) :
    presents d body (marks x) excludes t e n x ↔
      (∃ k, marks x e k) ∧ covered d body (marks x) e n := by
  constructor
  · rintro ⟨_,_,_,_,_,_,key,all,_⟩
    refine ⟨key,fun k mem => ?_⟩
    obtain ⟨z,act,_,matchKey⟩ := all k mem
    exact ⟨z,act,matchKey⟩
  rintro ⟨key,all⟩
  have inc := p16 a4 (physical d.event r d.date t) hit
  refine ⟨later,hit.1,old,(actual d.event r d.date hit).2.1,inc.2.1,
    (inc.2.2 i).2,key,?_,?_⟩
  · intro k mem
    obtain ⟨z,act,matchKey⟩ := all k mem
    exact ⟨z,act,current z act,matchKey⟩
  rintro ⟨z,ev,_,against⟩
  exact clear ⟨z,ev,against⟩

/-- II.25 and II.27. Restrict faithfulness to motions that
actually occur in alternatives at this view. The output comparison
then loses no distinctions at the reference motion. -/
theorem localResponse (signal : W → V) (motion : W → K → U) (output : K → U → Y)
    (w : W) (observed : ∀ v, signal w = signal v → ∀ k,
      output k (motion w k) = output k (motion v k) → motion w k = motion v k) :
    Settled signal (fun v k => output k (motion v k)) w ↔ Settled signal motion w :=
  ⟨fun all v same => funext fun k => observed v same k (congrFun (all v same) k),
    fun all v same => funext fun k => congrArg (output k) (congrFun (all v same) k)⟩

/-- A change at a second setting need not be independently
selectable. One accessible contrast suffices, even if it changes
many untested settings together. -/
theorem hidden {C : Type} (signal : W → V) (context : W → C)
    (profile : W → K → U) (w : W) (k : K)
    (locality : ∀ v, context w = context v → profile w k = profile v k → signal w = signal v)
    (recovers : ∀ v, signal w = signal v → context w = context v ∧ profile w k = profile v k) :
    ¬ Settled signal profile w ↔
      ∃ v j, j ≠ k ∧ context w = context v ∧ profile w k = profile v k ∧
        profile w j ≠ profile v j := by
  rw [contrast signal profile w k (fun v eq => (recovers v eq).2)]
  constructor
  · rintro ⟨v,j,other,eq,diff⟩
    exact ⟨v,j,other,(recovers v eq).1,(recovers v eq).2,diff⟩
  rintro ⟨v,j,other,same,matchKey,diff⟩
  exact ⟨v,j,other,locality v same matchKey,diff⟩

end Ethica.Proofs.II.ObserverAudit
