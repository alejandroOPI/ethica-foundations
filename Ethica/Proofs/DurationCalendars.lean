import Ethica.Proofs.BodyContinuance

namespace Ethica.Proofs.II.DurationKnowledge

open I

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {x : X} {w : W} {now : Nat}

/-- A completion of the dates through the last observation.
The underlying frame, causal links and absolute productions are
fixed. The whole past is fixed in every world, including entries
for ideas outside the image of the designated idea map. -/
structure Completion (d : Dating i q) (now : Nat) where
  scope : Scope f Nat
  dates : Dating i scope
  direct : scope.direct = q.direct
  via : scope.via = q.via
  laws : DatedLaws scope
  live : ∀ v t, LiveAt scope v t
  past : ∀ v t, t ≤ now → ∀ z, scope.present z v t ↔ q.present z v t
  entries : ∀ v t, t ≤ now → ∀ z, dates.dated z v t ↔ d.dated z v t

/-- All three temporal laws operate at a single instant. They are
preserved by sampling a whole inventory and all its idea entries
together. I.21 makes direct consequences available at every sample. -/
def resample (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (d : Dating i q) (atDate : W → Nat → W × Nat)
    (keep : ∀ v t, t ≤ now → atDate v t = (v,t)) : Completion d now where
  scope := { q with present := fun z v t => q.present z (atDate v t).1 (atDate v t).2 }
  dates := {
    dated := fun z v t => d.dated z (atDate v t).1 (atDate v t).2
    sound := fun z _ _ => d.sound z _ _
    complete := fun z _ _ => d.complete z _ _
    realized := fun z gap _ _ => d.realized z
      ⟨gap.1,fun all => gap.2 (fun _ _ => all _ _)⟩ _ _ }
  direct := rfl
  via := rfl
  laws := {
    absolute := fun _ _ _ _ direct _ _ _ _ => (I.p21 h q direct).2.2 laws _ _
    transmits := fun y z edge _ _ => laws.transmits y z edge _ _ }
  live := fun v t => live (atDate v t).1 (atDate v t).2
  past := by
    intro v t le z
    change q.present z (atDate v t).1 (atDate v t).2 ↔ _
    rw [keep v t le]
  entries := by
    intro v t le z
    change d.dated z (atDate v t).1 (atDate v t).2 ↔ _
    rw [keep v t le]

/-- Hold the final observed inventory through the cutoff. Thereafter
repeat an inventory in which the subject is absent. These choices
describe continuations of a calendar, not a change to the observer. -/
def untilDate (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (d : Dating i q) (now last : Nat) (missing : W × Nat) : Completion d now :=
  resample h laws live d
    (fun v t => if t ≤ now then (v,t) else if t ≤ last then (v,now) else missing)
    (fun _ _ le => by simp [le])

/-- No uniform forecast follows from the dated laws, even given
all past entries and the entire fixed frame. Every finite cutoff
is possible. The same cutoff works at once in every world. -/
theorem anyEnd (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (d : Dating i q) (gap : ¬ Unbounded q x) (last : Nat) (le : now ≤ last) :
    ∃ c : Completion d now, ∀ v t, now ≤ t →
      (c.scope.present x v t ↔ q.present x v now ∧ t ≤ last) := by
  obtain ⟨u,n,no⟩ : ∃ u n, ¬ q.present x u n := by
    simpa only [Unbounded,Classical.not_forall] using gap
  refine ⟨untilDate h laws live d now last (u,n),?_⟩
  intro v t later
  rcases Nat.eq_or_lt_of_le later with rfl | lt
  · simp [untilDate,resample,le]
  by_cases yes : t ≤ last <;> simp [untilDate,resample,Nat.not_le.mpr lt,yes,no]

/-- The whole signature of the observer and its evidence at the
initial date can remain fixed. Without an additional law connecting
different dates a common deadline makes settlement of initial
presence sufficient for knowledge of the entire lifetime. -/
theorem fixedEnd (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (d : Dating i q) (gap : ModeWithGap q x) (last : Nat) :
    ∃ c : Completion d 0,
      (∀ v t, c.scope.present x v t ↔ q.present x v 0 ∧ t ≤ last) ∧
      ∀ (report : W → O) (u : W),
        KnowsDuration c.scope report x u ↔ Profiles.Settled report (fun v => q.present x v 0) u := by
  obtain ⟨c,all⟩ := anyEnd (now := 0) h laws live d gap.2 last (Nat.zero_le _)
  have dates (v t) := all v t (Nat.zero_le _)
  refine ⟨c,dates,fun report u => ⟨?_,?_⟩⟩
  · intro knows v same
    exact propext <| (c.past u 0 (Nat.le_refl _) x).symm.trans <|
      (knows v same 0).trans (c.past v 0 (Nat.le_refl _) x)
  · intro knows v same t
    exact (dates u t).trans ((and_congr (knows v same).to_iff Iff.rfl).trans (dates v t).symm)

/-- Each unobserved date can be disputed, holding the past fixed
in every world. Both candidate lifetimes are finite, and neither
needs a pre-existing pair of indistinguishable lives. -/
theorem future (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (d : Dating i q) (mode : ModeWithGap q x) (here : q.present x w now)
    (n : Nat) (later : now < n) :
    ∃ a b : Completion d now,
      (∀ t, now ≤ t → (a.scope.present x w t ↔ t ≤ now)) ∧
      (∀ t, now ≤ t → (b.scope.present x w t ↔ t ≤ n)) ∧
      separated b.dates a.dates x w w n := by
  obtain ⟨a,short⟩ := anyEnd h laws live d mode.2 now (Nat.le_refl now)
  obtain ⟨b,long⟩ := anyEnd h laws live d mode.2 n (Nat.le_of_lt later)
  have early (t) (le : now ≤ t) := (short w t le).trans (and_iff_right here)
  have late (t) (le : now ≤ t) := (long w t le).trans (and_iff_right here)
  have small : ModeWithGap b.scope x :=
    ⟨mode.1,fun all => Nat.not_succ_le_self n ((late (n+1) (by omega)).mp (all w _))⟩
  exact ⟨a,b,early,late,across h b.laws a.laws (b.via.trans a.via.symm) b.dates a.dates
    (b.live w n) small ((late n (Nat.le_of_lt later)).mpr (Nat.le_refl _))
    (fun yes => (Nat.not_le.mpr later) ((early n (Nat.le_of_lt later)).mp yes))⟩

/-- One completion admits both answers at every future date exactly
when another initially present world is compatible with the report.
The observer's information stays fixed. We have varied only the
future assignments of dates. -/
theorem openCompletionIff (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v t, LiveAt q v t) (d : Dating i q) (mode : ModeWithGap q x)
    (here : q.present x w now) (report : W → O) :
    (∃ c : Completion d now, ∀ n, now < n → diverge c.dates report x w now n) ↔
      ∃ u, u ≠ w ∧ report w = report u ∧ q.present x u now := by
  classical
  constructor
  · rintro ⟨c,both⟩
    obtain ⟨a,b,left,right,loss,start,yes,_⟩ := both (now+1) (Nat.lt_succ_self _)
    by_cases eq : a = w
    · exact ⟨b,fun same => loss.2 ((same.trans eq.symm) ▸ yes),right,
        (c.past b now (Nat.le_refl _) x).mp start⟩
    exact ⟨a,eq,left,(c.past a now (Nat.le_refl _) x).mp loss.1⟩
  rintro ⟨u,other,same,present⟩
  obtain ⟨z,k,missing⟩ : ∃ z k, ¬ q.present x z k := by
    simpa only [Unbounded,Classical.not_forall] using mode.2
  let c : Completion d now := resample h laws live d
    (fun v t => if t ≤ now then (v,t) else if v = w then (w,now) else (z,k))
    (fun _ _ le => by simp [le])
  refine ⟨c,fun n later => ?_⟩
  have no : ¬ c.scope.present x u n := by
    simpa [c,resample,Nat.not_le.mpr later,other] using missing
  have yes : c.scope.present x w n := by
    simpa [c,resample,Nat.not_le.mpr later] using here
  have finite : ModeWithGap c.scope x := ⟨mode.1,fun all => no (all _ _)⟩
  exact (divergeIff h c.laws c.live c.dates finite).mpr
    ⟨⟨u,same,(c.past u now (Nat.le_refl _) x).mpr present,no⟩,
      w,rfl,(c.past w now (Nat.le_refl _) x).mpr here,yes⟩

/-- II.12's registration of a felt event forces the body to be
present throughout the observer's alternatives. Consequently a
common deadline gives complete knowledge. The same first view also
permits a completion with an unresolved question at every future
date exactly when the view fails to isolate the actual world. -/
theorem bodyCalendars (o : Observer i O) (h : Ground f) (p : Production f)
    {r : CausalAccount f} (ev : BodyEvidence o p r x K)
    (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t) (d : Dating i q)
    (dated : ∀ v, q.present x v 0 ↔ f.holds v x) :
    let view := o.view (i.idea o.subject)
    First o.toActivity (i.idea o.subject) ∧ o.subject = x ∧
    (∀ last, ∃ c : Completion d 0, KnowsDuration c.scope view x o.now ∧
      (∀ t, c.scope.present x o.now t ↔ t ≤ last) ∧
      ¬ renewal c.scope x o.now 0) ∧
    ((∃ c : Completion d 0, ∀ n, 0 < n → diverge c.dates view x o.now 0 n) ↔
      ∃ u, u ≠ o.now ∧ view o.now = view u) := by
  intro view
  obtain ⟨objects,idBody,_,now,ordinary,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable
    ev.covered ev.realized x ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have here := (dated _).mpr now
  have gap : ModeWithGap q x := by
    obtain ⟨v,away⟩ := o.absent
    rw [idBody] at away
    exact ⟨ordinary,fun all => away ((dated v).mp (all v _))⟩
  obtain ⟨event,hit,_⟩ := ev.felt
  have member := (objects x).mpr rfl
  obtain ⟨req,_,key,active⟩ := ev.reg.active _ _ member hit
  have present (v) (same : view o.now = view v) : q.present x v 0 :=
    (dated v).mpr (r.present _ _ _ (ev.reg.stable _ _ member hit x (active x key) v same))
  refine ⟨(firstIdea _ o.a3 o.focus _).mpr rfl,idBody,fun last => ?_,?_⟩
  · obtain ⟨c,limit,knows⟩ := fixedEnd (O := O) h laws live d gap last
    have actual (t) := (limit o.now t).trans (and_iff_right here)
    refine ⟨c,(knows view o.now).mpr (fun v eq => propext (iff_of_true here (present v eq))),
      actual,fun renew => ?_⟩
    have small : ModeWithGap c.scope x := ⟨ordinary,fun all =>
      Nat.not_succ_le_self last ((actual (last+1)).mp (all _ _))⟩
    obtain ⟨v,_,late⟩ := extend h c.laws (c.live _ _) small ((actual 0).mpr (Nat.zero_le _))
      renew (last+1) (Nat.zero_le _)
    exact Nat.not_succ_le_self last ((limit v _).mp late).2
  · rw [openCompletionIff h laws live d gap here view]
    exact ⟨fun ⟨u,ne,eq,_⟩ => ⟨u,ne,eq⟩,fun ⟨u,ne,eq⟩ => ⟨u,ne,eq,present u eq⟩⟩

end Ethica.Proofs.II.DurationKnowledge
