import Ethica.Proofs.PersonalCertainty
import Ethica.Proofs.SourceClosureTests

namespace Ethica.Proofs.II.ReflectedConsequence
open I PartII Form Certainty ReflectiveOrder ConstitutiveAnswer SourceClosure PersonalCertainty

variable {X A W O B Act L D T : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {o : Observer i O} {r : CausalAccount f} {body e : X} {q : Scope f T}
  {visible : L → Prop} {mind : X}

private theorem prepend {z : X × L}
    (tree : Derivation l.uses (fun u => u.1 = mind ∧ visible u.2) z) :
    ∀ y, Path f.cause z.1 y → Path f.cause mind y := by
  induction tree with
  | given h =>
    intro y path
    rw [← h.1]
    exact path
  | infer live _ ih =>
    intro y path
    obtain ⟨a,edge⟩ := live
    exact ih a edge y (.step (l.causal _ _ edge) path)

/-- The older proof produces a path by varying the answer. A
proper consequence under II.40 has a causal route even when the
content is constant. No test of occurrence is needed here. -/
theorem origin [Nonempty L] {z : X}
    (full : adequate l.uses mind visible z) (apart : z ≠ mind) :
    Path f.cause mind z := by
  obtain ⟨k⟩ := ‹Nonempty L›
  have tree := branches.mp (exactTest.mp (full k))
  cases tree with
  | given h => exact (apart h.1).elim
  | infer live all =>
    obtain ⟨a,edge⟩ := live
    exact prepend (all a edge) z (.edge (l.causal _ _ edge))

/-- Keep the perceptual and dating conditions on the particular
thought. For any reading of its act, one representative of the
observer's information gives an answer and all levels of reflection
on its correctness. Access to an evidence book is unnecessary. -/
theorem repeated [Nonempty L]
    (h : Ground f) (op : Operation p t l) (ev : BodyEvidence o p r body B)
    (seen : o.sees (i.idea e)) (apart : i.idea e ≠ i.idea o.subject)
    (personal : ∀ v, f.holds v (i.idea e) → f.holds v o.subject)
    (d : Dating i q) (clock : W → T)
    (base : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (next : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e)))
    (access : readable o t l visible) {premises : X → Prop}
    (given : ∀ x, premises x → adequate l.uses (i.idea o.subject) visible x)
    (proof : consequence l.uses premises (i.idea e)) :
    (∀ a : Display o, aware a o.now (i.idea (i.idea e))) ∧
    ∃ actual : W → Act, (∀ v, t.acts v (i.idea e) (actual v)) ∧
      ∀ {Y : Type} (read : Act → Y),
      let target := read ∘ actual
      let report := target ∘ sample o
      ¬ doubt o report target o.now ∧
      ∀ a : Display o, ∀ n, a.knowsAgain (grasps o e report target) n o.now := by
  have path := origin (l := l) (p40 given proof).1 apart
  obtain ⟨first,actual,on,settled⟩ := whole o h op access given proof
  obtain ⟨v,absent⟩ := o.absent
  have missing := mt (personal v) absent
  have here := firstSettlement o seen _ rfl
  have gap : ModeWithGap q (i.idea e) := by
    obtain ⟨rules⟩ := h.reasons
    exact ⟨fun sub => missing ((I.p7 f h.cognition rules sub ⟨_,here⟩).2 v),
      fun all => missing ((base v).mp (all _ _))⟩
  have dates := SecondOrder.thoughtDates d gap clock base next
  obtain ⟨_,_,_,stands,_,same,_⟩ := p21 o h p ev
  obtain ⟨dep,known⟩ := reflectAlong o h seen (o.actual _ first.1) path
    (fun w _ => (dates w).mp)
  refine ⟨fun a => ⟨_,first,stands,same,by rw [i.faithful]; exact dep,
    fun w eq => known w ((a.same _ _ _).mp eq)⟩,actual,on,?_⟩
  intro Y read target report
  have fixed : Profiles.Settled (o.view (i.idea o.subject)) target o.now :=
    fun w eq => congrArg read (settled w eq)
  have correct : right o report target o.now :=
    (fixed _ (representative o o.now)).symm
  constructor
  · rintro ⟨w,eq,wrong⟩
    exact wrong (correct.trans (fixed w eq))
  intro a n
  apply (a.iterated _ _ _).mpr
  intro w eq
  exact ⟨firstSettlement o seen _ eq,
    (congrArg report eq).symm.trans (correct.trans (fixed w eq)),
    fun u eq' => (fixed w eq).symm.trans (fixed u (eq.trans eq'))⟩

namespace Tests
local notation "TrialAct" => ConstitutiveAnswerTests.Act
open DurationKnowledgeTests ConstitutiveAnswerTests CertaintyTests SourceClosureTests

theorem joint :
    (∀ a : Display reader, aware a reader.now 39) ∧
    ∃ actual : World → TrialAct, (∀ v, history.acts v 12 (actual v)) ∧
      ∀ {Y : Type} (read : TrialAct → Y),
      let target := read ∘ actual
      let report := target ∘ sample reader
      ¬ doubt reader report target reader.now ∧
      ∀ a : Display reader, ∀ n, a.knowsAgain (grasps reader 3 report target) n reader.now := by
  have seen : reader.sees (ideas.idea 3) :=
    p12 reader ground (evidence _ _).reg 4 rfl 3 ⟨rfl,rfl⟩
  have premise : ∀ x, x = 15 → adequate mechanism.uses 15 (fun _ => True) x := by
    rintro _ rfl _
    exact sound (.given ⟨rfl,trivial⟩)
  exact repeated ground operation (evidence _ _) seen (by decide)
    (fun _ yes => .inr (yes.resolve_left (by decide))) dating (fun _ => 0)
    (aligned 12 (by decide)) (aligned 39 (by decide)) SourceClosureTests.access premise
    (fun k => link (by unfold active; decide) (.given rfl))

end Tests
end Ethica.Proofs.II.ReflectedConsequence
