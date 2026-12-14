import Ethica.Proofs.RenamedQuestions

namespace Ethica.Proofs.II.ObservedIdentity
open I I.Determination I.Cancellation JointFoundation
open BodilyJudgment ModeIdentity SharedSource AnswerOrder RenamedQuestions
open PrivationTests (viewer)

/-- Keep the input graph, source answers and supply check. At a mode
replay the recorded exercise for the remaining keys. Declared inputs
may now be redundant. Every causal edge still has a sensitive key. -/
noncomputable def replay : Mechanism F Act Key Value where
  test := test
  enabled := mechanism.enabled
  uses := reads
  causal := mechanism.causal
  answer g x k u :=
    if x = 0 then mechanism.answer g x k u else
      match k with
      | .check => mechanism.answer g x k u
      | _ => test (output true x) k
  localAnswer := by
    intro g x k u v same
    have eq := mechanism.localAnswer g x k u v same
    rw [eq]

theorem check (x : Nat) (u : Inputs) :
    replay.answer 0 x .check u = answer x .check u ∧
    replay.answer 0 x .name u = answer x .name u := by
  by_cases zero : x = 0
  · subst x; exact ⟨rfl,rfl⟩
  simp [replay,zero,mechanism,answer,test,output]

theorem active (i x a) (hit : series.acts i x a) :
    Fits series replay i x a := by
  intro k
  have eq := ((law i x a).mp hit).2 k
  by_cases zero : x = 0
  · subst x; exact eq
  have day := hit.1.resolve_left zero
  have same : a = output true x := (show a = output i.2 x from hit.2).trans (by rw [day])
  cases k with
  | check => exact eq.trans (check _ _).1.symm
  | _ => simp [replay,zero,same]

theorem exercise : DatedExercise dates series replay := by
  refine ⟨?_,BodilyJudgment.work.supply,BodilyJudgment.work.dates,separate,?_,
    BodilyJudgment.work.stop⟩
  · intro i x a
    refine ⟨fun hit => ⟨trivial,active _ _ _ hit⟩,?_⟩
    rintro ⟨_,h⟩
    have valid : supplied x (Readout series mechanism i) := by
      apply Classical.byContradiction
      intro no
      obtain ⟨c,n⟩ := check x (Readout series mechanism i)
      have eq := ((h .name).trans n).symm.trans ((h .check).trans c)
      simp [answer,no] at eq
    have yes := (available i x).mp valid
    have actual := active i x (output i.2 x) ⟨yes,rfl⟩
    exact ⟨yes,separate _ _ (fun k => (h k).trans (actual k).symm)⟩
  intro i x a hit
  by_cases zero : x = 0
  · subst x
    exact BodilyJudgment.work.ready _ _ _ hit
  refine ⟨a,fun k => (active _ _ _ hit k).trans ?_⟩
  apply replay.localAnswer
  intro y j use v
  have ne : y ≠ x := by
    rintro rfl
    exact Nat.lt_irrefl _ (use.1.resolve_left zero).2
  exact (and_iff_right ne).symm

theorem effectiveReplay : Effective replay := by
  intro y x edge
  by_cases zero : x = 0
  · subst x; exact effective y 0 edge
  have yes := (available (true,true) x).mpr (.inr rfl)
  have no : ¬ supplied x (remove y) := by
    rintro (bad|all)
    · exact zero bad
    obtain ⟨_,ne,_⟩ := all y edge
    exact ne rfl
  refine ⟨.name,.check,0,rooted,live,remove y,fun z j ne =>
    funext fun a => propext (and_iff_right ne).symm,?_⟩
  change replay.answer 0 x .check live ≠ replay.answer 0 x .check (remove y)
  rw [(check _ _).1,(check _ _).1]
  change supplied x live at yes
  simp [answer,yes,no]

/-- The check reads availability, not the numerical identity of the
reported names. Exactly the same incoming causes suffice. -/
theorem criterion (r : Reading F) : Paired r replay ↔ Incoming r := by
  refine ⟨fun h => incoming h effectiveReplay,?_⟩
  intro copy g rt x k u v
  have zero := (shift copy).1
  have source := rooted.1.2 g rt.1.1.1
  subst g
  by_cases base : x = 0
  · subst x
    have same (t : Inputs) : replay.answer 0 0 k (pull r.idea t) = replay.answer 0 0 k t := by
      apply replay.localAnswer
      intro y j use z
      have eq : y = 0 := use.1.resolve_right (fun h => h.1 rfl)
      simp [pull,eq,zero]
    rw [same,same,zero]
  have pos : r.idea x ≠ 0 := by
    intro eq
    have back := congrArg r.object (eq.trans zero.symm)
    rw [r.faithful,r.faithful] at back
    exact base back
  have ready (t : Inputs) : supplied x (pull r.idea t) ↔ supplied (r.idea x) t := by
    refine ⟨fun left => .inr (fun y edge => ?_),fun right => .inr fun y edge => ?_⟩
    · obtain ⟨z,rfl,h⟩ := (copy _ _).mp edge
      exact left.resolve_left base z h
    exact right.resolve_left pos _ ((copy _ _).mpr ⟨y,rfl,edge⟩)
  cases k with
  | check =>
    rw [(check _ _).1,(check _ _).1,(check _ _).1,(check _ _).1]
    by_cases l : supplied (r.idea x) u <;> by_cases h : supplied (r.idea x) v <;>
      simp [answer,ready,l,h]
  | _ => simp [replay,base,pos]

/-- Keep the named mind at 15 and the extended body at 4. Translate
positive individuals by their difference. Omitted names retain their
old aspect, except that the source is named under thought. -/
def move (x : Nat) := if x = 0 then 0 else x+11

def designation : Ideas F where
  thought := literal.thought
  extension := literal.extension
  distinct := literal.distinct
  idea := move
  object x := x-11
  faithful x := by unfold move; split <;> omega
  aspect x := if x = 0 ∨ 11 < x then literal.thought else PrivationTests.sight.aspect x
  thinking x := by
    have yes : move x = 0 ∨ 11 < move x := by unfold move; split <;> omega
    simp [yes]

abbrev shifted := named designation

theorem copy : Incoming shifted := by
  intro u x
  change (u = 0 ∨ (move x ≠ 0 ∧ move x < u)) ↔
    ∃ z, move z = u ∧ (z = 0 ∨ (x ≠ 0 ∧ x < z))
  constructor
  · rintro (rfl|h)
    · exact ⟨0,rfl,.inl rfl⟩
    refine ⟨u-11,?_⟩
    unfold move at *
    split at h <;> split <;> omega
  rintro ⟨z,rfl,h⟩
  unfold move
  split <;> split <;> omega

theorem anchors :
    designation.aspect viewer.body = designation.extension ∧
    shifted.idea viewer.body = viewer.mind ∧
    (∀ x, IdentitySynthesis.shared.express x (designation.aspect x)) ∧
    (∀ x w t, dates.present (shifted.idea x) w t ↔ dates.present x w t) ∧
    (∀ r : Reading F, Incoming r → r.idea 4 = 15 → r.idea 2 = 13) := by
  refine ⟨viewer.extended,rfl,?_,?_,?_⟩
  · intro x
    change IdentitySynthesis.expresses x (if x = 0 ∨ 11 < x then literal.thought
      else PrivationTests.sight.aspect x)
    split
    · exact .inr rfl
    exact .inl (.inr rfl)
  · intro x w t
    change (move x = 0 ∨ t = true) ↔ x = 0 ∨ t = true
    apply or_congr _ Iff.rfl
    unfold move
    split <;> omega
  intro r all h
  have a := (shift all).2 3
  have b := (shift all).2 1
  change r.idea 4 = r.idea 1 + 3 at a
  change r.idea 2 = r.idea 1 + 1 at b
  omega

theorem contrast :
    (∀ i, Readout series replay i = Readout series mechanism i) ∧
    DatedExercise dates series replay ∧ Effective replay ∧
    Parallel shifted ∧ Paired shifted replay ∧
    shifted.idea viewer.body ≠ viewer.body ∧
    ¬ ∃ e, Compare shifted e mechanism := by
  have diff : shifted.idea viewer.body ≠ viewer.body := by decide
  exact ⟨fun _ => rfl,exercise,effectiveReplay,(bilateral.contents _).2.1,
    (criterion _).mpr copy,diff,fun pair => diff ((RenamedQuestions.identity _).mp pair _)⟩

end Ethica.Proofs.II.ObservedIdentity
