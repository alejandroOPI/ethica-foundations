import Ethica.Proofs.ObservedIdentity

namespace Ethica.Proofs.II.LiteralAudit
open I JointFoundation ModeIdentity SharedSource AnswerOrder BodilyJudgment
open RenamedQuestions ObservedIdentity
open PrivationTests (viewer sight sun)

theorem noNames (i : Ideas F) (body : i.aspect 4 = i.extension) :
    ¬ ∃ p, Compare (named i) p mechanism := by
  intro yes
  exact ModeIdentity.distinctNames i body ((RenamedQuestions.identity _).mp yes 4)

theorem noSight (r : Reading F) (copy : Incoming r) (mind : r.idea 4 = 15) :
    ¬ viewer.sees (r.idea 2) ∧ r.idea 7 = 18 ∧ r.idea 8 = 19 ∧
      r.idea 0 = 0 ∧ Substance F (r.idea 0) := by
  have at2 := anchors.2.2.2.2 r copy mind
  have t := shift copy
  have h4 := t.2 3
  have h7 := t.2 6
  have h8 := t.2 7
  change r.idea 4 = r.idea 1 + 3 at h4
  change r.idea 7 = r.idea 1 + 6 at h7
  change r.idea 8 = r.idea 1 + 7 at h8
  refine ⟨?_,?_,?_,t.1,t.1.symm ▸ rooted.1.1.1⟩
  · rw [at2]
    exact (by decide : (13 : Nat) ≠ 9)
  · omega
  · omega

theorem noEquality :
    Paired shifted replay ∧
    replay.answer 0 4 .name (pull shifted.idea live) ≠
      replay.answer 0 (shifted.idea 4) .name live ∧
    (output true 8).reply ∧ ¬ (output true (shifted.idea 8)).reply := by
  refine ⟨(criterion _).mpr copy,?_,?_,?_⟩
  · intro eq
    exact (by decide : (4 : Nat) ≠ 15) (Sum.inl.inj eq)
  · exact .inr ⟨.inr ⟨by decide,by unfold Tests.higher; decide⟩,.inr rfl,
      congrArg Sum.inr (propext (iff_true_intro ⟨.inr ⟨by decide,by unfold Tests.higher; decide⟩,.inr rfl,rfl⟩))⟩
  · rintro (⟨no,_⟩|⟨edge,_⟩)
    · exact (by decide : (19 : Nat) ≠ 0) no
    exact (by decide : ¬ 19 < (15 : Nat)) (edge.resolve_left (by decide)).2

theorem unresponsive (q v : Nat) : ¬ LiteralVerdict.Responds replay q v := by
  rintro ⟨y,hit⟩
  have use := (III.EssentialInputs.necessary hit).2
  by_cases z : v = 0
  · subst v
    have edge := (III.EssentialInputs.necessary hit).1
    have hy : y = 0 := edge.resolve_right (fun e => e.1 rfl)
    subst y
    rcases use with ⟨_,bad⟩|bad
    · cases bad
    exact (by decide : (0 : Nat) ≠ viewer.mind) (congrArg Prod.fst bad)
  obtain ⟨g,_,u,w,_,ne⟩ := hit
  exact ne (by simp [replay,z])

abbrev sleeping := Readout series mechanism (true,false)
abbrev awake := Readout series mechanism (true,true)

theorem silentMismatch :
    Readout series replay (true,false) = sleeping ∧
    (¬ ∃ a, series.acts (true,false) 15 a) ∧
    replay.answer 0 15 (.report 8) sleeping ≠ mechanism.answer 0 15 (.report 8) sleeping := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨a,yes,_⟩
    exact Bool.false_ne_true (yes.resolve_left (by decide))
  · intro eq
    have liveReport : report 15 8 (labels true) :=
      ⟨.inr ⟨by decide,by unfold Tests.higher; decide⟩,.inr rfl,rfl⟩
    have silentReport : report 15 8 sleeping := (Sum.inr.inj eq).mp liveReport
    exact Bool.false_ne_true (((actual _ _ _ _).mp silentReport.2).1.resolve_left (by decide))


theorem reportsGone (p : Keys Nat Key) (q : Nat) (i : Bool × Bool) :
    ¬ report 15 q (translate shifted p (Readout series mechanism i)) := by
  rintro ⟨_,live⟩
  have tag := ((actual i (shifted.idea (sight.idea q))
    (p.send (sight.idea q) .name) (.inl (sight.idea 8))).mp live).2
  have diff : shifted.idea (sight.idea q) ≠ sight.idea 8 := by
    change move (3*q+3) ≠ 27
    unfold move
    split <;> omega
  cases h : p.send (sight.idea q) .name <;> simp [h,test,output] at tag
  all_goals exact diff tag

theorem onlyCheck (p : Keys Nat Key) (k : Key)
    (diff : mechanism.answer 0 15 k (translate shifted p sleeping) ≠
      mechanism.answer 0 15 k (translate shifted p awake)) : k = .check := by
  cases k with
  | check => rfl
  | name => exact (diff rfl).elim
  | report q =>
    exact (diff (congrArg Sum.inr (propext (iff_of_false
      (reportsGone p q (true,false)) (reportsGone p q (true,true)))))).elim
  | reply =>
    have no (u : Inputs) : ¬ reply 15 u := by
      rintro (⟨h,_⟩|⟨h,_⟩)
      · contradiction
      exact (Nat.lt_irrefl 15) (h.resolve_left (by decide)).2
    exact (diff (congrArg Sum.inr (propext (iff_of_false
      (no (translate shifted p sleeping)) (no (translate shifted p awake)))))).elim

theorem twoTables (p : Keys Nat Key) :
    ¬ ∀ k, (mechanism.answer 0 15 k (translate shifted p sleeping) =
      mechanism.answer 0 15 k (translate shifted p awake) ↔
      mechanism.answer 0 (shifted.idea 15) (p.send 15 k) sleeping =
      mechanism.answer 0 (shifted.idea 15) (p.send 15 k) awake) := by
  intro paired
  have only (k : Key) (diff : mechanism.answer 0 26 k sleeping ≠
      mechanism.answer 0 26 k awake) : k = p.send 15 .check := by
    have single := onlyCheck p (p.back 15 k) (fun eq => diff (by
      have e := (paired _).mp eq
      rw [p.right] at e
      exact e))
    exact (p.right 15 k).symm.trans (congrArg (p.send 15) single)
  have c : Key.check = p.send 15 .check := by
    apply only
    have no : ¬ supplied 26 sleeping := fun yes =>
      Bool.false_ne_true (((available _ _).mp yes).resolve_left (by decide))
    have yes : supplied 26 awake := (available _ _).mpr (.inr rfl)
    simp [mechanism,answer,no,yes]
  have m : Key.report 8 = p.send 15 .check := by
    apply only
    intro eq
    have yes : report 26 8 awake :=
      ⟨.inr ⟨by decide,by unfold Tests.higher; decide⟩,(actual _ _ _ _).mpr ⟨.inr rfl,rfl⟩⟩
    have no : report 26 8 sleeping := (Sum.inr.inj eq).mpr yes
    exact Bool.false_ne_true (((actual _ _ _ _).mp no.2).1.resolve_left (by decide))
  cases c.trans m.symm


theorem sourceRecord (i j : Bool × Bool) (k : Key) :
    Readout series mechanism i 0 k = Readout series mechanism j 0 k := by
  have out (t : Bool) : output t 0 = output true 0 := by
    have rep (u : Bool) (q) : ¬ report 0 q (labels u) := by
      rintro ⟨h,_⟩
      have impossible := h.resolve_right (fun no => no.1 rfl)
      change 3*q+3 = 0 at impossible
      omega
    have says (u : Bool) : reply 0 (reports u) := .inl ⟨rfl,.inl rfl,rfl⟩
    apply separate
    intro c
    cases c <;> simp [test,output,rep,says]
  funext a
  apply propext
  rw [actual,actual,out i.2,out j.2]
  exact and_congr (iff_of_true (.inl rfl) (.inl rfl)) Iff.rfl

/-- Only consult tables at which the actor at the left is active.
Any fixed-source reading and any key permutations pass then. -/
theorem activeOnly (r : Reading F) (fixed : r.idea 0 = 0) (p : Keys Nat Key)
    (x : Nat) (k : Key) (i j : Bool × Bool)
    (hi : dates.present x i.1 i.2) (hj : dates.present x j.1 j.2) :
    (mechanism.answer 0 x k (translate r p (Readout series mechanism i)) =
      mechanism.answer 0 x k (translate r p (Readout series mechanism j)) ↔
      mechanism.answer 0 (r.idea x) (p.send x k) (Readout series mechanism i) =
      mechanism.answer 0 (r.idea x) (p.send x k) (Readout series mechanism j)) := by
  by_cases zero : x = 0
  · subst x
    rw [fixed]
    apply iff_of_true
    · apply mechanism.localAnswer
      intro y a use z
      have eq : y = 0 := use.1.resolve_right (fun no => no.1 rfl)
      simp only [translate,eq,fixed,sourceRecord i j]
    · apply mechanism.localAnswer
      intro y a use z
      have eq : y = 0 := use.1.resolve_right (fun no => no.1 rfl)
      simp only [eq,sourceRecord i j]
  have same : i.2 = j.2 := (hi.resolve_left zero).trans (hj.resolve_left zero).symm
  have eq : Readout series mechanism i = Readout series mechanism j := by
    funext y a z
    apply propext
    rw [actual,actual]
    simp only [dates,same]
  simp [eq]

theorem translationOutside (p : Keys Nat Key) (i : Bool × Bool) :
    translate shifted p awake ≠ Readout series mechanism i := by
  let k := p.back 4 .name
  intro eq
  have got : translate shifted p awake 4 k (.inl 15) := by
    unfold translate k
    rw [p.right]
    exact (actual _ _ _ _).mpr ⟨.inr rfl,rfl⟩
  rw [eq] at got
  have bad := ((actual _ _ _ _).mp got).2
  cases h : k <;> simp [h,test,output] at bad


def exchange : Key → Key
  | .reply => .name
  | .name => .reply
  | k => k

def swap : Keys Nat Key :=
  ⟨fun _ => exchange,fun _ => exchange,by intro _ k; cases k <;> rfl,
    by intro _ k; cases k <;> rfl⟩

theorem notEveryPermutation : ¬ Compare literal swap mechanism := by
  intro h
  have h7 := (LiteralVerdict.site 15 7 7).mpr ⟨rfl,rfl,by decide,by decide⟩
  exact (III.EssentialInputs.necessary (forward h h7)).2

end Ethica.Proofs.II.LiteralAudit
