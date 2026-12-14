import Ethica.Proofs.EndeavourTests
import Ethica.Proofs.TruthTests
import Ethica.Proofs.Arrangement

namespace Ethica.Proofs.II.ParallelTests

open I I.Witness PartII

/-- The two positive causal chains run down by twos. Zero causes all
things. The switch adds a conceptual requirement of the even numbers
to every odd mode, without changing a single cause. -/
def extra (cross : Bool) (x y : Nat) :=
  (y < x ∧ x % 2 = y % 2) ∨ (cross = true ∧ y % 2 = 1 ∧ x % 2 = 0)

def lanes (cross : Bool) : Frame Nat Nat Bool := { Tests.world (extra cross) with
  cause := fun x y => x = 0 ∨ (y ≠ 0 ∧ x = y+2) }

def ideas (cross) : Ideas (lanes cross) where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := V.presentation.idea
  object := V.presentation.object
  faithful := V.presentation.faithful
  aspect := V.presentation.aspect
  thinking := V.presentation.thinking

theorem recursiveRule (cross) : LocalRule (lanes cross) := by
  intro x y
  simp only [lanes,Tests.world,extra]
  constructor
  · intro h
    by_cases direct : x = 0 ∨ (y ≠ 0 ∧ x = y+2)
    · exact Or.inl direct
    · exact Or.inr ⟨y+2,by omega,by cases cross <;> simp_all only [Bool.false_eq_true, false_and, true_and, or_false] <;> omega⟩
  · rintro (now | ⟨z,step,inheritance⟩) <;> cases cross <;> simp_all only [Bool.false_eq_true, false_and, true_and, or_false] <;> omega

theorem groundLanes (cross) : Ground (lanes cross) := by
  have h := Tests.soundWorld (extra cross)
  refine ⟨h.classification,fun x y edge => (recursiveRule cross x y).mpr (.inl edge),
    h.existing,⟨(sourceAccount _ 0 (fun w _ => w = true)
      (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩,?_,
    h.unity,h.fixed,h.abundant,h.joint,h.endowed⟩
  exact Discernible.substances (Witness.labelTests rfl)

def productive (cross) : Production (lanes cross) where
  express := production.express
  articulate x _ _ _ := production.articulate x 0 sub (Or.inr rfl)
  efficacy _ _ _ s _ _ := Or.inl ((s.2 0 (Or.inl rfl)).symm)

theorem parity {cross x y} (path : Path (lanes cross).cause x y) :
    x = 0 ∨ (y ≠ 0 ∧ y < x ∧ x % 2 = y % 2) := by
  induction path with
  | edge edge => simp only [lanes] at edge; omega
  | step edge _ ih => simp only [lanes] at edge; omega

theorem ends : NoDeferral (lanes false) := by
  rintro ⟨x,ys,chain⟩
  have bounds (n) : ys n < x ∧ ys (n+1) = ys n + 2 := by
    have h := chain n
    have next := chain (n+1)
    simp only [lanes,Tests.world,extra,Bool.false_eq_true,false_and,or_false] at h next
    omega
  have lower (n) : n ≤ ys n := by
    induction n with
    | zero => omega
    | succ n ih => have := bounds n; omega
  exact (Nat.not_lt_of_ge (lower x)) (bounds x).1

/-- Parallelism of paths need not match immediate edges, and does
not require the causal order on modes to be well founded. -/
theorem longChains :
    Ground (lanes false) ∧ LocalRule (lanes false) ∧ NoDeferral (lanes false) ∧
    (∀ n, (lanes false).cause (2*(n+1)+1) (2*n+1)) ∧
    IdeaOrder (lanes false) (ideas false) ((ideas false).idea 5) ((ideas false).idea 1) ∧
    ¬ (lanes false).cause 5 1 ∧
    (∀ x y, Path (lanes false).cause x y ↔
      Path (IdeaOrder (lanes false) (ideas false)) ((ideas false).idea x) ((ideas false).idea y)) := by
  refine ⟨groundLanes _,recursiveRule _,ends,fun n => Or.inr ⟨by omega,by omega⟩,
    ?_,by change ¬ (5 = 0 ∨ (1 ≠ 0 ∧ 5 = 1+2)); decide,
    localParallel _ (recursiveRule _) ends⟩
  simp only [IdeaOrder,Ideas.faithful,lanes,Tests.world,extra]
  decide

/-- Even a productive, grounded model obeying the recursive equation
can have a requirement that survives at every stage of a regress. -/
theorem endless :
    Ground (lanes true) ∧ LocalRule (lanes true) ∧ ¬ NoDeferral (lanes true) ∧
    (∃ g, Root (lanes true) g ∧ ∀ x, (lanes true).cause g x ∧ (lanes true).inside x g) ∧
    Path (IdeaOrder (lanes true) (ideas true)) ((ideas true).idea 2) ((ideas true).idea 1) ∧
    ¬ Path (lanes true).cause 2 1 ∧
    (∀ s : Draft (lanes true), ∀ n, s.form n 1 (· ≠ 2)) ∧
    ¬ FiniteAnalysis (lanes true) (fun _ => True) := by
  have need : (lanes true).needs 1 2 := Or.inr ⟨by decide,Or.inr ⟨rfl,rfl,rfl⟩⟩
  have no : ¬ Path (lanes true).cause 2 1 := fun path =>
    (by decide : ¬ (2 = 0 ∨ (1 ≠ 0 ∧ 1 < 2 ∧ 2 % 2 = 1 % 2))) (parity path)
  refine ⟨groundLanes _,recursiveRule _,?_,I.p18 (groundLanes _) (productive _),.edge ?_,no,
    fun s n => Classical.byContradiction fun miss => no (detectedPath s ⟨n,miss⟩),
    fun ok => no (fullAnalysis.mp ok _ _ need)⟩
  · intro stop
    obtain ⟨ys,_,chain⟩ := deferred (recursiveRule true) need (fun hit => no (detectedPath _ hit))
    exact stop ⟨2,ys,chain⟩
  · simpa only [IdeaOrder,Ideas.faithful] using need

theorem evenOnly : FiniteAnalysis (lanes true) (fun t => t % 2 = 0) := by
  have clean {t y} (even : t % 2 = 0) (used : Involves (lanes true) t y) : y % 2 = 0 := by
    induction used with
    | self => exact even
    | via edge _ ih =>
      apply ih
      simp only [lanes,Tests.world,extra] at edge
      omega
  refine ⟨fullDraft _,fun t ht y used x need => ?_⟩
  have even := clean ht used
  have step : (lanes false).needs y x := by
    simp only [lanes,Tests.world,extra] at need ⊢
    omega
  have path := fullAnalysis.mp (analysisOfLocal (recursiveRule false) ends) x y step
  exact pathDetected (f := lanes true) path

theorem restrictedImages :
    ¬ FiniteAnalysis (lanes true) (fun _ => True) ∧
    (∀ x y, y ∈ [2,4] →
      (Path (IdeaOrder (lanes true) (ideas true)) ((ideas true).idea x) ((ideas true).idea y) ↔
       Path (lanes true).cause x y)) ∧ Path (lanes true).cause 6 2 := by
  refine ⟨endless.2.2.2.2.2.2.2,V.p1 (groundLanes _).cognition _ _
    (narrowAnalysis evenOnly ?_),.step (middle := 4) (Or.inr ⟨by decide,rfl⟩)
      (.edge (Or.inr ⟨by decide,rfl⟩))⟩
  intro y mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> rfl

/-- One pointless detour can be repeated indefinitely even though
another route reaches the required ingredient. -/
theorem optionalDelay :
    LocalRule frame ∧ ¬ NoDeferral frame ∧ FiniteAnalysis frame (fun _ => True) := by
  refine ⟨?_,?_,fullAnalysis.mpr III.EndeavourTests.back⟩
  · intro x y
    constructor
    · rintro (rfl | ne)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨y+1,Or.inr ⟨ne,Or.inl rfl⟩,Or.inr (Nat.succ_ne_zero _)⟩
    · rintro (direct | ⟨z,edge,need⟩)
      · exact ground.cognition _ _ direct
      · rcases edge with eq | h
        · subst z
          exact Or.inl (sub.2 _ need)
        · exact Or.inr h.1
  · intro stop
    apply stop
    refine ⟨9,fun n => n%2+1,fun n => ?_⟩
    simp only [frame]
    omega

/-- Even with the extra requirement, only the reverse of II.7 fails.
The attribution of the absent mode survives and there are infinitely
many different ideas. A date, if imposed, can be wrong. -/
def calendar : Scope (lanes true) Bool where
  present := scope.present
  direct := scope.direct
  via := fun y x => 2 ≤ x ∧ y = x+2

theorem falseDate :
    ¬ FiniteAnalysis (lanes true) (fun _ => True) ∧
    ¬ calendar.present 2 true false ∧
    (∃ g, Root (lanes true) g ∧ Included (productive true) (ideas true) g 2 ∧
      ManyWays (ExpressedIdeas (productive true) (ideas true) ((ideas true).idea g))
        ((lanes true).has g)) ∧
    ¬ AccurateDates (ideas true) calendar (fun _ _ _ => True) := by
  obtain ⟨g,r,_,many,all,_⟩ := byExpression (groundLanes true) (productive true) (ideas true)
    calendar (fun _ _ _ => True)
  have gap : ¬ calendar.present 2 true false := by change ¬ (2 ≤ 1 ∨ false = true); decide
  exact ⟨endless.2.2.2.2.2.2.2,gap,⟨g,r,all _,many (growthOfDistinctive privateEffects)⟩,
    fun correct => gap (correct _ _ _ trivial)⟩

def stray (y : Nat) (w t : Bool) := Tests.dating.dated y w t ∨ y = 11

theorem strayDate :
    AccurateDates V.presentation scope stray ∧
    ¬ (∀ y w t, stray y w t → scope.present (V.presentation.object y) w t) ∧
    (∃ g, Root frame g ∧ ∀ x w t, ¬ scope.present x w t →
      Included production V.presentation g x ∧ ¬ stray (V.presentation.idea x) w t) := by
  have actual : AccurateDates V.presentation scope stray := by
    rintro x w t (yes | eq)
    · simpa only [Ideas.faithful] using Tests.dating.sound _ _ _ yes
    · change 3*x+3 = 11 at eq
      omega
  obtain ⟨g,r,_,_,_,cost⟩ := byExpression ground production V.presentation scope stray
  refine ⟨actual,?_,g,r,cost.mp actual⟩
  intro sound
  have bad := sound 11 true false (.inr rfl)
  exact (by decide : ¬ (2 ≤ 1 ∨ false = true)) bad

theorem distinct (cross) : DistinctPasts (lanes cross) := by
  have conflict (x y) (lt : x < y)
      (same : ∀ z, Path (lanes cross).cause z x ↔ Path (lanes cross).cause z y) : False := by
    by_cases zero : x = 0
    · have := parity ((same (y+2)).mpr (.edge (Or.inr ⟨by omega,rfl⟩)))
      omega
    · have := parity ((same (x+2)).mp (.edge (Or.inr ⟨zero,rfl⟩)))
      omega
  intro x y same
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · exact (conflict x y lt same).elim
  · exact eq
  · exact (conflict y x gt (fun z => (same z).symm)).elim

def evenContent (y x : Nat) := (ideas true).object y % 2 = 0 ∧ ParallelContent (ideas true) y x

theorem restrictedTruth :
    ¬ FiniteAnalysis (lanes true) (fun _ => True) ∧
    evenContent 11 2 ∧ (¬ ∃ x, (ideas true).idea x = 11) ∧
    ∃ g, Root (lanes true) g ∧ ∀ y x, evenContent y x →
      (lanes true).inside y g ∧ (ideas true).object y = x := by
  refine ⟨endless.2.2.2.2.2.2.2,⟨rfl,decodedPast _ (groundLanes _) evenOnly 11 rfl⟩,?_,
    identityReport _ (groundLanes _) (distinct _) evenContent
      (narrowAnalysis evenOnly ?_) (fun _ _ hit => hit.2)⟩
  · rintro ⟨x,eq⟩
    change 3*x+3 = 11 at eq
    omega
  · rintro _ ⟨y,x,hit,rfl⟩
    exact hit.1

end Ethica.Proofs.II.ParallelTests
