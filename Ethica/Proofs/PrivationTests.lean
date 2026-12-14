import Ethica.Proofs.Correction
import Ethica.Proofs.TruthTests

namespace Ethica.Proofs.II.PrivationTests

open I Tests

def sight : Ideas (world higher) := { coding higher with
  extension := 2
  distinct := by change (0 : Nat) ≠ 2; decide }

def book {S K : Type} (value : S → K → Nat) : EvidenceBook sight S K :=
  ⟨fun s k => sight.idea (value s k),value⟩

theorem faithfulBook {S K : Type} (value : S → K → Nat) : (book value).Parallel := by
  have all := (fullAnalysis (f := world higher)).mpr (explains higher)
  refine ⟨noTwins,narrowAnalysis all (fun _ _ => trivial),?_⟩
  intro s k
  have eq := decodedPast sight (soundWorld _) all (sight.idea (value s k)) trivial
  rw [sight.faithful] at eq
  exact eq

/-- The body (4) and an external body (5) both contribute to
affection 2. The constitutive idea is 15 and the image is 9. -/
def viewer : Mind sight where
  subject := 4
  body := 4
  now := true
  event x e := e = if x = 4 then 2 else 1
  sees y := y = 9
  act y := y = 15
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨15,rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by rintro _ rfl ne; exact (ne rfl).elim
  focus := by intro z eq; change 3*z+3 = 15 at eq; omega
  transient := ⟨false,by change ¬ (4 = 0 ∨ false = true); decide⟩
  localize e eq _ := by change e = 2 at eq; subst e; rfl
  occurrence _ _ _ := Or.inr rfl
  discriminate x ne := ⟨1,by simp [ne],by change ¬ ((6 : Nat) = 9); decide⟩
  extended := rfl

/-- The first entry reports the same affection at either distance.
The second supplies an independent measurement. -/
def readings (near measure : Bool) : Nat := if measure then (if near then 8 else 7) else 2
abbrev sun := book readings
def close (s : Bool) := s = true
def unaided (stock : Bool → Prop) := ∀ k, stock k → k = false
def both (_ : Bool → Prop) := True
def image (y : Nat) := y = 9

theorem error : sun.mistaken unaided image false close false := by
  apply ((exclusionReport sun (soundWorld _) (faithfulBook _) unaided image false close false).2.1).mpr
  refine ⟨rfl,Bool.false_ne_true,fun stock allowed => ⟨true,?_,rfl⟩⟩
  intro k read
  rw [allowed _ read]
  rfl

theorem informed : sun.excluded both close false := by
  refine ⟨(· = true),trivial,?_⟩
  intro t agrees yes
  change t = true at yes
  subst t
  exact (by decide : (7 : Nat) ≠ 8) (agrees true rfl)

theorem noImage :
    sun.missing unaided close false ∧
    ¬ sun.mistaken unaided (fun _ => False) false close false ∧
    sun.assents unaided image false close true ∧
    ¬ sun.mistaken unaided image false close true :=
  ⟨((exclusionReport sun (soundWorld _) (faithfulBook _) unaided image false close false).2.1.mp error).2.2,
    fun bad => bad.1.1,sun.correctAppearance (soundWorld _) (faithfulBook _) _ _ _ _ rfl rfl,
    fun bad => bad.2 rfl⟩

def entry (n e : Nat) := n = 0 ∧ e = 2

theorem afterLearning (days : Nat) :
    viewer.sees (sun.idea false false) ∧
    (∀ j, j ≤ days → Appears viewer entry (fun _ _ => False) j 5) ∧
    ¬ sun.assents both image false close false ∧
    ∃ stock, both stock ∧ ¬ unaided stock ∧ sun.licenses false stock (fun t => ¬ close t) := by
  have contact : (world higher).cause viewer.body 2 ∧ (world higher).cause 5 2 :=
    ⟨Or.inr ⟨by decide,by change 2 < 4; decide⟩,Or.inr ⟨by decide,by change 2 < 5; decide⟩⟩
  have result := IV.stillAppears sun (soundWorld _) false false viewer entry (fun _ _ => False)
    (start := 0) ⟨rfl,rfl⟩ rfl contact days (fun _ _ => id) rfl unaided both close error informed
  simp only [Nat.zero_add] at result
  exact result

/-- Separate test of a physical loss. The external input 24
differs between the two trials. Its truth status does not. -/
def dates : Scope (world higher) Bool where
  present x w t := x ≠ 9 ∨ t = false ∨ w = true
  direct _ _ := False
  via := (world higher).cause

def nature (x : Nat) (w : Bool) := x = 24 ∧ w = false

theorem openEnd : OpenDuration dates nature 9 false true := by
  intro w _
  exact ⟨true,by simp [nature],Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩

theorem contentMatters :
    Loss dates 9 false false true ∧
    (∀ k, sun.correct false k) ∧
    IV.removalBy sun dates nature false false true false (sun.about false) ∧
    ¬ IV.removalBy sun dates nature false false true false (sun.correct false) := by
  have here : dates.present 9 false false := Or.inr (Or.inl rfl)
  have exclusion := IV.correctionStock sun (soundWorld _) (faithfulBook _) dates nature false false true false
    unaided image close error here openEnd
  refine ⟨⟨here,by simp [dates]⟩,sun.positiveTruth (soundWorld _) (faithfulBook _) _,?_,exclusion.2.2⟩
  refine ⟨(· = 7),⟨true,rfl⟩,?_⟩
  intro k test v _ _ same
  have eq : k = true := by cases k <;> first | rfl | exact absurd test (by change (2 : Nat) ≠ 7; decide)
  subst k
  have read : nature 24 false = nature 24 v := same 24 rfl
  have no : v = false := (Eq.mp read ⟨rfl,rfl⟩).2
  subst v
  change ¬ dates.present 9 false true
  simp [dates]

/-- An infinite record with at most one marked entry. Slot zero
always holds the image. Any bounded search can miss the mark. -/
def row (s : Option Nat) (k : Nat) := if (some k) = s.map Nat.succ then 7 else 2
abbrev infinite := book row
def finite (stock : Nat → Prop) := ∃ n, ∀ k, stock k → k ≤ n
def marked (s : Option Nat) := s ≠ none

theorem undecided : infinite.missing finite marked none := by
  rintro stock ⟨n,limit⟩
  refine ⟨some n,?_,by simp [marked]⟩
  intro k read
  have ne : k ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (limit k read))
  change row none k = row (some n) k
  simp [row,ne]

theorem whole : PartII.Determines infinite.about marked := by
  have sep (s : Option Nat) : marked s ↔ ∃ k, infinite.about s k = 7 := by
    cases s with
    | none => simp [marked,infinite,book,row]
    | some n => exact ⟨fun _ => ⟨n+1,by simp [infinite,book,row]⟩,fun _ => by simp [marked]⟩
  intro s t same
  exact propext ((sep s).trans (by rw [same,← sep t]))

theorem everyFiniteCheck :
    PartII.Determines infinite.about marked ∧
    infinite.mistaken finite image 0 marked none ∧
    ¬ infinite.isolates finite none ∧ ¬ infinite.unresolved marked none ∧
    ¬ infinite.mistaken (fun _ => True) image 0 marked none := by
  have no : ¬ infinite.unresolved marked none := by
    rintro ⟨t,eq,yes⟩
    exact (Eq.mpr (whole none t eq) yes) rfl
  have fail := (exclusionReport infinite (soundWorld _) (faithfulBook _) finite image 0 marked none).2.1
  have ok := (exclusionReport infinite (soundWorld _) (faithfulBook _) (fun _ => True) image 0 marked none).2.2
  exact ⟨whole,fail.mpr ⟨rfl,fun bad => bad rfl,undecided⟩,
    fun full => no ((infinite.isolationIff finite none).mp full marked undecided),no,
    fun bad => ok (infinite.fullStock _ trivial _) bad whole⟩

theorem unsupported :
    infinite.unopposed finite marked (fun _ => True) ∧
    ¬ ∃ t, infinite.about none = infinite.about t ∧ True = marked t := by
  have no := everyFiniteCheck.2.2.2.1
  refine ⟨?_,fun ⟨t,eq,yes⟩ => no ⟨t,eq,Eq.mp yes trivial⟩⟩
  intro s
  apply (infinite.noExclusion (soundWorld _) (faithfulBook _) finite _ s).mpr
  intro stock small
  cases s with
  | none =>
    obtain ⟨t,same,yes⟩ := undecided stock small
    exact ⟨t,same,eq_true yes⟩
  | some n => exact ⟨some n,fun _ _ => rfl,eq_true (by simp [marked])⟩

namespace Private

open I.Unobserved

/-- Event idea 9 reads from the constitutive idea 15. Every
test there has another input three places further back. -/
def links (a b : Nat × Unit) :=
  (b.1 = 9 ∧ a.1 = 15) ∨ (15 ≤ b.1 ∧ a.1 = b.1+3)

theorem causal (a b) (edge : links a b) : (world higher).cause a.1 b.1 := by
  unfold links at edge
  exact Or.inr ⟨by omega,show b.1 < a.1 from by omega⟩

def production : Production (world higher) where
  express := Tests.products.express
  articulate x _ _ _ := ⟨V.channel x,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (sole _ sub)

noncomputable def ground := Classical.choose (I.root (soundWorld higher))
theorem atRoot : Root (world higher) ground := Classical.choose_spec (I.root (soundWorld higher))

def off (_ : Nat × Unit) := False
def seen (p : Nat × Unit) := p.1 = 15
abbrev rules := propagate links off causal
noncomputable abbrev trials := histories links off atRoot

theorem chain : escapes links off (9,()) := by
  refine ⟨fun n => (if n = 0 then 9 else 12+3*n,()),rfl,fun n => ⟨?_,id⟩⟩
  simp only [links]
  split <;> split <;> omega

theorem enough : Covers rules.uses (fun k => k.1 = viewer.mind ∧ seen k) 9 := by
  intro c start path
  have step : links (c 1) (c 0) := path 0
  have next : (c 1).1 = 15 := by unfold links at step; omega
  exact ⟨1,next,next⟩

def answer (r : Bool → Nat) := r true = 8

theorem measurement :
    (∃ u v, close u ≠ close v) ∧ PartII.Determines sun.about close ∧
    ∀ w, answer (sun.about w) = close w := by
  have available : sun.unopposed both close answer := by
    rintro w ⟨stock,_,no⟩
    apply sun.justified (soundWorld _) (faithfulBook _) no
    cases w <;> simp [answer,sun,book,readings,close]
  have own : ∀ z, First viewer.toActivity z →
      PartII.Determines sun.about (fun w => record trials rules seen w z) := by
    intro z _ u v same
    have eq := congrFun same true
    change (if u then (8 : Nat) else 7) = (if v then 8 else 7) at eq
    cases u <;> cases v <;> simp_all
  have meaning : ExpressedAt trials (sight.idea 2) close := by
    refine ⟨fun a => a (),fun w a act => ?_⟩
    change a = bit links off w 9 at act
    rw [act]
    exact propext ⟨fun yes => ⟨yes,chain⟩,And.left⟩
  refine ⟨⟨false,true,fun eq => Bool.false_ne_true (Eq.mpr eq rfl)⟩,?_⟩
  exact II.completeReport sun (soundWorld _) (faithfulBook _) both
    (operation production links off causal atRoot) viewer seen close answer
    (sun.fullStock both trivial) available own meaning enough

end Private

end Ethica.Proofs.II.PrivationTests
