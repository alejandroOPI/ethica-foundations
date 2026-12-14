import Ethica.Proofs.IdeaInputsTests
import Ethica.Proofs.ConstitutiveActs
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.ConstitutiveActsTests
open I HumanEssence ConstitutiveActs

/-- 2 is the person. In the first family, idea 13 persists, idea
14 can lapse, and 5 is a dependent act. Idea 16 occurs just when
14 is missing in a living person. 18 has the same dates as 13. -/
def occurs (w x : Nat) :=
  x % 10 ≤ 1 ∨ (0 < w ∧ (x % 10 = 2 ∨ x % 10 = 3 ∨ x % 10 = 8)) ∨
  (2 ≤ w ∧ x % 10 = 4) ∨ (3 ≤ w ∧ x % 10 = 5) ∨ (w = 1 ∧ x % 10 = 6)

def model (bounds : Bool) : Frame Nat Nat Nat where
  inside := Witness.frame.inside
  needs := Witness.frame.needs
  cause := Witness.frame.cause
  common := Witness.frame.common
  holds := occurs
  has := Witness.frame.has
  limitedBy x y := bounds = true ∧ 2 ≤ x % 10 ∧ y ≠ 0 ∧ ¬ (x = 3 ∧ y = 4)

variable {b : Bool}

theorem foundation (b) : Ground (model b) where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨1,2,.inr (.inl ⟨by decide,.inl rfl⟩),fun _ sub => .inl (by rw [Witness.only sub.1]; decide)⟩
  reasons := ⟨(sourceAccount (model b) 0 occurs (fun _ => .inl rfl) (fun _ _ =>
    ⟨Or.inr,fun h => h.elim (by rintro rfl; exact .inl (by decide)) id⟩)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def products (b) : Production (model b) where
  express x a := x = 0 ∨ a = 0
  articulate _ _ _ _ := ⟨0,.inr rfl⟩
  efficacy _ _ _ s _ _ := .inl (Witness.only s)

def ideas (b) : Ideas (model b) :=
  ⟨0,1,by decide,(· + 10),(· - 10),fun x => Nat.add_sub_cancel x 10,fun _ => 0,fun _ => rfl⟩

def schedule (b) : Scope (model b) Unit where
  present x w _ := occurs w x
  direct a x := a = 0 ∧ x ≠ 0 ∧ x % 10 ≤ 1 ∧ x ≠ 11
  via y x := (y = 4 ∧ x = 3) ∨ (y = 10 ∧ x = 11)

theorem laws (b) : DatedLaws (schedule b) where
  absolute _ _ _ _ raw _ _ _ _ := .inl raw.2.2.1
  transmits := by
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) w t here <;> simp [schedule,occurs] at * <;> omega

def acts (y : Nat) := y = 13 ∨ y = 14 ∨ y = 5

def clock (b) : Clock (ideas b) (schedule b) acts where
  time _ := ()
  dates := {
    dated := fun y w _ => occurs w (y-10)
    sound := fun _ _ _ => id
    complete := by intro x w u; simp [ideas,schedule]
    realized := by intro x _ w u; simp [ideas,schedule,occurs] }
  objects _ _ _ := Iff.rfl
  entries := by intro x _ w; simp [ideas,schedule,occurs]
  sources _ sub _ := .inl (by rw [Witness.only sub]; decide)

theorem seeds (b) : Seeds (products b) (schedule b) := by
  rintro x a ⟨mode,hit⟩
  have eq : a = 0 := hit.resolve_left (fun z => mode (z.symm ▸ Witness.sub))
  subst a
  exact ⟨10,⟨fun h => (by decide : 10 ≠ (0 : Nat)) (Witness.only h),.inr rfl⟩,
    fun _ ok => ok.1 10 ⟨rfl,by decide,by decide,by decide⟩⟩

theorem records : RecordsLimits (schedule true) (Kind (products true)) := by
  rintro a x y ne ⟨mode,hx⟩ ⟨other,_⟩ set ok hit missing
  have nx : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  have ny : y ≠ 0 := fun eq => other (eq.symm ▸ Witness.sub)
  have eq : a = 0 := hx.resolve_left nx
  subst a
  refine ⟨rfl,?_,ny,?_⟩
  · apply Nat.le_of_not_gt
    intro low
    apply missing
    by_cases ex : x = 11
    · subst x
      exact ok.2 10 11 ⟨by decide,fun s => (by decide : 10 ≠ (0 : Nat)) (Witness.only s),
        .inr ⟨rfl,rfl⟩,.inr ⟨by decide,.inr (.inl rfl)⟩⟩
        (ok.1 10 ⟨rfl,by decide,by decide,by decide⟩)
    exact ok.1 x ⟨rfl,nx,by omega,ex⟩
  rintro ⟨rfl,rfl⟩
  exact missing (ok.2 4 3 ⟨by decide,fun s => (by decide : 4 ≠ (0 : Nat)) (Witness.only s),
    .inl ⟨rfl,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩ hit)

theorem thinking (b) : Thinking (model b) (model b).holds 2 acts := by
  intro w
  constructor
  · intro yes
    exact ⟨13,.inl rfl,by simp [model,occurs] at *; omega⟩
  rintro ⟨_,rfl|rfl|rfl,here⟩ <;> simp [model,occurs] at * <;> omega

theorem dependence (b) : Dependence (ideas b) (model b).holds acts := by
  rintro _ (rfl|rfl|rfl) ne
  · exact (ne rfl).elim
  · exact (ne rfl).elim
  refine ⟨4,.inr (.inl rfl),?_,2,?_⟩
  · intro w here
    simp [model,ideas,occurs] at *
    omega
  simp [model,ideas,occurs]

theorem small (b) : FiniteState (model b) (model b).holds 2 acts :=
  ⟨3,by simp [model,occurs],[5,13,14],by intro y mem _; simp [acts] at *; omega⟩

theorem reduce (b) : Reduce (model b) (model b).holds 2 acts := by
  intro u v hu hv
  refine ⟨min u v,?_,?_⟩
  · simp [model,occurs] at *
    omega
  rintro _ (rfl|rfl|rfl) yes <;> simp [model,occurs] at * <;> omega

theorem distinguish (b) : Distinguish (ideas b) (model b).holds 2 acts := by
  intro x y hx hy ne
  exact ⟨1,by simp [model,occurs],by simp [model,acts,ideas,occurs] at *; omega⟩

theorem live (b) : (model b).holds 3 2 := by simp [model,occurs]

theorem absence (b) : ∃ w, ¬ (model b).holds w 2 := ⟨0,by simp [model,occurs]⟩

theorem realized :
    ∃ g x, Root (model true) g ∧ x = 3 ∧
      (∀ z, Initial (model true).holds acts 3 z ↔ z = 13) ∧
      (model true).holds 3 x ∧ ModeOf (model true) x g ∧
      ¬ FromNature (schedule true) g x ∧ Limited (model true) (Kind (products true)) 0 x ∧
      Prior (model true).holds 13 14 ∧ Prior (model true).holds 14 5 := by
  obtain ⟨g,x,r,base,first,_,_,_,here,mode,_,no,a,y,ne,hx,hy,bound⟩ :=
    II.p11 (foundation true) (products true) (clock true) (live true) (absence true)
      (thinking true) (fun _ _ => .inr rfl) (dependence true) (small true) (reduce true)
      (distinguish true) (laws true) records (seeds true)
  have eq : x = 3 := by
    have part := base.1
    have yes := (base.2 1).mpr (by simp [model,occurs])
    simp [model,ideas,occurs,acts,Clock.occurs,clock,schedule] at part yes
    omega
  subst x
  have az : a = 0 := hx.2.resolve_left (by decide)
  subst a
  refine ⟨g,3,r,rfl,first,here,mode,no,⟨y,ne,hx,hy,bound⟩,?_,?_⟩
  · exact ⟨by intro w h; simp [model,occurs] at *; omega,1,by simp [model,occurs]⟩
  exact ⟨by intro w h; simp [model,occurs] at *; omega,2,by simp [model,occurs]⟩

/-- Erase only the boundaries. All the other laws of the same
model survive. Missing one date does not entail I.D2 limitation. -/
theorem missingBoundary :
    Ground (model false) ∧ DatedLaws (schedule false) ∧
    Seeds (products false) (schedule false) ∧
    Essential (model false) (model false).holds 2 acts 13 ∧ ModeWithGap (schedule false) 3 ∧
    ¬ FromNature (schedule false) 0 3 ∧
    ¬ RecordsLimits (schedule false) (Kind (products false)) ∧
    ∀ a, ¬ Limited (model false) (Kind (products false)) a 3 := by
  have gap : ModeWithGap (schedule false) 3 :=
    ⟨fun sub => (by decide : 3 ≠ (0 : Nat)) (Witness.only sub),
      fun all => by have yes := all 0 (); simp [schedule,occurs] at yes⟩
  have none (a) : ¬ Limited (model false) (Kind (products false)) a 3 :=
    fun ⟨_,_,_,_,bad⟩ => Bool.false_ne_true bad.1
  refine ⟨foundation false,laws false,seeds false,⟨.inl rfl,by intro w; simp [model,occurs]⟩,
    gap,notFromNature (foundation false) (laws false) gap.2,?_,none⟩
  intro records
  obtain ⟨a,hit⟩ := limited (foundation false) (products false) (laws false) records
    (seeds false) (g := 0) ⟨Witness.sub,by decide,.inr rfl,.inl rfl⟩ gap
  exact none a hit

/-- 16 gives way to 14. At 3 the dependent act 5 occurs as well.
Removing both ideas would leave no thinking at all. -/
def changes (y : Nat) := y = 16 ∨ y = 14 ∨ y = 5

theorem alternating :
    Thinking (model true) (model true).holds 2 changes ∧ Dependence (ideas true) (model true).holds changes ∧
    FiniteState (model true) (model true).holds 2 changes ∧ Distinguish (ideas true) (model true).holds 2 changes ∧
    ¬ Reduce (model true) (model true).holds 2 changes ∧ ¬ ∃ y, Essential (model true) (model true).holds 2 changes y := by
  have someAct : Thinking (model true) (model true).holds 2 changes := by
    intro w
    constructor
    · intro here
      by_cases one : w = 1
      · exact ⟨16,.inl rfl,by simp [model,occurs,one]⟩
      exact ⟨14,.inr (.inl rfl),by simp [model,occurs] at *; omega⟩
    rintro ⟨_,rfl|rfl|rfl,here⟩ <;> simp [model,occurs] at * <;> omega
  have finite : FiniteState (model true) (model true).holds 2 changes :=
    ⟨3,live true,[5,14,16],by intro y h _; simp [changes] at *; omega⟩
  have none : ¬ ∃ y, Essential (model true) (model true).holds 2 changes y := by
    rintro ⟨y,mem,all⟩
    have left := (all 1).mpr (by simp [model,occurs])
    have right := (all 3).mpr (live true)
    simp [changes,model,occurs] at mem left right
    omega
  refine ⟨someAct,?_,finite,?_,fun red =>
    none ((coverIff (live true) someAct red).mp (coverOfState someAct finite red)),none⟩
  · rintro _ (rfl|rfl|rfl) ne
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    refine ⟨4,.inr (.inl rfl),?_,2,?_⟩
    · intro w here
      simp [model,ideas,occurs] at *
      omega
    simp [model,ideas,occurs]
  intro x y hx hy ne
  exact ⟨1,by simp [model,occurs],by simp [model,changes,ideas,occurs] at *; omega⟩

def twins (y : Nat) := acts y ∨ y = 18

theorem coexist :
    Thinking (model true) (model true).holds 2 twins ∧ Dependence (ideas true) (model true).holds twins ∧
    FiniteState (model true) (model true).holds 2 twins ∧ Reduce (model true) (model true).holds 2 twins ∧
    Essential (model true) (model true).holds 2 twins 13 ∧ Essential (model true) (model true).holds 2 twins 18 ∧
    ¬ Distinguish (ideas true) (model true).holds 2 twins := by
  have one : Essential (model true) (model true).holds 2 twins 13 :=
    ⟨.inl (.inl rfl),by intro w; simp [model,occurs]⟩
  have two : Essential (model true) (model true).holds 2 twins 18 :=
    ⟨.inr rfl,by intro w; simp [model,occurs]⟩
  have thinks : Thinking (model true) (model true).holds 2 twins := by
    intro w
    constructor
    · exact fun here => ⟨_,one.1,(one.2 w).mpr here⟩
    rintro ⟨y,old|rfl,yes⟩
    · exact (thinking true w).mpr ⟨_,old,yes⟩
    exact (two.2 w).mp yes
  have dep : Dependence (ideas true) (model true).holds twins := by
    rintro y (old|rfl) ne
    · obtain ⟨x,act,prior⟩ := dependence true y old ne
      exact ⟨x,.inl act,prior⟩
    exact (ne rfl).elim
  refine ⟨thinks,dep,⟨3,live true,[5,13,14,18],?_⟩,?_,one,two,
    fun diff => (by decide : 13 ≠ (18 : Nat)) ((uniqueIff thinks dep).mp diff 13 18 one two)⟩
  · intro y h _
    simp [twins,acts] at *
    omega
  intro u v hu hv
  obtain ⟨w,hw,both⟩ := reduce true u v hu hv
  refine ⟨w,hw,?_⟩
  rintro y (old|rfl) yes
  · exact both y old yes
  exact ⟨(two.2 u).mpr hu,(two.2 v).mpr hv⟩

end Ethica.Proofs.II.ConstitutiveActsTests

namespace Ethica.Proofs.II.RecedingActs
open I HumanEssence ConstitutiveActs

/-- At state w > 0 the person thinks through all the ideas with
indices at least max 3 w. The dependent act at 2 can occur only
with the idea at 3. Every two living states admit a reduction. -/
abbrev Name := Nat × Nat
def frame : Frame Name Nat Nat where
  inside x y := y = x ∨ y = (0,0)
  needs _ y := y = (0,0)
  cause y _ := y = (0,0)
  common _ _ := True
  holds w x := x.1 = 0 ∨ (0 < w ∧ (x.1 = 1 ∨ w ≤ x.1))
  has x _ := x = (0,0)
  limitedBy _ _ := False

theorem sub : Substance frame (0,0) := ⟨.inl rfl,fun _ h => h⟩
theorem only {x} (h : Substance frame x) : x = (0,0) := (h.2 _ rfl).symm

theorem ground : Ground frame where
  classification := by
    intro x
    by_cases eq : x = (0,0)
    · exact .inl (eq.symm ▸ sub)
    exact .inr ⟨_,sub,eq,.inr rfl,rfl⟩
  cognition _ _ h := h
  existing := ⟨1,(1,0),.inr ⟨by decide,.inl rfl⟩,fun _ m => .inl (by rw [only m.1])⟩
  reasons := ⟨(sourceAccount frame (0,0) frame.holds (fun _ => rfl)
    (fun _ _ => ⟨Or.inr,fun h => h.elim (by rintro rfl; exact .inl rfl) id⟩)).reasons.substances⟩
  distinction _ _ x y ne := (ne ((only x).trans (only y).symm)).elim
  unity := by intro x y sx sy _; rw [only sx,only sy]; exact fun _ => Iff.rfl
  fixed := by intro x y sx sy _; rw [only sx,only sy]; exact fun _ => Iff.rfl
  abundant := ⟨id,fun _ _ same => same⟩
  joint := fun _ _ => ⟨_,sub,rfl,rfl⟩
  endowed := fun _ s => ⟨0,only s⟩

def ideas : Ideas frame :=
  ⟨0,1,by decide,fun x => (x.1,x.2+1),fun y => (y.1,y.2-1),fun _ => rfl,fun _ => 0,fun _ => rfl⟩

def members (x : Name) := (3 ≤ x.1 ∧ x.2 = 1) ∨ x = (2,0)

theorem live : frame.holds 1 (1,0) := .inr ⟨by decide,.inl rfl⟩

theorem thinks : Thinking frame frame.holds (1,0) members := by
  intro w
  constructor
  · intro yes
    refine ⟨(w+3,1),.inl ⟨by simp,rfl⟩,.inr ⟨?_,.inr (by simp)⟩⟩
    simp [frame] at yes
    omega
  rintro ⟨⟨n,k⟩,mem,yes⟩
  simp [members,frame] at *
  omega

theorem reduce : Reduce frame frame.holds (1,0) members := by
  intro u v hu hv
  refine ⟨max u v,?_,?_⟩
  · simp [frame] at *
    omega
  intro y _ here
  simp [frame] at *
  omega

theorem dep : Dependence ideas frame.holds members := by
  rintro ⟨n,k⟩ mem ne
  simp [ideas,members] at mem ne
  have eq : n = 2 := by omega
  refine ⟨(3,0),.inl ⟨by decide,rfl⟩,?_,3,?_⟩
  · intro w hit
    simp [ideas,frame] at *
    omega
  simp [ideas,frame,eq]

theorem noAct (x) (mem : members x) : ¬ Essential frame frame.holds (1,0) members x := by
  intro base
  have h := (base.2 (x.1+1)).mpr (.inr ⟨by simp,.inl rfl⟩)
  rcases mem with pos | rfl
  · simp [frame] at h
    omega
  simp [frame] at h

theorem regress :
    Ground frame ∧ Thinking frame frame.holds (1,0) members ∧ Dependence ideas frame.holds members ∧
    Reduce frame frame.holds (1,0) members ∧ Distinguish ideas frame.holds (1,0) members ∧
    ¬ FiniteState frame frame.holds (1,0) members ∧ ¬ Cover frame frame.holds (1,0) members ∧
    ¬ ∃ y, Initial frame.holds members 1 y := by
  have no : ¬ Cover frame frame.holds (1,0) members :=
    fun yes => let ⟨x,act⟩ := (coverIff live thinks reduce).mp yes; noAct x act.1 act
  refine ⟨ground,thinks,dep,reduce,(uniqueIff thinks dep).mpr
    (fun x _ base _ => (noAct x base.1 base).elim),
    fun small => no (coverOfState thinks small reduce),no,?_⟩
  rintro ⟨x,⟨mem,_⟩,before⟩
  apply noAct x mem
  refine ⟨mem,fun w => ⟨fun h => (thinks w).mpr ⟨_,mem,h⟩,fun here => ?_⟩⟩
  let z : Name := (w+3,1)
  have current : members z ∧ frame.holds 1 z := ⟨.inl ⟨by simp [z],rfl⟩,
    .inr ⟨by decide,.inr (by simp [z])⟩⟩
  have hit : frame.holds w z := .inr ⟨(here.resolve_left (by decide)).1,.inr (by simp [z])⟩
  exact (before z current).elim (fun eq => eq.symm ▸ hit) (fun prior => prior.1 w hit)

end Ethica.Proofs.II.RecedingActs

namespace Ethica.Proofs.II.ConstitutivePermanence
open I AnswerOrderTests IdeaInputsTests ConstitutiveActs

def member (n y : Nat) := y = AnswerOrderTests.idea n

variable {n : Nat}

theorem present (odd : n % 2 = 1) (w) : frame.holds w n ↔ w = true := by
  simp [frame,mental,odd]
  omega

def register (odd : n % 2 = 1) : Clock ideas q (member n) where
  dates := IdeaInputsTests.calendar
  time _ := ()
  objects := by
    intro x act w
    have eq : x = n := by simp [member,ideas,AnswerOrderTests.idea] at act; omega
    subst x
    exact ⟨fun here => (present odd w).mpr (here ⟨_,.original n odd⟩),
      fun here _ => (present odd w).mp here⟩
  entries := by
    intro x _ w
    change (Waiting (object (AnswerOrderTests.idea x)) → w = true) →
      (Waiting (AnswerOrderTests.idea x) → w = true)
    rw [(represents x).2,waiting]
    exact id
  sources g sub _ := by rw [Witness.only sub]; exact fun bad => (zero bad).elim

theorem thinks (odd : n % 2 = 1) :
    Thinking frame (register odd).occurs n (member n) := by
  intro w
  constructor
  · exact fun here => ⟨_,rfl,fun _ => (present odd w).mp here⟩
  rintro ⟨_,rfl,now⟩
  exact (present odd w).mpr (now ⟨_,.reflect (.original n odd)⟩)

theorem reduce (odd : n % 2 = 1) :
    Reduce frame (register odd).occurs n (member n) := by
  intro u v hu hv
  rw [(present odd u).mp hu,(present odd v).mp hv]
  exact ⟨true,.inr (.inr rfl),fun _ _ h => ⟨h,h⟩⟩

abbrev clock := register (n := 1) rfl

/-- The very idea retained by II.3 and II.8 in the divine order
can cease to be exercised by this person. -/
theorem retained :
    Necessary frame 4 ∧ Acting live false 4 ∧ ¬ q.present 4 false () ∧
    (∀ z, Initial clock.occurs (member 1) true z ↔ z = 4) ∧ ModeWithGap q 1 := by
  obtain ⟨gone,always,acts,_⟩ := FormalEssenceTests.realized
  have here : frame.holds true 1 := .inr (.inr rfl)
  obtain ⟨_,x,_,base,initial,_,_,_,_,_,missing⟩ :=
    identified ground system clock here ⟨false,gone⟩ (thinks rfl)
      (by rintro _ rfl; exact .inr rfl) (by rintro _ rfl ne; exact (ne rfl).elim)
      ⟨true,here,[4],by rintro _ rfl _; exact .head _⟩ (reduce rfl)
      (by intro x y hx hy ne; simp [member,ideas,AnswerOrderTests.idea] at hx hy; omega)
  have eq : x = 1 := by
    have hit := base.1
    simp [member,ideas,AnswerOrderTests.idea] at hit
    omega
  subst x
  exact ⟨always,acts,fun no => Bool.false_ne_true (no ⟨8,.reflect (.original 1 rfl)⟩),
    initial,missing⟩

end Ethica.Proofs.II.ConstitutivePermanence
