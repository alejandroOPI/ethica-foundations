import Ethica.Proofs.Outlook

namespace Ethica.Proofs.III

open PartIII Affect
variable {X F A : Type}

namespace Outlook

variable (v : Outlook X) (d : Disposition F) (s : F → Prop)

/-- A change can be visible even when other changes are missed. -/
def distinguishes :=
  let a := d.number (fun _ => False)
  let b := d.number s
  (a < b → crosses v.tests a b) ∧ (b < a → crosses v.tests b a)

theorem localTest (all : v.resolves d) : v.distinguishes d s :=
  ⟨fun h => (d.newTest _ _ _).mpr (all _ _ h),fun h => (d.newTest _ _ _).mpr (all _ _ h)⟩

def signsAt (love : Bool) :=
  (0 < (toward love (v.reaction d s)).joy ↔ 0 < (d.change s).joy) ∧
  (0 < (toward love (v.reaction d s)).pain ↔ 0 < (d.change s).pain)

theorem detects (love : Bool)
    (order : ∀ a b, (if love then v.power a < v.power b else v.power b < v.power a) ↔
      crosses v.tests a b) :
    v.signsAt d s love ↔ v.distinguishes d s := by
  let base := fun _ : F => False
  have gain := order (d.number base) (d.number s)
  have loss := order (d.number s) (d.number base)
  have up := direction d base s
  have down := direction d s base
  have more := crossed v.tests (d.number base) (d.number s)
  have less := crossed v.tests (d.number s) (d.number base)
  cases love <;> simp only [signsAt,distinguishes,base,toward,reverse,reaction,
    Disposition.change,ite_true,Bool.false_eq_true,ite_false] at * <;>
    grind

theorem sympathy (love : v.prior true) (fixed : v.c.noReplacement) :
    v.signsAt d s true ↔ v.distinguishes d s :=
  v.detects d s true (outlookLove v love fixed d).2.1

theorem opposition (hate : v.prior false) (restored : v.c.restores) :
    v.signsAt d s false ↔ v.distinguishes d s :=
  v.detects d s false (outlookHate v hate restored d).2.1

end Outlook

/-- Keep track of separate explanations of a change in the
pictured person. An idea presenting its cause can also accompany
the observer's response. Some explanations may be set aside. -/
structure Explanation (A : Type) where
  Thought : Type
  occurs : Thought → Prop
  names : Thought → A → Prop
  omitted : Thought → Prop

namespace Explanation

variable (e : Explanation A)

def pictured (x : A) := ∃ p, e.occurs p ∧ e.names p x
def lost (x : A) := ∀ p, e.occurs p → e.names p x → e.omitted p
def accompanies (a : Affect) : V.Context Unit e.Thought A where
  joy _ := 0 < a.joy
  sadness _ := 0 < a.pain
  withIdea _ p := e.occurs p ∧ ¬ e.omitted p
  presents := e.names

theorem remains (x : A) (a : Affect) :
    (e.accompanies a).cause x () ↔ ¬ e.lost x := by
  constructor
  · rintro ⟨p,⟨here,kept⟩,names⟩ all
    exact kept (all p here names)
  · intro some
    apply Classical.byContradiction
    exact fun no => some fun p here names =>
      Classical.byContradiction fun kept => no ⟨p,⟨here,kept⟩,names⟩

/-- A description naming x suffices even if another one naming
x is set aside, and other people can also be named. -/
theorem unchanged (x : A) (seen : e.pictured x)
    (keep : ∀ p, e.occurs p → e.names p x → ¬ e.omitted p) : ¬ e.lost x := by
  obtain ⟨p,here,yes⟩ := seen
  exact fun all => keep p here yes (all p here yes)

theorem identified (x : A) (a : Affect) :
    ((e.accompanies a).love x () ↔ 0 < a.joy ∧ ¬ e.lost x) ∧
    ((e.accompanies a).hate x () ↔ 0 < a.pain ∧ ¬ e.lost x) :=
  ⟨and_congr_right fun _ => e.remains x a,and_congr_right fun _ => e.remains x a⟩

end Explanation

/-- III.22. The idea of the external cause in the demonstration
is made explicit. We need one surviving description, not unanimity. -/
theorem outlookCredit (v : Outlook X) (love : v.prior true) (fixed : v.c.noReplacement)
    (d : Disposition F) (s : F → Prop) (notice : v.distinguishes d s)
    (e : Explanation A) (x : A) (seen : e.pictured x) :
    let c := e.accompanies (v.reaction d s)
    (c.love x () ↔ 0 < (d.change s).joy ∧ ¬ e.lost x) ∧
    (c.hate x () ↔ 0 < (d.change s).pain ∧ ¬ e.lost x) ∧
    ((∀ p, e.occurs p → e.names p x → ¬ e.omitted p) →
      (0 < (d.change s).joy → c.love x ()) ∧ (0 < (d.change s).pain → c.hate x ())) := by
  intro c
  obtain ⟨up,down⟩ := (v.sympathy d s love fixed).mpr notice
  have joy := (e.identified x (v.reaction d s)).1.trans (and_congr_left fun _ => up)
  have pain := (e.identified x (v.reaction d s)).2.trans (and_congr_left fun _ => down)
  exact ⟨joy,pain,fun keep =>
    ⟨fun h => joy.mpr ⟨h,e.unchanged x seen keep⟩,fun h => pain.mpr ⟨h,e.unchanged x seen keep⟩⟩⟩

/-- III.24 uses the same causal test with the opposite response. -/
theorem outlookBlame (v : Outlook X) (hate : v.prior false) (restored : v.c.restores)
    (d : Disposition F) (s : F → Prop) (notice : v.distinguishes d s)
    (e : Explanation A) (x : A) (seen : e.pictured x) :
    let c := e.accompanies (v.reaction d s)
    (c.hate x () ↔ 0 < (d.change s).joy ∧ ¬ e.lost x) ∧
    (c.love x () ↔ 0 < (d.change s).pain ∧ ¬ e.lost x) ∧
    ((∀ p, e.occurs p → e.names p x → ¬ e.omitted p) →
      (0 < (d.change s).joy → c.hate x ()) ∧ (0 < (d.change s).pain → c.love x ())) := by
  intro c
  obtain ⟨up,down⟩ := (v.opposition d s hate restored).mpr notice
  have joy := (e.identified x (v.reaction d s)).2.trans (and_congr_left fun _ => up)
  have pain := (e.identified x (v.reaction d s)).1.trans (and_congr_left fun _ => down)
  exact ⟨joy,pain,fun keep =>
    ⟨fun h => joy.mpr ⟨h,e.unchanged x seen keep⟩,fun h => pain.mpr ⟨h,e.unchanged x seen keep⟩⟩⟩

theorem outlookAffirm (v : Outlook X) (love : v.prior true) (fixed : v.c.noReplacement)
    (d : Disposition F) (s : F → Prop) (notice : v.distinguishes d s)
    (a : Affect) (own loved : Responses X)
    (self : own.registers a) (other : loved.registers (v.reaction d s)) :
    own.favors a ∧ loved.favors (d.change s) := by
  have signs := (v.sympathy d s love fixed).mpr notice
  have effort := loved.direct _ other
  exact ⟨own.direct _ self,fun joy => effort.1 (signs.1.mpr joy),
    fun pain => effort.2 (signs.2.mpr pain)⟩

theorem outlookDeny {Y : Type} (v : Outlook X) (hate : v.prior false) (restored : v.c.restores)
    (d : Disposition F) (s : F → Prop) (notice : v.distinguishes d s)
    (hated : Responses Y) (other : hated.registers (v.reaction d s)) :
    hated.opposes (d.change s) := by
  have signs := (v.opposition d s hate restored).mpr notice
  have effort := hated.direct _ other
  exact ⟨fun pain => effort.1 (signs.2.mpr pain),fun joy => effort.2 (signs.1.mpr joy)⟩

end Ethica.Proofs.III
