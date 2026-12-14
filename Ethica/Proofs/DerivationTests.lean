import Ethica.Proofs.JointCauses
import Ethica.Proofs.Witness

namespace Ethica.Proofs.I.ScopeTests

open Witness

theorem mode {x : Nat} (ne : x ≠ 0) : ModeOf frame x 0 := ⟨sub,ne,Or.inr rfl,Or.inl rfl⟩

theorem neighbor {x y : Nat} (nonzero : x ≠ 0) (adjacent : y = x+1 ∨ x = y+1) :
    frame.cause y x := Or.inr ⟨nonzero,adjacent.imp_right Or.inl⟩

/-- A joint inference has both a causal and a same-world
interpretation here. Only the pair of attributes explains 2. -/
def divided : Scope frame Bool where
  present _ _ _ := True
  direct a x := (a = 0 ∧ x = 1) ∨ (a = 1 ∧ x = 3)
  via _ _ := False

def together (y z x : Nat) := y = 1 ∧ z = 3 ∧ x = 2

theorem jointOnly :
    Ground frame ∧ ModeOf frame 2 0 ∧ Unbounded divided 2 ∧
    (∀ y z x, together y z x → frame.cause y x ∧ frame.cause z x) ∧
    FromGroup divided together (frame.has 0) 2 ∧
    ¬ SeparateResults divided together (frame.has 0) 2 ∧
    ¬ JointClosed together (SeparateResults divided together (frame.has 0)) := by
  have all : FromGroup divided together (frame.has 0) 2 :=
    fun _ close seed => close 1 3 2 ⟨rfl,rfl,rfl⟩
      (seed 0 1 (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)) (seed 1 3 (Or.inl rfl) (Or.inr ⟨rfl,rfl⟩))
  have no : ¬ SeparateResults divided together (frame.has 0) 2 := by
    rintro ⟨a,_,forced⟩
    have closed : JointClosed together (divided.direct a) := by
      rintro y z x ⟨rfl,rfl,rfl⟩ first second
      simp [divided] at first second
      omega
    have hit := forced _ closed (by intro b y eq rule; exact eq ▸ rule)
    simp [divided] at hit
  refine ⟨ground,mode (by decide),fun _ _ => trivial,?_,all,no,
    fun close => no ((separateIff _ _ _).mpr close 2 all)⟩
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact ⟨neighbor (by decide) (Or.inr rfl),neighbor (by decide) (Or.inl rfl)⟩

/-- Erasing dates changes none of the consequences of the
attribute. The dated conclusion needs the extra law. -/
def brief : Scope frame Bool := { scope with present := fun _ _ t => t = true }

theorem missingDate :
    Ground frame ∧ Consequence brief 0 1 ∧ brief.present 1 true true ∧
      ¬ Unbounded brief 1 ∧ ¬ DatedLaws brief := by
  have proof := p21 ground brief (a := 0) (x := 1) rfl
  have no : ¬ Unbounded brief 1 := fun all => Bool.false_ne_true (all true false)
  exact ⟨ground,proof,rfl,no,fun laws => no (proof.2.2 laws)⟩

/-- Mode 5 follows directly. The chain 5, 4, 3 coexists with
a second sufficient source 2 which need not be present. -/
def multiple : Scope frame Bool where
  present x _ t := x ≥ 3 ∨ t = true
  direct a x := a = 0 ∧ x ≥ 5
  via y x := (1 ≤ x ∧ x ≤ 2 ∧ y+x = 3) ∨
    (3 ≤ x ∧ x ≤ 4 ∧ y = x+1) ∨ (y = 2 ∧ x = 3)

theorem multipleCalendar : DatedLaws multiple where
  absolute _ _ _ _ rule _ _ _ _ := Or.inl (by have := rule.2; omega)
  transmits := by
    intro y x rule w t now
    simp only [multiple] at rule now ⊢
    rcases now with high | yes
    · exact Or.inl (by omega)
    · exact Or.inr yes

theorem multipleOrigins : Origin multiple := by
  intro x notSub
  have pos : x ≠ 0 := fun eq => notSub (eq.symm ▸ sub)
  by_cases high : 5 ≤ x
  · exact Or.inl ⟨0,rfl,high⟩
  by_cases low : x ≤ 2
  · refine Or.inr ⟨3-x,by omega,fun s => ?_,Or.inl ⟨by omega,low,by omega⟩,
      neighbor pos (by omega)⟩
    have := only s
    omega
  · exact Or.inr ⟨x+1,Nat.succ_ne_self x,fun s => Nat.succ_ne_zero _ (only s),
      Or.inr (Or.inl ⟨by omega,by omega,rfl⟩),neighbor pos (Or.inl rfl)⟩

theorem mediated :
    DatedLaws multiple ∧ Origin multiple ∧ ¬ RequiresSource multiple ∧
    FromNature multiple 0 3 ∧ (∀ a, ¬ multiple.direct a 3) ∧
    ∃ a y, EternalAspect frame 0 a ∧ Link multiple y 3 ∧
      Consequence multiple a y ∧ Unbounded multiple y ∧ Unbounded multiple 3 := by
  have chain (x) (three : 3 ≤ x) (four : x ≤ 4) : Link multiple (x+1) x :=
    ⟨Nat.succ_ne_self _,fun s => Nat.succ_ne_zero _ (only s),
      Or.inr (Or.inl ⟨three,four,rfl⟩),neighbor (by omega) (Or.inl rfl)⟩
  have proof : FromNature multiple 0 3 := fun _ close seed =>
    close 4 3 (chain 3 (by decide) (by decide))
      (close 5 4 (chain 4 (by decide) (by decide))
        (seed 0 5 (Or.inl rfl) ⟨rfl,by decide⟩))
  have no (a) : ¬ multiple.direct a 3 := fun rule => (by decide : ¬ 5 ≤ 3) rule.2
  obtain ⟨_,a,eternal,all,either⟩ := p23 ground multiple (mode (by decide : 3 ≠ 0)) proof
  obtain ⟨y,_,edge,prev⟩ := either.resolve_left (no a)
  refine ⟨multipleCalendar,multipleOrigins,?_,proof,no,a,y,eternal,edge,prev,
    prev.2.2 multipleCalendar,all.2.2 multipleCalendar⟩
  intro require
  have bad := require 3 2 (Or.inr (Or.inr ⟨rfl,rfl⟩)) true false (Or.inl (by decide))
  exact (by decide : ¬ 3 ≤ 2) (bad.resolve_right Bool.false_ne_true)

/-- A cycle of two modes is present at every date, with all
of its causes, yet the absolute rules do not generate it. -/
def loop : Scope frame Bool := { multiple with present := fun _ _ _ => True }

theorem perpetualLoop :
    Ground frame ∧ DatedLaws loop ∧ Origin loop ∧ RequiresSource loop ∧
    ModeOf frame 1 0 ∧ Unbounded loop 1 ∧ ¬ FromNature loop 0 1 ∧
    (∀ a, ¬ FromAttribute loop a 1) := by
  have closed : ClosedUnder loop (fun x => 3 ≤ x) := by
    intro y x link high
    have via := link.2.2.1
    simp only [loop,multiple] at via
    omega
  have direct (a x) (raw : loop.direct a x) : 3 ≤ x := by have := raw.2; omega
  have origins : Origin loop := by
    intro x notSub
    rcases multipleOrigins x notSub with first | ⟨y,ne,m,via,cause⟩
    · exact Or.inl first
    · exact Or.inr ⟨y,ne,m,via,cause⟩
  have no : ¬ 3 ≤ 1 := by decide
  exact ⟨ground,⟨fun _ _ _ _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩,
    origins,fun _ _ _ _ _ _ => trivial,mode (by decide),fun _ _ => trivial,
    fun forced => no (forced _ closed (fun a x _ => direct a x)),
    fun a forced => no (forced _ ⟨direct a,closed⟩)⟩

/-- Two finite sources 2 and 4 alternate. Each has a partner in
a two-cycle. A switch controls whether the target itself has a gap. -/
def alternating (always : Bool) : Scope frame Bool where
  present x w t := 6 ≤ x ∨ (always = true ∨ w = true) ∧
    ((x ≤ 2 ∧ t = false) ∨ x = 3 ∨ (4 ≤ x ∧ t = true))
  direct _ x := 6 ≤ x
  via y x := (1 ≤ x ∧ x ≤ 2 ∧ y+x = 3) ∨ (x = 3 ∧ (y = 2 ∨ y = 4)) ∨
    (4 ≤ x ∧ x ≤ 5 ∧ y+x = 9)

theorem alternates (always : Bool) :
    DatedLaws (alternating always) ∧ (∀ w t, LiveAt (alternating always) w t) ∧
    Origin (alternating always) ∧ ¬ RequiresSource (alternating always) := by
  have laws : DatedLaws (alternating always) := by
    refine ⟨fun _ _ _ _ high _ _ _ _ => Or.inl high,?_⟩
    intro y x via w t here
    simp only [alternating] at via here ⊢
    rcases here with high | ⟨yes,atDate⟩
    · omega
    · refine Or.inr ⟨yes,?_⟩
      cases t <;> simp at atDate ⊢ <;> omega
  have live (w t) : LiveAt (alternating always) w t := by
    intro x notSub here
    have pos : x ≠ 0 := fun eq => notSub (eq.symm ▸ sub)
    by_cases high : 6 ≤ x
    · exact Or.inl ⟨0,high⟩
    obtain ⟨yes,atDate⟩ := here.resolve_left high
    have pick : ∃ y, (alternating always).via y x ∧
        (y = x+1 ∨ x = y+1) ∧ (alternating always).present y w t := by
      cases t
      · refine ⟨if x = 3 then 2 else 3-x,?_⟩
        simp [alternating,yes] at atDate ⊢
        split <;> omega
      · refine ⟨if x = 3 then 4 else 9-x,?_⟩
        simp [alternating,yes] at atDate ⊢
        split <;> omega
    obtain ⟨y,edge,adj,active⟩ := pick
    have nonzero : y ≠ 0 := by simp only [alternating] at edge; omega
    exact Or.inr ⟨y,⟨by omega,fun s => nonzero (only s),edge,neighbor pos adj⟩,active⟩
  refine ⟨laws,live,?_,?_⟩
  · intro x nonSub
    have here : (alternating always).present x true (decide (4 ≤ x)) := by
      simp [alternating]
      omega
    exact (live _ _ x nonSub here).imp_right fun ⟨y,link,_⟩ => ⟨y,link⟩
  · intro required
    have bad := required 3 2 (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)) true true
      (Or.inr ⟨Or.inr rfl,Or.inr (Or.inl rfl)⟩)
    simp [alternating] at bad

theorem rotatingSources :
    let q := alternating true
    Ground frame ∧ DatedLaws q ∧ Origin q ∧ (∀ w t, LiveAt q w t) ∧
    ModeOf frame 3 0 ∧ Unbounded q 3 ∧
    ¬ ((∃ a, q.direct a 3) ∨ ∃ y, Link q y 3 ∧ Unbounded q y) := by
  intro q
  obtain ⟨laws,live,orig,_⟩ := alternates true
  refine ⟨ground,laws,orig,live,mode (by decide),fun _ _ =>
    Or.inr ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩,?_⟩
  rintro (⟨a,direct⟩ | ⟨y,link,all⟩)
  · exact (by decide : ¬ 6 ≤ 3) direct
  · have either := link.2.2.1
    have l := all true false
    have r := all true true
    simp [q,alternating] at either l r
    omega

theorem recurringRegress :
    let q := alternating false
    (∀ w t, LiveAt q w t) ∧ ¬ RequiresSource q ∧
    ∀ t, ∃ seq : Nat → Nat, seq 0 = 3 ∧
      (∀ n, q.present (seq n) true t) ∧
      (∀ n, ModeWithGap q (seq n) ∧ Link q (seq (n+1)) (seq n)) ∧
      seq 1 = seq 3 ∧ ¬ Function.Injective seq := by
  intro q
  obtain ⟨laws,live,_,no⟩ := alternates false
  have gap : ModeWithGap q 3 :=
    ⟨fun s => (by decide : 3 ≠ 0) (only s),fun all => by
      have bad := all false false
      simp [q,alternating] at bad⟩
  refine ⟨live,no,fun t => ?_⟩
  have now : q.present 3 true t := Or.inr ⟨Or.inr rfl,Or.inr (Or.inl rfl)⟩
  obtain ⟨seq,start,here,step,_⟩ := regressFromOrigin ground q laws (live true t) gap now
  have via (n) := (step n).2.2.2.1
  have same : seq 1 = seq 3 := by
    have a := via 0
    have b := via 1
    have c := via 2
    simp only [q,alternating,Nat.reduceAdd,start] at a b c
    omega
  exact ⟨seq,start,here,step,same,fun inj => (by decide : 1 ≠ 3) (inj same)⟩

end Ethica.Proofs.I.ScopeTests
