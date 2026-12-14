import Ethica.Proofs.CommonGood

namespace Ethica.Proofs.IV

open PartIII Affect

variable {X A W S O V T H Rule Act N K Y : Type} {world : World X}
  {f : I.Frame X A W} {o : I.Order f H Rule} {l : III.Life world T Act}
  {p : I.Production f}

/-- A question picks out one thing in each test situation. It is
settled as an expression of the source when we can reconstruct
how the source's law is realized for every possible partner. -/
def manifestation (d : III.Dynamics l o N) (g : X) (topic : K → S → X)
    (view : S → O) (k : K) :=
  PartII.Determines view (fun s => d.perform (o.law g (topic k s)))

def extendsPower (first second : K → Prop) :=
  (∀ k, first k → second k) ∧ ∃ k, second k ∧ ¬ first k

theorem larger {first second : K → Prop} {low high : Nat}
    (before : III.Capacity first low) (after : III.Capacity second high)
    (more : extendsPower first second) : low < high := by
  obtain ⟨keep,z,yes,no⟩ := more
  obtain ⟨family,member,unique⟩ := before.1
  let add : Fin (low+1) → K := Fin.cases z family
  change low + 1 ≤ high
  apply after.2
  refine ⟨add,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact yes
    | succ j => exact keep _ (member j)
  · intro u v eq
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · rename_i j
      change z = family j at eq
      exact (no (eq.symm ▸ member j)).elim
    · rename_i j
      change family j = z at eq
      exact (no (eq ▸ member j)).elim
    · exact congrArg Fin.succ (unique eq)

/-- Each partner can consult both reports following an exchange.
A report in any other encoding works if the decoding laws hold. -/
def pool (mine : S → O) (other : S → V) (s : S) := (mine s, other s)

theorem benefitOfExchange (mine : S → O) (other : S → V)
    (gap : ¬ PartII.Determines mine other) :
    adds (pool mine (fun _ => (none : Option V))) (pool mine (fun s => some (other s))) := by
  apply (rationalQuestions _ _).2.2.2.mpr
  refine ⟨fun _ _ same => congrArg (fun v => (v, none)) (congrArg Prod.fst same),fun back => gap ?_⟩
  intro s t eq
  have same := back s t (congrArg (fun v => (v,none)) eq)
  exact Option.some.inj (congrArg Prod.snd same)

variable {c : III.Scene Y}

/-- The agent expects an exchange of evidence. The partner may
also receive information the first agent never possesses. -/
structure Exchange (c : III.Scene Y) (mine : S → O) (other : S → V) where
  means : III.Means c
  back : means.analyzed
  route : means.imagined true
  reacts : adds (pool mine (fun _ => (none : Option V)))
    (pool mine (fun s => some (other s))) → c.gain
  Situations : Type
  exp : II.Experience c.viewer Situations
  image : Situations → Y
  actual : image exp.here = c.option true
  represented : PartII.Determines exp.signal image
  Outcome : Type
  expects : c.a.Entity → Outcome → Prop
  possible : ∀ u, means.serves true u → ∃ w, expects u w
  receives : Outcome → S → O × V
  transmission : ∀ u, means.serves true u → ∀ w, expects u w →
    PartII.Determines (receives w) mine

def wantsForOthers {mine : S → O} {other : S → V} (e : Exchange c mine other) :=
  ∀ q, Run mine q → e.means.aims true e.expects (fun w => exercises (e.receives w) q)

/-- A fixed positive response to the projected gain is counted
once per understood manifestation. -/
def cooperativeDrive (c : III.Scene Y) (n : Nat) :=
  (III.scale n (positive (c.a.mind (c.option true) - c.a.mind c.a.neutral))).desire

theorem educationalExchange {mine : S → O} {other : S → V} (e : Exchange c mine other)
    (gap : ¬ PartII.Determines mine other) :
    wantsForOthers e ∧
    ∀ {X A W T H Rule Act N K : Type} {world : World X} {f : I.Frame X A W}
      {o : I.Order f H Rule} {l : III.Life world T Act}
      (d : III.Dynamics l o N) (g : X), I.Root f g → ∀ (topic : K → S → X)
      (earlier : S → O) (low high : Nat),
      III.Capacity (manifestation d g topic earlier) low →
      III.Capacity (manifestation d g topic mine) high →
      extendsPower (manifestation d g topic earlier) (manifestation d g topic mine) →
      cooperativeDrive c low < cooperativeDrive c high := by
  have gain := e.reacts (benefitOfExchange mine other gap)
  have rise := (III.parallelScales c.a.toMeasures _ _).1.mp gain
  have consciousNow : conscious (c := c) e.exp true :=
    ⟨(II.reflectionReport e.exp c.a.ground c.occurs).2.2,rise⟩
  have judged := (consciousJudgment (c := c) e.exp e.image e.actual e.represented true).mpr consciousNow
  have effort := (directionByImage (c := c) e.exp e.image e.actual e.represented e.means e.back
    true (fun impossible => by cases impossible) judged).2.mpr e.route
  constructor
  · intro q own
    apply e.means.aimsAt effort _ _ e.possible
    intro u serves w expect
    have known := ((rationalQuestions mine mine).1 q).mp own
    exact (exerciseIff _ _).mpr (((rationalQuestions (e.receives w) _).1 q).mpr fun s t same =>
      known _ _ (e.transmission u serves w expect s t same))
  · intro X A W T H Rule Act N K world f o l d g _ topic earlier low high first second more
    exact III.scaledComparison (positive (c.a.mind (c.option true) - c.a.mind c.a.neutral))
      (Or.inl (Nat.sub_pos_of_lt rise)) (larger first second more)

end Ethica.Proofs.IV
