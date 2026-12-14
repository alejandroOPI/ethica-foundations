import Ethica.PartIV.Freedom

namespace Ethica.PartV

open PartIII PartIV
variable {Body Idea Object : Type}

theorem e5p1 (represent : Body → Idea) (bodyOrder : Body → Body → Prop)
    (mentalOrder : Idea → Idea → Prop)
    (parallel : ∀ first last, PartII.Path bodyOrder first last ↔
      PartII.Path mentalOrder (represent first) (represent last)) {first last : Body}
    (mental : PartII.Path mentalOrder (represent first) (represent last)) :
    PartII.Path bodyOrder first last :=
  (parallel first last).mpr mental

theorem e5p2 [DecidableEq Object] {former other : Object} (different : other ≠ former)
    (feeling : Affect) :
    attributed other former feeling = ⟨0, 0⟩ ∧ attributed other other feeling = feeling := by
  simp [attributed, different]

theorem e5p3 (adequate active passive : Idea → Prop)
    (law : ActivityLaw adequate active passive)
    (exclusive : ∀ idea, active idea → ¬ passive idea)
    {idea : Idea} (clarified : adequate idea) : ¬ passive idea :=
  exclusive idea ((law idea).1 clarified)

theorem e5p4 (image : Body → Idea) (feature : Body → Object)
    (common : ∀ first second, feature first = feature second)
    (body : Body) : ∃ value, ∀ other, image body = image other → feature other = value :=
  ⟨feature body, fun other same => PartII.e2p38 image feature common other body same.symm⟩

theorem e5p5 (strength simple necessary possible contingent : Nat)
    (felt : 0 < strength) (highest : necessary < simple) (middle : possible < necessary)
    (lowest : contingent < possible) :
    intensity strength necessary < intensity strength simple ∧
    intensity strength possible < intensity strength simple ∧
    intensity strength contingent < intensity strength simple :=
  ⟨ranked felt highest, ranked felt (Nat.lt_trans middle highest),
    ranked felt (Nat.lt_trans lowest (Nat.lt_trans middle highest))⟩

theorem e5p6 (total credited reduced : Nat) (less : reduced < credited)
    (available : credited ≤ total) : total - credited < total - reduced := by omega

theorem e5p7 (burst : Nat) (rate : Nat) (persists : 0 < rate) :
    ∃ horizon : Nat, ∀ time, horizon ≤ time → burst < time * rate := by
  refine ⟨burst + 1, fun time longer => Nat.lt_of_lt_of_le longer ?_⟩
  simpa using Nat.mul_le_mul_left time persists

theorem e5p8 (strength : Nat) (contributes : 0 < strength) (fewer more : Nat)
    (additional : fewer < more) : fewer * strength < more * strength :=
  Nat.mul_lt_mul_of_pos_right additional contributes

theorem e5p9 (smaller larger perSmall perLarge : Nat)
    (many : smaller < larger) (nonzero : 0 < perSmall)
    (fixed : smaller * perSmall = larger * perLarge) : perLarge < perSmall := by
  by_cases lower : perLarge < perSmall
  · exact lower
  · have bound := Nat.mul_le_mul_left larger (Nat.le_of_not_gt lower)
    have strict := e5p8 perSmall nonzero smaller larger many
    omega

theorem e5p10 (arrange : Idea → Body) (image : Body → Idea)
    (available : ∀ idea, image (arrange idea) = idea)
    (order : Idea → Idea → Prop) (first last : Idea) (desired : order first last) :
    ∃ initial final, order (image initial) (image final) := by
  exact ⟨arrange first, arrange last, by rw [available, available]; exact desired⟩

theorem e5p11 (episodes : List Object) (visits : Object → Nat) (added : Object)
    (fresh : 0 < visits added) :
    (episodes.map visits).sum < ((added :: episodes).map visits).sum := by
  simp [fresh]

theorem e5p12 (clear confused : Nat) (advantage : confused < clear)
    (probability : Nat → Nat) (responsive : ∀ lower higher, lower < higher →
      probability lower < probability higher) :
    probability confused < probability clear :=
  responsive _ _ advantage

theorem e5p13_counterexample :
    ∃ first second : Nat → Prop, first ≠ second ∧
      ∀ time, (first time ∨ second time) ↔ first time := by
  refine ⟨fun _ => True, fun time => time = 0, ?_, fun _ => ⟨fun _ => trivial, Or.inl⟩⟩
  intro same
  have impossible : 1 = (0 : Nat) := Eq.mp (congrFun same 1) trivial
  cases impossible

theorem e5p14 (clear : Body → Idea → Prop) (refers : Idea → Prop)
    (conceivable : ∀ body, ∃ idea, clear body idea)
    (ground : ∀ body idea, clear body idea → refers idea) :
    ∀ body, ∃ idea, clear body idea ∧ refers idea := by
  intro body
  obtain ⟨idea, adequate⟩ := conceivable body
  exact ⟨idea, adequate, ground body idea adequate⟩

theorem e5p15 (power less more : Nat) (capable : 0 < power) (increase : less < more)
    (noticed : 0 < less) (love : Nat → Nat)
    (assigned : ∀ degree, love degree = credit degree power) :
    0 < love less ∧ love less < love more := by
  rw [assigned, assigned]
  exact e3p53 power less more capable increase noticed

theorem e5p16 (recurs : Idea → Nat → Prop) (divine : Idea)
    (all : ∀ time, recurs divine time) :
    ∀ other time, recurs other time → recurs divine time :=
  fun _ time _ => all time

theorem e5p17 (perfection : Nat → Int) (constant : ∀ time, perfection time = perfection 0)
    (first last : Nat) : ¬ perfection first < perfection last ∧ ¬ perfection last < perfection first := by
  rw [constant first, constant last]
  omega

theorem e5p18 (adequate active passive hatred : Idea → Prop)
    (law : ActivityLaw adequate active passive)
    (exclusive : ∀ idea, active idea → ¬ passive idea)
    (hates : ∀ idea, hatred idea → passive idea)
    {godIdea : Idea} (clear : adequate godIdea) : ¬ hatred godIdea :=
  fun hostile => e5p3 adequate active passive law exclusive clear (hates godIdea hostile)

theorem e5p19 (returnsLove feelsChange seeksReturn : Prop)
    (response : returnsLove → feelsChange) (immutable : ¬ feelsChange)
    (feasible : seeksReturn → ¬ ¬ returnsLove) : ¬ seeksReturn :=
  fun seek => feasible seek (fun reply => immutable (response reply))

theorem e5p20 (love companions gain : Nat) (positive : 0 < gain) :
    love + companions * gain < love + (companions + 1) * gain := by
  rw [Nat.succ_mul]
  omega

end Ethica.PartV
