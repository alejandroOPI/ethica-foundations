import Ethica.Proofs.Comparative
import Ethica.Proofs.Reciprocity
import Ethica.Proofs.Endeavour
import Ethica.Proofs.Reflection
import Ethica.PartIV.Freedom

namespace Ethica.Proofs.IV

open PartIII PartIV Affect

variable {S X O V A W Act : Type}

theorem destroysItself {world : World X} (l : III.Life world S Act)
    (positive divine accurate : X → Prop) (included : ∀ x, positive x → divine x)
    (truth : ∀ x, divine x → accurate x)
    (self : ∀ x, world.internalTo x x)
    (asTrue : ∀ x y, accurate x → world.canDestroy x y → accurate y → world.canDestroy y y) :
    ∀ x y, accurate x → positive y → ¬ world.canDestroy x y :=
  e4p1 world positive divine accurate included truth (III.fromPreservation l) self asTrue

/-- Outside data are indexed by things other than the subject.
Joint determination allows interactions with any number of them. -/
def WithOthers (j : II.Judgment S O V) (x : X) (env : S → X → A) :=
  ∀ s t, j.signal s = j.signal t → (∀ y, y ≠ x → env s y = env t y) →
    j.reality s = j.reality t

theorem reportLimits (j : II.Judgment S O V) (passion : III.Passive j) :
    ¬ III.Active j ∧ ∀ {X A : Type} (x : X) (env : S → X → A), WithOthers j x env →
      ∃ s t y, y ≠ x ∧ j.signal s = j.signal t ∧ j.reality s ≠ j.reality t ∧
        env s y ≠ env t y := by
  obtain ⟨act, passive⟩ := III.reportIff j
  refine ⟨fun active => passive.mp passion (act.mp active), ?_⟩
  obtain ⟨s, t, same, differs⟩ := passion
  intro X A x env joint
  apply Classical.byContradiction
  intro none
  exact differs (joint s t same fun y ne =>
    Classical.byContradiction fun diff => none ⟨s,t,y,ne,same,differs,diff⟩)

/-- Keep the entire initial condition fixed. Vary only the incoming
act. The prediction is what the subject's own contribution would do. -/
def survival {world : World X} (l : III.Life world S Act) (x : X) (s : S) (own : Act) :
    II.Judgment Act S Prop where
  signal _ := s
  reality a := l.alive x (l.step s a)
  interpret t := l.alive x (l.step t own)
  supported _ := ⟨own,rfl,rfl⟩

/-- IV.4. Use the second sentence of IV.Ax directly. The destructive
change need only be possible in some live state. The internal alternative
there shows why a law of that initial state alone cannot explain it. -/
theorem possibleEnd {f : I.Frame X A W} {i : II.Ideas f} (m : II.Mind i) (h : I.Ground f)
    {world : World X} (l : III.Life world S Act) (r : PowerOrder X)
    (singular : X → Prop) (human : singular m.body)
    (ax : Destructive r singular world.canDestroy)
    (own : Act) (self : l.internal m.body own) :
    (∃ g, I.Root f g ∧ m.body ≠ g ∧ f.inside m.body g ∧ f.needs m.body g) ∧
    ∃ y s a, singular y ∧ y ≠ m.body ∧ r.less m.body y ∧
      world.canDestroy y m.body ∧ ¬ world.internalTo y m.body ∧
      l.alive m.body s ∧ l.source y a ∧ ¬ l.internal m.body a ∧
      l.alive m.body (l.step s own) ∧ ¬ l.alive m.body (l.step s a) ∧
      III.Passive (survival l m.body s own) ∧ ¬ III.Active (survival l m.body s own) := by
  obtain ⟨g, root⟩ := I.root h
  have ne : m.body ≠ g := fun eq => (II.bodyReport m h).2.2.2 (eq.symm ▸ root.1.1.1)
  have part := root.2 m.body
  obtain ⟨path,up,edges⟩ :=
    (p3 r singular (strongerOfDestructive r singular ax) _ human).2.2 _ ax
  have threat : world.canDestroy (path 1) m.body := by
    have atZero := edges 0
    rwa [up.start] at atZero
  obtain ⟨s,a,before,origin,after⟩ := l.destruction _ _ threat
  have safe := l.preserves _ _ _ before self
  have passive : III.Passive (survival l m.body s own) :=
    ⟨own,a,rfl,fun eq => after (Eq.mp eq safe)⟩
  exact ⟨⟨g,root,ne,part.1,part.2.1.resolve_left ne⟩,path 1,s,a,up.members 1,
    (up.above 0).1,(up.above 0).2,threat,III.fromPreservation l _ _ threat,before,origin,
    fun int => after (l.preserves _ _ _ before int),safe,after,passive,(reportLimits _ passive).1⟩

structure Field (X : Type) where
  power : X → Nat
  stronger : ∀ x, ∃ y, power x < power y

variable (field : Field X)

def Field.comparison : PowerOrder X where
  less x y := field.power x < field.power y
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans

/-- On a discrete scale every strict step gains at least one unit.
Here X consists of the singular agents being compared. -/
theorem margin (x : X) : ∀ k, ∃ y, y ≠ x ∧ field.power x + k < field.power y := by
  have ax : Stronger field.comparison (fun _ => True) := by
    intro y _
    obtain ⟨z,gt⟩ := field.stronger y
    exact ⟨z,trivial,gt⟩
  obtain ⟨a,up⟩ := (p3 _ _ ax x trivial).2.1
  have bound (n) : field.power x + n ≤ field.power (a n) := by
    induction n with
    | zero => simp [up.start]
    | succ n ih =>
      have step : field.power (a n) < field.power (a (n+1)) := up.increasing _ _ (Nat.lt_succ_self _)
      omega
  exact fun k => ⟨a (k+1),(up.above k).1,by have := bound (k+1); omega⟩

/-- Auxiliary scores on objects outside the comparison class are
immaterial. It suffices to assign increasing powers within a nonempty
class of singular things. -/
theorem fieldOfSingular (power : X → Nat) (singular : X → Prop)
    (someOne : ∃ x, singular x)
    (higher : ∀ x, singular x → ∃ y, singular y ∧ power x < power y) :
    ∀ z, ∃ y, singular y ∧ power z < power y := by
  obtain ⟨x,hx⟩ := someOne
  let agents : Field {x // singular x} := {
    power := fun a => power a.val
    stronger := by
      intro a
      obtain ⟨y,hy,gt⟩ := higher _ a.property
      exact ⟨⟨y,hy⟩,gt⟩ }
  intro z
  obtain ⟨y,_,gt⟩ := margin agents ⟨x,hx⟩ (power z)
  exact ⟨y.val,y.property,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) gt⟩

/-- Surviving a direct encounter puts a bound on the adversary's
power. The extra protection is finite but may be arbitrarily large.
An unopposed move and a challenge start in the very same live state. -/
theorem protectedEncounter {f : I.Frame X A W} {i : II.Ideas f} (m : II.Mind i) (h : I.Ground f)
    {world : World X} (l : III.Life world S Act) (s : S) (live : l.alive m.body s)
    (own : Act) (self : l.internal m.body own) (meet : X → Act) (shield : Nat)
    (origin : ∀ y, l.source y (meet y))
    (limit : ∀ y, l.alive m.body (l.step s (meet y)) →
      field.power y ≤ field.power m.body + shield) :
    (∃ g, I.Root f g ∧ m.body ≠ g ∧ f.inside m.body g ∧ f.needs m.body g) ∧
    ∃ y, y ≠ m.body ∧ ¬ world.internalTo y m.body ∧ ¬ l.internal m.body (meet y) ∧
      l.alive m.body (l.step s own) ∧ ¬ l.alive m.body (l.step s (meet y)) := by
  obtain ⟨g, root⟩ := I.root h
  have ne : m.body ≠ g := fun eq => (II.bodyReport m h).2.2.2 (eq.symm ▸ root.1.1.1)
  have part := root.2 m.body
  obtain ⟨y, other, stronger⟩ := margin field m.body shield
  have dies : ¬ l.alive m.body (l.step s (meet y)) :=
    fun yes => Nat.not_le_of_gt stronger (limit y yes)
  have out : ¬ l.internal m.body (meet y) := fun own => dies (l.preserves _ _ _ live own)
  exact ⟨⟨g,root,ne,part.1,part.2.1.resolve_left ne⟩, y, other,
    fun inside => out (l.inclusion _ _ _ inside (origin y)), out, l.preserves _ _ _ live self, dies⟩

end Ethica.Proofs.IV
