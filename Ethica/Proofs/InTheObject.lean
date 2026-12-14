import Ethica.Proofs.ConstitutiveActs
import Ethica.Proofs.IdeaInputs

namespace Ethica.Proofs.II.InTheObject
open I Acting Determination Cancellation AnswerOrder III.EssentialInputs
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {x e : X} {w : W} {u : T} {j k : K}

/-- The one direction of the test comparison used at II.9 suffices
even when the relevant input is specified in advance. -/
theorem reflection (test : IdeaInputs.Reflects i m)
    (hit : sensitive m (x,j) (e,k)) :
    sensitive m (i.idea x,j) (i.idea e,k) := by
  obtain ⟨g,r,v,z,same,diff⟩ := hit
  obtain ⟨row,no⟩ := test g r e k v z diff
  refine ⟨g,r,setSource g row (push i.idea i.object v),
    setSource g row (push i.idea i.object z),?_,no⟩
  intro y h apart
  unfold setSource push
  split
  · rfl
  split
  · rename_i member
    exact same _ _ fun eq => apart (Prod.ext
      (member.symm.trans (congrArg i.idea (congrArg Prod.fst eq))) (Prod.mk.inj eq).2)
  rfl

theorem requires (dates : Dates q t)
    (positive : ∀ v y b, t.acts v y b → Supplied t m v y)
    (hit : sensitive m (x,j) (e,k)) :
    ∀ v s, q.present e v s → q.present x v s := by
  intro v s active
  obtain ⟨b,act⟩ := (dates e v s).mp active
  exact (dates x v s).mpr (positive _ _ _ act k x j (necessary hit))

/-- An occurrence in the object is an actual event for which
the object supplies an indispensable input. -/
def Happens (q : Scope f T) (m : Mechanism f Act K D) (w : W) (u : T) (x e : X) :=
  q.present e w u ∧ ∃ j k, sensitive m (x,j) (e,k)

/-- The idea of the occurrence actually draws on the idea of
the object. This does not require the object to be the sole cause. -/
theorem contribution (h : Ground f) (book : EssenceProduction.Account p N)
    (law : Governed t m) (dates : Dates q t)
    (positive : ∀ v y b, t.acts v y b → Supplied t m v y)
    (test : IdeaInputs.Reflects i m) (d : Dating i q)
    (away : Apart q x) (hit : Happens q m w u x e) :
    Apart q e ∧ Happens q m w u (i.idea x) (i.idea e) ∧
    (∀ v s, q.present (i.idea e) v s → q.present (i.idea x) v s) ∧
    ∃ g, Root f g ∧ Included p i g e ∧ ∃ j k z z',
      IdeaInputs.paired i m (x,j) (e,k) ∧
      sensitive m (i.idea x,j) (i.idea e,k) ∧
      From t m book.makes (w,u) g x j z ∧ From t m book.makes (w,u) g (i.idea x) j z' := by
  obtain ⟨now,j,k,change⟩ := hit
  obtain ⟨v,s,gone,sub⟩ := away
  have omitted : Apart q e := ⟨v,s,mt (requires dates positive change v s) gone,sub⟩
  have mental := reflection test change
  have active := (d.agreement omitted.limited w u).mp now
  obtain ⟨⟨g,r,inside⟩,_⟩ := omitted.next h p d
  obtain ⟨a,ra,action⟩ := I.p26 h p book law positive
  rw [r.1.2 a ra.1.1.1] at action
  obtain ⟨_,act⟩ := (dates _ _ _).mp now
  obtain ⟨_,think⟩ := (dates _ _ _).mp active
  obtain ⟨_,z,left⟩ := (((action _ _ _).1.mp act).2.2 k).1 _ _ (necessary change)
  obtain ⟨_,z',right⟩ := (((action _ _ _).1.mp think).2.2 k).1 _ _ (necessary mental)
  exact ⟨omitted,⟨active,j,k,mental⟩,requires dates positive mental,g,r,inside,j,k,z,z',
    ⟨necessary change,necessary mental⟩,mental,left,right⟩

open ConstitutiveActs

/-- Use the identification stage of II.11. The argument does not
require a limit in kind, a single current idea, or an observer. -/
theorem inMind {part : X → Prop} {person : X}
    (h : Ground f) (book : EssenceProduction.Account p N) (clock : Clock i q part)
    (live : f.holds w person) (away : ∃ v, ¬ f.holds v person)
    (thinks : Thinking f clock.occurs person part) (mental : ∀ y, part y → p.express y i.thought)
    (dep : Dependence i clock.occurs part) (small : FiniteState f clock.occurs person part)
    (reduce : Reduce f clock.occurs person part) (sep : Distinguish i clock.occurs person part)
    (law : Governed t m) (dates : Dates q t)
    (positive : ∀ v y b, t.acts v y b → Supplied t m v y)
    (test : IdeaInputs.Reflects i m) :
    ∃ g x, Root f g ∧ ModeOf f x g ∧ Essential f clock.occurs person part (i.idea x) ∧
      (∀ z, Initial clock.occurs part w z ↔ z = i.idea x) ∧
      ∀ e, Happens q m w (clock.time w) x e →
        Included p i g e ∧ Happens q m w (clock.time w) (i.idea x) (i.idea e) ∧
        (∀ v, clock.occurs v (i.idea e) → f.holds v person) ∧
        ∃ j k z z', IdeaInputs.paired i m (x,j) (e,k) ∧
          sensitive m (i.idea x,j) (i.idea e,k) ∧
          From t m book.makes (w,clock.time w) g x j z ∧
          From t m book.makes (w,clock.time w) g (i.idea x) j z' := by
  obtain ⟨g,x,r,base,first,_,_,_,_,mode,_⟩ :=
    identified h p clock live away thinks mental dep small reduce sep
  refine ⟨g,x,r,mode,base,first,fun e hit => ?_⟩
  obtain ⟨_,active,needs,a,ra,inside,inputs⟩ :=
    contribution h book law dates positive test clock.dates (clock.presence away base).1 hit
  rw [r.1.2 a ra.1.1.1] at inside inputs
  exact ⟨inside,active,fun v here => (base.2 v).mp (needs v _ here),inputs⟩

/-- If only the exercise of the first idea is visible, settling an
event at a living state requires it throughout that person's life.
An event needing that person then has exactly the person's dates. -/
theorem occurrenceOnly {person : X} {part : X → Prop} (clock : Clock i q part)
    (live : f.holds w person) (base : Essential f clock.occurs person part (i.idea x))
    (gap : ModeWithGap q e)
    (need : ∀ v, clock.occurs v (i.idea e) → f.holds v person) :
    (∀ v, (clock.occurs w (i.idea x) ↔ clock.occurs v (i.idea x)) →
      clock.occurs v (i.idea e)) ↔
    ∀ v, q.present e v (clock.time v) ↔ f.holds v person := by
  have current := (base.2 w).mpr live
  constructor
  · intro settled v
    refine (clock.dates.agreement gap v _).trans ⟨need v,fun here => ?_⟩
    exact settled v ⟨fun _ => (base.2 v).mpr here,fun _ => current⟩
  intro all v same
  exact (clock.dates.agreement gap v _).mp ((all v).mpr ((base.2 v).mp (same.mp current)))

end Ethica.Proofs.II.InTheObject
