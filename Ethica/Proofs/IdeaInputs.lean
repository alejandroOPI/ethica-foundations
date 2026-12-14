import Ethica.Proofs.ActingPredecessors
import Ethica.Proofs.AnswerOrder
import Ethica.Proofs.ConstitutiveDates
import Ethica.Proofs.SourceRoles

namespace Ethica.Proofs.II.IdeaInputs
open I Acting Determination Cancellation AnswerOrder III.EssentialInputs
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {x : X} {w : W} {u : T}

/-- A distinction at the object is visible in at least one test at
its idea. Give designated ideas the corresponding rows, leave other
rows empty and choose one common setting of the source. -/
def Reflects (i : Ideas f) (m : Mechanism f Act K D) :=
  ∀ g, Root f g → ∀ x k v z, m.answer g x k v ≠ m.answer g x k z →
    ∃ row, m.answer g (i.idea x) k (setSource g row (push i.idea i.object v)) ≠
      m.answer g (i.idea x) k (setSource g row (push i.idea i.object z))

theorem fromTests (law : SameTests i.idea m) : Reflects i m := by
  intro g r x k v z diff
  apply Classical.byContradiction
  intro no
  have eq := (law g r x k (push i.idea i.object v) (push i.idea i.object z)).mpr
    fun row => Classical.byContradiction fun ne => no ⟨row,ne⟩
  rw [cancel i.faithful,cancel i.faithful] at eq
  exact diff eq

def paired (i : Ideas f) (m : Mechanism f Act K D) (a b : X × K) :=
  m.uses a b ∧ m.uses (i.idea a.1,a.2) (i.idea b.1,b.2)

/-- The exact condition on the input lists. An adequate list for
the objects can be chosen inside both declarations. -/
theorem overlapIff :
    supports m (paired i m) ↔
      ∃ links, supports m links ∧ ∀ y j x k, links (y,j) (x,k) →
        m.uses (i.idea y,j) (i.idea x,k) := by
  classical
  constructor
  · exact fun ok => ⟨_,ok,fun _ _ _ _ use => use.2⟩
  rintro ⟨links,ok,inside⟩ g r x k v z common
  let mix : Table X K D := fun y j => if m.uses (y,j) (x,k) then v y j else z y j
  refine (declared m g r x k v mix (fun y j use => by simp [mix,use])).trans ?_
  apply ok g r
  intro y j use
  unfold mix
  split
  · rename_i yes
    exact common _ _ ⟨yes,inside y j x k use⟩
  rfl

/-- Use just the direction of II.7 which reflects differences.
No bound on the number of consulted inputs is needed. -/
theorem overlap (test : Reflects i m) : supports m (paired i m) := by
  apply overlapIff.mpr
  refine ⟨fun a b => m.uses (i.idea a.1,a.2) (i.idea b.1,b.2),?_,fun _ _ _ _ => id⟩
  intro g r x k v z common
  apply Classical.byContradiction
  intro diff
  obtain ⟨row,changed⟩ := test g r x k v z diff
  apply changed
  apply declared m g r
  intro y j use
  unfold setSource push
  split
  · rfl
  split
  · rename_i eq
    apply common
    change m.uses (i.idea (i.object y),j) (i.idea x,k)
    rw [eq]
    exact use
  rfl

/-- The six laws of the dated I.28 argument, shared by both
orders. No claim about ideas or the existence of an input. -/
structure Exercise (q : Scope f T) (t : History f (W × T) Act) (m : Mechanism f Act K D)
    (w : W) (u : T) : Prop where
  law : Governed t m
  positive : ∀ v y b, t.acts v y b → Supplied t m v y
  dates : Dates q t
  laws : DatedLaws q
  classify : Classified q m
  ready : ∀ y b, t.acts (w,u) y b → Ready t m (w,u) y

def trim {g : X} (r : Root f g) (ok : supports m (paired i m)) : Mechanism f Act K D :=
  { m with
    uses := paired i m
    causal := fun _ _ edge => m.causal _ _ edge.1
    answer := fun _ => m.answer g
    localAnswer := fun _ y j v z same =>
      ok g r y j v z fun a k edge => funext fun d => propext (same a k edge d) }

theorem Exercise.trimmed (ex : Exercise q t m w u)
    {g : X} (r : Root f g) (ok : supports m (paired i m)) :
    Exercise q t (trim r ok) w u := by
  have same (v) := r.1.2 _ (t.divine v).1
  refine ⟨?_,fun v y b act k z j use => ex.positive v y b act k z j use.1,ex.dates,ex.laws,?_,?_⟩
  · intro v y b
    rw [ex.law]
    unfold Fits
    rw [same v]
    rfl
  · rintro y z ne ⟨j,k,used⟩
    exact ex.classify _ _ ne ⟨j,k,used.1⟩
  intro y b act
  obtain ⟨a,fit⟩ := ex.ready y b act
  refine ⟨a,fun k => ?_⟩
  have eq := fit k
  rw [same (w,u)] at eq
  exact eq

/-- I.28 chooses the sequence on the restricted list. Every chosen
answer is supplied in the original history. I.26 gives a corresponding
exercise on the side of thought at exactly those questions. -/
theorem lift (h : Ground f) (book : EssenceProduction.Account p N)
    (ex : Exercise q t m w u) (ok : supports m (paired i m))
    (d : Dating i q) (away : Apart q x) (here : q.present x w u) :
    ∃ g, Root f g ∧ ∃ s : Nat → X, s 0 = x ∧ RegressLaws q s ∧
      ∀ n, ModeWithGap q (s n) ∧ q.present (s n) w u ∧ Link q (s (n+1)) (s n) ∧
        ModeWithGap q (i.idea (s n)) ∧ q.present (i.idea (s n)) w u ∧
        Link q (i.idea (s (n+1))) (i.idea (s n)) ∧
        ∃ j k z z', paired i m (s (n+1),j) (s n,k) ∧
          From t m book.makes (w,u) g (s (n+1)) j z ∧
          From t m book.makes (w,u) g (i.idea (s (n+1))) j z' := by
  obtain ⟨g,r,action⟩ := I.p26 h p book ex.law ex.positive
  have cut := ex.trimmed r ok
  obtain ⟨a,ra,s,start,trace,each⟩ := I.p28 h p book cut.law cut.positive cut.dates
    cut.laws cut.classify cut.ready away.limited here
  rw [r.1.2 a ra.1.1.1] at each
  obtain ⟨v,b,no,sub⟩ := away
  have gap (n) : Apart q (s n) := ⟨v,b,trace.2.1 _ _ (start.symm ▸ no) n,sub⟩
  refine ⟨g,r,s,start,trace,fun n => ?_⟩
  obtain ⟨mode,now,link,_,_,_,j,k,z,hit,given⟩ := each n
  have small := ((gap n).next h p d).2.limited
  have active := (d.agreement mode w u).mp now
  obtain ⟨act,does⟩ := (ex.dates _ _ _).mp active
  have directs := (action _ _ _).1.mp does
  obtain ⟨edge,z',supplied⟩ := (directs.2.2 k).1 _ _ hit.2
  have diff : i.idea (s (n+1)) ≠ i.idea (s n) := fun eq =>
    link.1 (by simpa only [i.faithful] using congrArg i.object eq)
  have via := ex.classify _ _ diff ⟨j,k,hit.2⟩
  have mediates := via.resolve_left (fun ⟨_,direct⟩ => small.2 ((I.p21 h q direct).2.2 ex.laws))
  exact ⟨mode,now,link,small,active,⟨diff,mediates.1,mediates.2,edge⟩,j,k,z,z',hit,given,supplied⟩

end Ethica.Proofs.II.IdeaInputs

namespace Ethica.Proofs.II
open I Determination ProductiveNames SourceRoles IdeaInputs
variable {X A W T Act K D N C : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {x : X} {w : W} {u : T}

/-- II.9. A single sequence gives the actual objects and their
thoughts. Each successive thought supplies an answer to its
predecessor. The expression law concerns only actual ideas of modes
with a gap. It does not specify their inputs. -/
theorem p9 (h : Ground f) (book : EssenceProduction.Account p N)
    (c : Concepts f p.express C) (present : Presentations c) (inheritance : Inherits c)
    (need : NeedsSome c) (coherent : ∀ a, Coherent c book.rules a)
    (sep : Separated p book.rules)
    (mental : ∀ y, ModeWithGap q y → q.present y w u → p.express (i.idea y) i.thought)
    (ex : Exercise q t m w u) (test : IdeaInputs.Reflects i m) (d : Dating i q)
    (away : Apart q x) (here : q.present x w u) :
    ∃ g, Root f g ∧ Nonempty (ExplanationBy c) ∧ ∃ s : Nat → X, s 0 = x ∧
      RegressLaws q s ∧ RegressLaws q (i.idea ∘ s) ∧ ∀ n,
        ActualIdea i q d g w u (i.idea (s n)) ∧
        Alone book c (i.idea (s n)) i.thought ∧
        Link q (s (n+1)) (s n) ∧ Link q (i.idea (s (n+1))) (i.idea (s n)) ∧
        IdeaOrder f i (i.idea (s (n+1))) (i.idea (s n)) ∧
        IdeaOrder f i (i.idea (i.idea (s (n+1)))) (i.idea (i.idea (s n))) ∧
        ∃ j k z z', paired i m (s (n+1),j) (s n,k) ∧
          From t m book.makes (w,u) g (s (n+1)) j z ∧
          From t m book.makes (w,u) g (i.idea (s (n+1))) j z' := by
  obtain ⟨g,r,s,start,trace,steps⟩ := lift h book ex (overlap test) d away here
  obtain ⟨a,ra,some,all⟩ := II.p6 h p book c present inheritance need coherent sep
  rw [r.1.2 a ra.1.1.1] at all
  refine ⟨g,r,some,s,start,trace,traceRegress h ex.laws (fun n => (steps n).2.2.2.2.2.1),?_⟩
  intro n
  obtain ⟨mode,now,link,small,active,moves,supply⟩ := steps n
  obtain ⟨cause,_,_,alone⟩ := all _ _ small.1 (mental _ mode now)
  refine ⟨?_,alone,link,moves,p7Edge h.cognition i link.2.2.2,
    p7Edge h.cognition i moves.2.2.2,supply⟩
  unfold ActualIdea
  rw [i.faithful]
  exact ⟨small,mode,rfl,now,(d.realized _ mode w u).mp active,i.thinking _,cause,
    fun _ direct => small.2 ((I.p21 h q direct).2.2 ex.laws)⟩

end Ethica.Proofs.II
