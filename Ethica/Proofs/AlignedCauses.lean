import Ethica.Proofs.IdeaInputs

namespace Ethica.Proofs.II.IdeaInputs
open I Determination SourceRoles ProductiveNames SecondOrder
variable {X A W T Act K D N C : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {x : X} {w : W} {u : T}

/-- Trimming removes declared questions. Every answer at the unique
root stays the same, including answers to hypothetical inputs. -/
theorem trimReflects {g : X} (r : Root f g) (test : Reflects i m) :
    Reflects i (trim r (overlap test)) := by
  intro y ry
  rw [r.1.2 y ry.1.1.1]
  exact test g r

/-- Apply II.9 to the trimmed mechanism. A consultation between
ideas now certifies a consultation between their ideas too. The
second regress is exactly the pointwise image of the first. -/
theorem aligned (h : Ground f) (book : EssenceProduction.Account p N)
    (c : Concepts f p.express C) (present : Presentations c) (inheritance : Inherits c)
    (need : NeedsSome c) (coherent : ∀ a, Coherent c book.rules a)
    (sep : Separated p book.rules)
    (mental : ∀ y, ModeWithGap q y → q.present y w u → p.express (i.idea y) i.thought)
    (ex : Exercise q t m w u) (test : Reflects i m) (d : Dating i q)
    (away : Apart q x) (here : q.present x w u) :
    ∃ g, Root f g ∧ ∃ e : ExplanationBy c, ∃ s : Nat → X,
      Chain d e g w u (i.idea x) s ∧
      Chain d e g w u (i.idea (i.idea x)) (i.idea ∘ s) ∧
      (∀ v a, q.present (i.idea x) v a ↔ q.present (i.idea (i.idea x)) v a) ∧
      ∀ n, ∃ j k z z', paired i m (s (n+1),j) (s n,k) ∧
        From t m book.makes (w,u) g (s (n+1)) j z ∧
        From t m book.makes (w,u) g (i.idea (s (n+1))) j z' := by
  obtain ⟨a,ra,_,all⟩ := II.p6 h p book c present inheritance need coherent sep
  obtain ⟨g,r,⟨e⟩,s,start,_,trace,steps⟩ := II.p9 h book c present inheritance need coherent
    sep mental (ex.trimmed ra (overlap test)) (trimReflects ra test) d away here
  obtain ⟨b,rb,action⟩ := I.p26 h p book ex.law ex.positive
  rw [r.1.2 b rb.1.1.1] at action
  rw [r.1.2 a ra.1.1.1] at all
  have initial := (away.next h p d).2
  refine ⟨g,r,e,i.idea ∘ s,⟨congrArg i.idea start,?_⟩,
    ⟨congrArg i.idea (congrArg i.idea start),?_⟩,sameDate d initial.limited,?_⟩
  · intro n
    obtain ⟨act,only,_,link,_⟩ := steps n
    exact ⟨act,link.1,link.2.2.1,link.2.2.2,only.2.2.2 e⟩
  · intro n
    obtain ⟨⟨mode,obj,canonical,atObj,_,_,_,_⟩,_,_,link,_,_,j,k,_,_,hit,_⟩ := steps n
    have now := canonical ▸ (sameDate d obj w u).mp atObj
    obtain ⟨v,b,no,sub⟩ := initial
    have gap : Apart q (i.idea (s n)) :=
      ⟨v,b,trace.2.1 v b (by simp only [Function.comp_apply,start]; exact no) n,sub⟩
    have other := (gap.next h p d).2.limited
    obtain ⟨cause,_,_,only⟩ := all _ _ other.1 (mental _ mode now)
    have diff : i.idea (i.idea (s (n+1))) ≠ i.idea (i.idea (s n)) :=
      fun eq => link.1 (by simpa only [i.faithful] using congrArg i.object eq)
    have used : m.uses (i.idea (i.idea (s (n+1))),j) (i.idea (i.idea (s n)),k) := hit.2.2
    have via := ex.classify _ _ diff ⟨j,k,used⟩
    have noDirect (y) (direct : q.direct y (i.idea (i.idea (s n)))) :=
      other.2 ((I.p21 h q direct).2.2 ex.laws)
    refine ⟨?_,diff,(via.resolve_left (fun ⟨y,bad⟩ => noDirect y bad)).2,
      m.causal _ _ used,only.2.2.2 e⟩
    unfold ActualIdea
    simp only [Function.comp_apply,i.faithful]
    exact ⟨other,mode,trivial,now,d.complete _ _ _ now,i.thinking _,cause,noDirect⟩
  intro n
  obtain ⟨act,_,_,_,_,_,j,k,_,z,hit,_,given⟩ := steps n
  have live := (sameDate d act.1 w u).mp (act.2.2.1 ▸ (sameDate d act.2.1 w u).mp act.2.2.2.1)
  obtain ⟨v,acts⟩ := (ex.dates _ _ _).mp live
  obtain ⟨_,z',given'⟩ := (((action _ _ _).1.mp acts).2.2 k).1 _ _ hit.2.2
  exact ⟨j,k,z,z',hit.2,given,given'⟩

end Ethica.Proofs.II.IdeaInputs

namespace Ethica.Proofs.II
open I PartII Determination SourceRoles ProductiveNames SecondOrder
variable {X A W T Act K D N C V J : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {body : X} {r : CausalAccount f}

/-- II.20. Identify the first thought using II.11 and II.13. In
the same order of exercise, its idea follows through matching
suppliers. Inclusion in the divine order also holds at a gap. -/
theorem p20 (o : Observer i V) (h : Ground f) (book : EssenceProduction.Account p N)
    (ev : BodyEvidence o p r body J)
    (c : Concepts f p.express C) (present : Presentations c) (inheritance : Inherits c)
    (need : NeedsSome c) (coherent : ∀ a, Coherent c book.rules a)
    (sep : Separated p book.rules)
    (clock : W → T) (calendar : ∀ v, q.present body v (clock v) ↔ f.holds v body)
    (sub : ∀ v g, Substance f g → q.present g v (clock v))
    (mental : ∀ y, ModeWithGap q y → q.present y o.now (clock o.now) → p.express (i.idea y) i.thought)
    (ex : IdeaInputs.Exercise q t m o.now (clock o.now))
    (test : IdeaInputs.Reflects i m) (d : Dating i q) :
    o.subject = body ∧ First o.toActivity (i.idea body) ∧
    ∃ g, Root f g ∧ f.has g i.thought ∧
      Included p i g body ∧ Included p i g (i.idea body) ∧
      (∀ v a, ((∃ b, t.acts (v,a) (i.idea body) b) ↔ q.present body v a) ∧
        ((∃ b, t.acts (v,a) (i.idea (i.idea body)) b) ↔ q.present body v a)) ∧
      ∃ e : ExplanationBy c, ∃ s : Nat → X,
        Chain d e g o.now (clock o.now) (i.idea body) s ∧
        Chain d e g o.now (clock o.now) (i.idea (i.idea body)) (i.idea ∘ s) ∧
        (∀ v a, q.present (i.idea body) v a ↔ q.present (i.idea (i.idea body)) v a) ∧
        ∀ n, ∃ j k z z', IdeaInputs.paired i m (s (n+1),j) (s n,k) ∧
          From t m book.makes (o.now,clock o.now) g (s (n+1)) j z ∧
          From t m book.makes (o.now,clock o.now) g (i.idea (s (n+1))) j z' := by
  obtain ⟨_,eq,_,now,_,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨y,first,_,identity,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  rw [eq] at identity
  obtain ⟨v,gone⟩ := o.absent
  rw [eq] at gone
  have gap : Apart q body := ⟨v,clock v,mt (calendar v).mp gone,sub v⟩
  obtain ⟨g,rooted,paired⟩ := IdeaInputs.aligned h book c present inheritance need coherent sep
    mental ex test d gap ((calendar o.now).mpr now)
  obtain ⟨⟨a,ra,one⟩,next⟩ := gap.next h p d
  obtain ⟨b,rb,two⟩ := (next.next h p d).1
  rw [rooted.1.2 a ra.1.1.1] at one
  rw [rooted.1.2 b rb.1.1.1] at two
  refine ⟨eq,identity ▸ first,g,rooted,rooted.1.1.2.1 _,one,two,?_,paired⟩
  intro v a
  rw [← ex.dates,← ex.dates,← sameDate d next.limited,← sameDate d gap.limited]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Ethica.Proofs.II
