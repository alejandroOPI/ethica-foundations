import Ethica.Proofs.AnswerParts
import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.II.KnowingParts
open I EssenceProduction Contribution ConstitutiveActs ConstituentBody AnswerParts PartII
variable {X A W T Act K D N J L : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}
  {pieces : J → X} {background : X → Prop} {children : J → L → X} {subBg : J → X → Prop}

/-- A second-level contributor is active whenever the person lives.
Among such contributors, only the body itself could have an idea
belonging to the constitutive acts of this individual. -/
theorem boundary (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body)
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j)) (j k) :
    (∀ v, f.holds v person → clock.occurs v (i.idea (children j k))) ∧
    (part (i.idea (children j k)) ↔ children j k = body) := by
  have parent := (border ex thinks only form.toFormation j (form.proper j)).1
  obtain ⟨a,b,use⟩ := (AnswerParts.paired ex.reflects (sub j).toFormation k).2
  have all (v) (live : f.holds v person) : clock.occurs v (i.idea (children j k)) := by
    obtain ⟨act,yes⟩ := (ex.dates _ _ _).mp (parent v live)
    exact (ex.dates _ _ _).mpr (ex.positive _ _ _ yes b _ a use)
  exact ⟨all,fun mem => (only _).mp ⟨mem,fun v =>
    ⟨fun hit => (thinks v).mpr ⟨_,mem,hit⟩,all v⟩⟩,
    fun eq => ((only _).mpr eq).1⟩

/-- Grant the mind even the whole background of the piece. Which
additional ideas would suffice? Necessity uses only reflection. -/
def supplied (i : Ideas f) (part bg extra : X → Prop) (z : X) :=
  part z ∨ (∃ x, bg x ∧ i.idea x = z) ∨ extra z

theorem required (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body)
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j)) (j) {extra : X → Prop}
    (ok : Relative m (i.idea (pieces j)) (supplied i part (subBg j) extra)) :
    ∀ k, children j k ≠ body → extra (i.idea (children j k)) := by
  intro k ne
  rcases (sub j).needed _ (down ex.reflects ok) k with mem|⟨x,bg,eq⟩|hit
  · exact absurd ((boundary ex thinks only form sub j k).2.mp mem) ne
  · have same : x = children j k := by simpa only [i.faithful] using congrArg i.object eq
    exact absurd (same ▸ bg) ((sub j).separate k)
  exact hit

/-- Only sufficiency requires copying the answers, and only at the piece. -/
theorem repair (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = body)
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j)) (j)
    (copy : Copies i m (pieces j)) (extra : X → Prop) :
    Relative m (i.idea (pieces j)) (supplied i part (subBg j) extra) ↔
    ∀ k, children j k ≠ body → extra (i.idea (children j k)) := by
  refine ⟨required ex thinks only form sub j,fun all => ?_⟩
  apply (explains ex.reflects copy (sub j).toFormation
    (stock := supplied i part (subBg j) extra) (fun x bg => .inr (.inl ⟨x,bg,rfl⟩))).mpr
  intro k
  by_cases eq : children j k = body
  · exact .inl ((only _).mpr eq).1
  exact .inr (.inr (all k eq))

/-- II.24. Even granting all background inputs, the constitutive
acts cannot determine the answer for any one piece. Yet the occurrence
of the first act settles the occurrence of every subordinate idea at
a living date. The two tests quantify over different alternatives. -/
theorem incomplete (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j)) :
    ∀ j, (¬ Relative m (i.idea (pieces j)) (supplied i part (subBg j) (fun _ => False))) ∧
      ∀ k, Profiles.Settled (fun w => clock.occurs w (i.idea body))
        (fun w => clock.occurs w (i.idea (children j k))) now := by
  obtain ⟨only,_⟩ := II.p13 h book minimal read ex life typed eligible extended a4 a5 free
  intro j
  constructor
  · intro ok
    have all := required ex life.thinks only form sub j ok
    obtain ⟨u,v,diff⟩ := (sub j).many
    by_cases eq : children j u = body
    · exact all v (fun same => diff ((sub j).distinct (eq.trans same.symm)))
    exact all u eq
  intro k w same
  have obj := ((only body).mpr rfl).2
  have live := (obj w).mp (same.mp ((obj now).mpr life.live))
  have active := (boundary ex life.thinks only form sub j k).1
  exact propext ⟨fun _ => active w live,fun _ => active now life.live⟩

end Ethica.Proofs.II.KnowingParts
