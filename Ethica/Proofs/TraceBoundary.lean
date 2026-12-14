import Ethica.Proofs.JointContact

namespace Ethica.Proofs.II.TraceBoundary
open I PartII AnswerOrder ConstituentBody ConstitutiveActs III.EssentialInputs PerceptualRange JointContact
variable {X A W T Act K D : Type} {f : Frame X A W}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {x e : X} {w : W} {clock : Clock i q part}

/-- Locate the first transition to an active individual on a causal
chain from a currently absent cause. Both ends belong to this chain. -/
theorem crossing (path : Path f.cause x e)
    (away : ¬ clock.occurs w x) (here : clock.occurs w e) :
    ∃ y z, (x = y ∨ Path f.cause x y) ∧ f.cause y z ∧ (z = e ∨ Path f.cause z e) ∧
      ¬ clock.occurs w y ∧ clock.occurs w z := by
  induction path with
  | edge link => exact ⟨_,_,.inl rfl,link,.inl rfl,away,here⟩
  | @step a b c link tail ih =>
    by_cases present : clock.occurs w b
    · exact ⟨_,_,.inl rfl,link,.inr tail,away,present⟩
    obtain ⟨y,z,route,edge,rest,off,on⟩ := ih present here
    refine ⟨y,z,.inr ?_,edge,rest,off,on⟩
    rcases route with rfl|route
    · exact .edge link
    exact .step link route

theorem unused (ex : Exercises i q t m)
    (away : ¬ clock.occurs w x) (here : clock.occurs w e) :
    ∀ j k, ¬ m.uses (x,j) (e,k) := by
  obtain ⟨b,act⟩ := (ex.dates e w _).mp here
  exact fun j k use => away ((ex.dates x w _).mpr (ex.positive _ _ _ act k x j use))

/-- A perceived idea has an occurring object here, including when
nothing has been assumed about its status as a finite mode. -/
theorem actual {now} (seen : Perceived clock m now w (i.idea e)) :
    clock.occurs w e := by
  obtain ⟨_,_,_,active,_⟩ := seen
  apply Classical.byContradiction
  intro miss
  have gap : Apart q e := ⟨w,clock.time w,miss,fun g s => clock.sources g s w⟩
  exact miss ((clock.dates.agreement gap.limited _ _).mpr active)

/-- Necessary condition with no assumption of effectiveness.
The obstruction also applies to indirect conceptual involvement. -/
theorem boundary (ex : Exercises i q t m) {now}
    (away : ¬ clock.occurs w x) (seen : Perceived clock m now w (i.idea e))
    (analysis : FiniteAnalysis f (· = e))
    (content : Path (IdeaOrder f i) (i.idea x) (i.idea e)) :
    ∃ y z, (x = y ∨ Path f.cause x y) ∧ f.cause y z ∧ (z = e ∨ Path f.cause z e) ∧
      ¬ clock.occurs w y ∧ clock.occurs w z ∧ ∀ j k, ¬ m.uses (y,j) (z,k) := by
  have chain : Path f.cause x e := by
    simpa only [i.faithful] using recoverChain i analysis content (i.faithful e)
  obtain ⟨y,z,pre,link,post,off,on⟩ := crossing chain away (actual seen)
  exact ⟨y,z,pre,link,post,off,on,unused ex off on⟩

theorem incompatible (ex : Exercises i q t m) {now}
    (away : ¬ clock.occurs w x) (seen : Perceived clock m now w (i.idea e))
    (analysis : FiniteAnalysis f (· = e)) (content : IncludesNature f e x) :
    ¬ Effective m := by
  intro effective
  have edge : IdeaOrder f i (i.idea x) (i.idea e) := by
    simpa only [IdeaOrder,i.faithful] using content.1
  obtain ⟨y,z,_,link,_,_,_,missing⟩ := boundary ex away seen analysis (.edge edge)
  obtain ⟨j,k,test⟩ := effective y z link
  exact missing j k (necessary test)

/-- A causal path from the original affection to a second one
transmits the conceptual content of the original contributor. It
need not make that contributor a present input. -/
theorem transmitted (a4 : A4 f) {atBody body now v z}
    (law : Tracks i (Received clock m atBody body) (Perceived clock m now))
    (hit : Contact clock m atBody v body x e)
    (current : Received clock m atBody body w z) (history : Path f.cause e z) :
    Perceived clock m now w (i.idea z) ∧
    Path (IdeaOrder f i) (i.idea x) (i.idea z) ∧
    ∀ c, Content f x c → Content f z c := by
  have start := ((II.p16 a4 physical hit).2.2 i).2
  have full := Path.step start (p7Forward a4 i history)
  have need : Involves f z x := by
    simpa only [i.faithful] using ideaInvolves i full _ (.self _)
  refine ⟨(law z ⟨w,current⟩ w).mp current,full,?_⟩
  rintro (y|attr) mem
  · exact need.trans mem
  obtain ⟨y,used,has⟩ := mem
  exact ⟨y,need.trans used,has⟩

end Ethica.Proofs.II.TraceBoundary
