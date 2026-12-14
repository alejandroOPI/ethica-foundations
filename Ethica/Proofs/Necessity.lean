import Ethica.Proofs.Concepts

namespace Ethica.Proofs.V

open PartIII Affect

variable {X A W S O H Act Point : Type} {f : I.Frame X A W}

/-- Each occurrence contributes one unit of attribution. The
unqualified image attributes the entire episode to the object.
Naming causes shares that same stock of credit. Uncertainty can
also remove grounds for affirming the object's presence. -/
def force (a : Affect) (links : List X) := (III.scale links.length a).desire

theorem forceIff (a : Affect) (links : List X) :
    force a links = IV.vivid a.desire links := by
  simp only [force,III.scale,desire,IV.vivid,Nat.mul_comm,Nat.add_mul]

theorem allocation (a : Affect) (links : List X) (keep : X → Bool) :
    force a links = force a (links.filter keep) + force a (links.filter (fun x => !keep x)) := by
  rw [forceIff,forceIff,forceIff]
  unfold IV.vivid
  rw [← Nat.mul_add,← List.length_append,(List.filter_append_perm keep links).length_eq]

/-- The two filters are independent. One records which credits
remain with the object after its causes are considered. The other
records which grounds survive doubt about its presence. -/
theorem filterForce (a : Affect) (felt : seeks a ∨ avoids a)
    (links : List X) (keep certain : X → Bool) :
    let necessary := links.filter keep
    let uncertain := necessary.filter certain
    force a uncertain ≤ force a necessary ∧ force a necessary ≤ force a links ∧
    (force a necessary < force a links ↔ ∃ x ∈ links, keep x = false) ∧
    (force a uncertain < force a necessary ↔ ∃ x ∈ necessary, certain x = false) ∧
    force a links = force a necessary + force a (links.filter (fun x => !keep x)) := by
  intro necessary uncertain
  have pos : 0 < a.desire := by unfold desire; unfold seeks avoids at felt; omega
  have total := allocation a links keep
  have split := allocation a necessary certain
  have absent (l : List X) (p : X → Bool) (no : ¬ ∃ x ∈ l, p x = false) :
      l.filter p = l := List.filter_eq_self.mpr fun x mem => by
    cases h : p x
    · exact (no ⟨x,mem,h⟩).elim
    · rfl
  refine ⟨split ▸ Nat.le_add_right _ _,total ▸ Nat.le_add_right _ _,⟨?_,?_⟩,⟨?_,?_⟩,total⟩
  · intro strict
    exact Classical.byContradiction fun no =>
      Nat.lt_irrefl _ (show force a links < force a links by simpa only [necessary,absent links keep no] using strict)
  · rintro ⟨x,mem,removed⟩
    have nonempty : 0 < (links.filter (fun y => !keep y)).length :=
      List.length_pos_iff.mpr fun nil => by
        have found : x ∈ links.filter (fun y => !keep y) := List.mem_filter.mpr ⟨mem,by simp [removed]⟩
        simp [nil] at found
    have count := (List.filter_append_perm keep links).length_eq
    rw [List.length_append] at count
    exact III.scaledComparison a felt (shared := necessary.length) (sole := links.length) (by unfold necessary; omega)
  · intro strict
    exact Classical.byContradiction fun no =>
      Nat.lt_irrefl _ (show force a necessary < force a necessary by
        simpa only [uncertain,absent necessary certain no] using strict)
  · rintro ⟨x,mem,removed⟩
    let missing := necessary.filter (fun y => !certain y)
    have nonempty : missing ≠ [] := by
      have found : x ∈ missing := List.mem_filter.mpr ⟨mem,by simp [removed]⟩
      intro nil
      simp [nil] at found
    have more := IV.modalSalience _ pos uncertain missing nonempty
    rw [← forceIff,← forceIff] at more
    have eq : force a (missing ++ uncertain) = force a necessary := by
      rw [forceIff,forceIff]
      unfold IV.vivid
      rw [List.length_append,Nat.add_comm,← List.length_append]
      exact congrArg _ (List.filter_append_perm certain necessary).length_eq
    rwa [eq] at more

/-- A simple image names the object alone. No fact about the
object's actual freedom is inferred from this omission of causes. -/
def simpleImage (x : X) : III.ActImage X := ⟨(· = x),(· = x)⟩

/-- The measured comparison of V.5. Every portion of this one
feeling is counted. A repeated entry has the effect of extra weight.
Doubt can remove further support for the object's presence. -/
theorem p5 {T P Q : Type} (a : Affect) (felt : seeks a ∨ avoids a)
    (c : Context T P X) (d : Context T Q X) (x : X) (positive : Bool)
    (same : ∀ u, d.feeling positive u ↔ c.feeling positive u)
    (necessary : III.ActImage X)
    (first : (simpleImage x).Represents x c positive)
    (second : necessary.Represents x d positive) (forced : necessary.compelled x)
    (links : List T) (all : ∀ u, u ∈ links ↔ c.feeling positive u)
    (keep certain : T → Bool)
    (credit : ∀ u, u ∈ links → (keep u = true ↔ d.cause x u)) :
    let shared := links.filter keep
    let uncertain := shared.filter certain
    force a uncertain ≤ force a shared ∧ force a shared ≤ force a links ∧
    (force a shared < force a links ↔ ∃ y u, y ≠ x ∧ necessary.action y ∧
      d.feeling positive u ∧ d.cause y u ∧ ¬ d.cause x u) ∧
    (III.ActImage.exclusive d positive → force a shared < force a links) ∧
    (force a uncertain < force a shared ↔ ∃ u ∈ shared, certain u = false) ∧
    force a links = force a shared + force a (links.filter (fun u => !keep u)) := by
  intro shared uncertain
  obtain ⟨whole,sub,criterion,strict⟩ := III.dividedAgency c d x positive same (simpleImage x)
    necessary first second ⟨fun _ eq => eq,fun _ eq => eq⟩ forced
  obtain ⟨weak,le,diff,less,total⟩ := filterForce a felt links keep certain
  have bridge : force a shared < force a links ↔
      III.properPart (d.attachment x positive) (c.attachment x positive) := by
    rw [diff]
    constructor
    · rintro ⟨u,mem,no⟩
      exact ⟨sub,u,(whole u).mpr ((all u).mp mem),fun yes =>
        Bool.false_ne_true (no.symm.trans ((credit u mem).mpr ((d.attachmentIff x positive u).mp yes).2))⟩
    · rintro ⟨_,u,was,gone⟩
      have good := (whole u).mp was
      have mem := (all u).mpr good
      exact ⟨u,mem,Bool.eq_false_iff.mpr fun yes =>
        gone ((d.attachmentIff x positive u).mpr ⟨(same u).mpr good,(credit u mem).mp yes⟩)⟩
  exact ⟨weak,le,bridge.trans criterion,fun unique => bridge.mpr (strict unique),less,total⟩

/-- Consequence for a specified act when all perceived determinants
match the causes of its event. Credit may still overlap. -/
def Eases (t : I.History f H Act) (w : H) (x : X) (act : Act) :=
  ∀ {T P Q : Type} (a : Affect), seeks a ∨ avoids a →
    ∀ (c : Context T P X) (d : Context T Q X) (positive : Bool),
    (∀ u, d.feeling positive u ↔ c.feeling positive u) →
    (simpleImage x).Represents x c positive →
    (III.ActImage.atAction x t w act).Represents x d positive →
    ∀ links : List T, (∀ u, u ∈ links ↔ c.feeling positive u) →
    ∀ keep : T → Bool, (∀ u, u ∈ links → (keep u = true ↔ d.cause x u)) →
      (force a (links.filter keep) < force a links ↔
        ∃ y u, y ≠ x ∧ I.Determines t w y x act ∧ d.feeling positive u ∧
          d.cause y u ∧ ¬ d.cause x u) ∧
      (III.ActImage.exclusive d positive → force a (links.filter keep) < force a links)

theorem effectOfNecessity {t : I.History f H Act} {w : H} {x : X} {act : Act}
    (forced : (III.ActImage.atAction x t w act).compelled x) : Eases t w x act := by
  intro T P Q a felt c d positive same first second links all keep credit
  have result := p5 a felt c d x positive same _ first second forced links all keep (fun _ => true) credit
  exact ⟨result.2.2.1,result.2.2.2.1⟩

/-- In a causal explanation the transferred and retained links
can involve the same object. Mark their roles before counting. -/
theorem redistribution (a : Affect) (felt : seeks a ∨ avoids a)
    (kept causes : List X) (redirect : causes ≠ []) :
    force a kept < force a (causes ++ kept) ∧
    force a causes = force a (causes ++ kept) - force a kept := by
  let links : List (X ⊕ X) := causes.map Sum.inl ++ kept.map Sum.inr
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ redirect
  have result := filterForce a felt links Sum.isRight (fun _ => true)
  have strict := result.2.2.1.mpr ⟨Sum.inl x,List.mem_append_left _ (List.mem_map.mpr ⟨x,mem,rfl⟩),rfl⟩
  have remain : links.filter Sum.isRight = kept.map Sum.inr := by
    have off : causes.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    have onCue : kept.filter (fun _ => true) = kept := List.filter_eq_self.mpr (by simp)
    simp [links,List.filter_map,Function.comp_def,off,onCue]
  rw [remain] at strict
  have less : force a kept < force a (causes ++ kept) := by
    simpa only [force,links,List.length_append,List.length_map] using strict
  refine ⟨less,?_⟩
  rw [forceIff,forceIff,forceIff]
  simp [IV.vivid,Nat.mul_add]

/-- An idea of the particular thing together with the law of
its source supplies a prediction of its action. -/
def prediction (i : II.Ideas f) (o : I.Order f H Act) (g : X)
    (thing : S → X) (j : II.Judgment S O Act)
    (correct : ∀ s, o.law g (thing s) = j.reality s) :
    II.Judgment S (O × X) Act where
  signal s := (j.signal s,i.idea (thing s))
  reality := j.reality
  interpret report := o.law g (i.object report.2)
  supported s := ⟨s,rfl,by rw [i.faithful,correct]⟩

/-- A finite number of explanatory steps. The list records steps,
so the argument does not silently require an acyclic causal graph. -/
def predecessors (chain : Nat → X) (depth : Nat) :=
  (List.range depth).map (fun n => chain (n+1))

theorem p6 (h : I.Ground f) (p : I.Production f) (o : I.Order f H Act)
    (real : I.Realizes p o) (i : II.Ideas f) (q : I.Scope f Point) (origin : I.Origin q)
    (laws : I.DatedLaws q)
    (thing : S → X) (j : II.Judgment S O Act)
    (actual : ∀ s, ∃ w, o.acts w (thing s) (j.reality s)) :
    ∃ g, I.Root f g ∧ ∃ correct : ∀ s, o.law g (thing s) = j.reality s,
      let k := prediction i o g thing j correct
      (∀ w s, I.Determines o.history w g (thing s) (k.interpret (k.signal s))) ∧
      III.Active k ∧ ¬ III.Passive k ∧
      (III.Passive j → IV.adds (IV.pool j.signal (fun _ => (none : Option X)))
        (IV.pool j.signal (fun s => some (i.idea (thing s))))) ∧
      ∀ s, I.ModeWithGap q (thing s) →
        (∀ w, (III.ActImage.atAction (thing s) o.history w (j.reality s)).compelled (thing s) ∧
          Eases o.history w (thing s) (j.reality s)) ∧
        ∃ chain : Nat → X, chain 0 = thing s ∧
          (∀ n, chain (n+1) ≠ chain n ∧ f.cause (chain (n+1)) (chain n)) ∧
          ∀ depth, 0 < depth → ∀ a : Affect, seeks a ∨ avoids a →
            ∀ kept : List X,
              force a kept < force a (predecessors chain depth ++ kept) ∧
              (III.scale (predecessors chain depth).length a).desire =
                force a (predecessors chain depth ++ kept) - force a kept := by
  obtain ⟨g,r,fixed⟩ := I.uniqueActions h p o real
  have law (w x act) (occurs : o.acts w x act) : act = o.law g x := by
    rw [((o.rule w x act).mp occurs).2,r.1.2 _ (o.divine w).1]
  have correct (s) : o.law g (thing s) = j.reality s := by
    obtain ⟨w,yes⟩ := actual s
    exact (law w _ _ yes).symm
  refine ⟨g,r,correct,?_⟩
  intro k
  have right (s) : k.interpret (k.signal s) = j.reality s := by
    change o.law g (i.object (i.idea (thing s))) = _
    rw [i.faithful,correct]
  have clear : II.Adequate k := fun u v eq =>
    (right u).symm.trans ((congrArg k.interpret eq).trans (right v))
  refine ⟨?_,(activeOfClear _ clear).1,(activeOfClear _ clear).2,?_,?_⟩
  · intro w s
    obtain ⟨act,determined,_⟩ := fixed w (thing s)
    rwa [right,← correct,← law _ _ _ determined.1]
  · intro passive
    apply IV.benefitOfExchange
    intro known
    apply (III.reportIff j).2.mp passive
    exact fun u v same => clear u v (Prod.ext same (known u v same))
  · intro s finite
    constructor
    · intro w
      obtain ⟨act,determined,_⟩ := fixed w (thing s)
      have eq := (law w _ _ determined.1).trans (correct s)
      have different : g ≠ thing s := fun same => finite.1 (same ▸ r.1.1.1)
      have driver : I.Determines o.history w g (thing s) (j.reality s) := eq ▸ determined
      have forced : (III.ActImage.atAction (thing s) o.history w (j.reality s)).compelled (thing s) :=
        ⟨g,different,driver⟩
      exact ⟨forced,effectOfNecessity forced⟩
    obtain ⟨chain,start,step⟩ := I.regress h q laws origin finite
    refine ⟨chain,start,fun n => ⟨(step n).2.1,(step n).2.2.2.2⟩,?_⟩
    intro depth positive a felt kept
    have redirect : predecessors chain depth ≠ [] := List.length_pos_iff.mp
      (by simpa [predecessors] using positive)
    exact redistribution a felt kept _ redirect

end Ethica.Proofs.V
