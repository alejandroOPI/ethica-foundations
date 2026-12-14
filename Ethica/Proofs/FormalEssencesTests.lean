import Ethica.Proofs.FormalEssences
import Ethica.Proofs.AnswerOrderTests

namespace Ethica.Proofs.II.FormalEssenceTests
open I EssenceProduction ProductiveNames SourceRoles Formation Conception FormalEssences AnswerOrderTests

theorem need : NeedsSome concepts :=
  fun x _ => ⟨.inl (channel x),fun _ used => used⟩

theorem consistent (c) : Coherent concepts rules c := by
  intro a b ha hb
  have eq : a = b := ha.trans hb.symm
  subst b
  exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩

def revised (profile : Nat → Nat) (zero : profile 0 = 0) : Account system (Nat → Prop) :=
  { book with
    constitution := { profiles frame with
      essence := fun x => frame.has (profile x)
      d4 := by intro s sub; rw [Witness.only sub,zero]; rfl }
    unique := fun _ _ eq => eq
    transfer := fun y x _ edge => ground.cognition _ _ edge }

variable {profile : Nat → Nat} {zero : profile 0 = 0}

theorem available (x : Nat) :
    Available (revised profile zero).constitution model
      ((revised profile zero).constitution.essence 0) mental object x := by
  obtain ⟨mem,rep⟩ := represents x
  refine ⟨idea x,mem,rep,.byInputs (fun _ _ => mem)
    (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_⟩
  intro g _ ks offers _
  exact ⟨model.answer g (idea x) () (table model offers),fun k _ => by cases k; rfl⟩

theorem form : FormationLaw (revised profile zero) model mental object := by
  constructor
  · intro s sub
    rw [Witness.only sub]
    exact ⟨1,available 1⟩
  · intro s sub
    rw [Witness.only sub]
    rintro a x req mode ⟨_,rfl⟩ _ _
    exact ⟨0,rfl,available 0⟩
  rintro _ _ a x _ _ ⟨_,rfl⟩ _ _ _
  refine ⟨idea x,(represents x).1,(represents x).2,fun _ _ => (represents x).1,?_⟩
  intro g _ ks offers _
  exact ⟨model.answer g (idea x) () (table model offers),fun k _ => by cases k; rfl⟩


theorem transfer : Transfer concepts := by
  intro x a mode hit u yes
  have eq : channel x = a := hit.resolve_left (fun e => mode (e.symm ▸ Witness.sub))
  subst a
  exact yes

theorem a2 : AttributeA2 frame (fun a => concepts.conceive a (· = key concepts a)) :=
  fun _ _ _ _ _ => rfl

theorem distinctLabels {u v : Nat} (eq : frame.has u = frame.has v) : u = v := by
  have test (k) : (u = 0 ∨ u = k + 1) ↔ (v = 0 ∨ v = k + 1) :=
    Iff.of_eq (congrFun eq k)
  have right := test (u-1)
  have left := test (v-1)
  have extra := test (u+v)
  omega

def label (x : Nat) := if x = 0 then 0 else channel x + 1

/-- In the first constitution all positive even modes share a
nature. Its single component determines which concept is needed. -/
theorem reciprocal : Reciprocal (revised label rfl) concepts := by
  refine ⟨fun n s => ∀ a, n a → s (.inl a),?_⟩
  intro x mode s
  have pos : x ≠ 0 := fun e => mode (e.symm ▸ Witness.sub)
  change s (.inl (channel x)) ↔ ∀ a, label x = 0 ∨ label x = a+1 → s (.inl a)
  simp [label,pos]

theorem gap : ¬ frame.holds false 1 := by simp [frame,mental]

theorem mode (x : Nat) (pos : x ≠ 0) : ¬ Substance frame x := fun s => pos (Witness.only s)

abbrev stock (a : Nat) : Stock Nat Nat Nat := (· = key concepts a)

theorem blocked : ¬ AvailableFrom concepts 1 (stock 2) := by
  rintro ⟨s,forms,sub⟩
  have eq : channel 1 = 2 := Sum.inl.inj (sub (.inl (channel 1)) forms)
  exact (by decide : channel 1 ≠ 2) eq

theorem forced (x : Nat) :
    Forced (revised profile zero) (fun a => stock (channel x) (key concepts a)) x :=
  forcedIff.mpr ⟨_,direct x,rfl⟩

/-- The state without 1 still carries its idea. Supplying the
concept of attribute 1 suffices. Supplying only 2 fails. -/
theorem realized :
    ¬ frame.holds false 1 ∧ Necessary frame (idea 1) ∧ Acting live false (idea 1) ∧
    ManyWays (Formation.Content system mental object (idea 0)) (frame.has 0) ∧
    Comprehended (revised label rfl) concepts model mental object (idea 0) (idea 1) (stock 1) ∧
    ¬ Under (revised label rfl) concepts ((revised label rfl).constitution.essence 1) (stock 2) := by
  obtain ⟨g,i,r,each,many,all⟩ := II.p8 ground system (revised label rfl) concepts
    transfer a2 need consistent growth reciprocal thoughts object form calendar enacts closed
  have same : i = idea := by
    funext x
    exact (unique (each x).1).symm.trans (congrArg idea (each x).2.1)
  subst i
  rw [Witness.only r.1.1.1] at many all
  have iff := (all 1 false gap).2
  refine ⟨gap,(each 1).2.2.1,(each 1).2.2.2 false,many,(iff _).mp ?_,fun under => ?_⟩
  · exact underIff.mpr ⟨1,mode 1 (by decide),rfl,forced 1⟩
  exact blocked ((iff _).mp under).2.2

/-- Change only the formal essence assigned to 1. The frame,
mechanism, stocks, histories and derivations stay fixed. -/
def merge (x : Nat) := if x = 1 then label 3 else label x

theorem sameDates {x y : Nat} (mx : ¬ Substance frame x) (my : ¬ Substance frame y)
    (eq : (revised merge rfl).constitution.essence x =
      (revised merge rfl).constitution.essence y) : ∀ w, frame.holds w x ↔ frame.holds w y := by
  have hx : x ≠ 0 := fun e => mx (e.symm ▸ Witness.sub)
  have hy : y ≠ 0 := fun e => my (e.symm ▸ Witness.sub)
  have same : merge x = merge y := distinctLabels eq
  have even (n : Nat) (pos : n ≠ 0) : mental n ↔ merge n = 1 := by
    unfold mental merge label AnswerOrderTests.channel
    split
    · rename_i one
      subst n
      decide
    split <;> omega
  intro w
  change x = 0 ∨ mental x ∨ w = true ↔ y = 0 ∨ mental y ∨ w = true
  rw [even x hx,even y hy,same]
  simp [hx,hy]

theorem collision :
    ¬ frame.holds false 1 ∧ ¬ frame.holds false 3 ∧
    Under (revised merge rfl) concepts ((revised merge rfl).constitution.essence 1) (stock 2) ∧
    ¬ Comprehended (revised merge rfl) concepts model mental object (idea 0) (idea 1) (stock 2) ∧
    ¬ Shared (revised merge rfl) concepts := by
  have hit : Under (revised merge rfl) concepts
      ((revised merge rfl).constitution.essence 1) (stock 2) :=
    underIff.mpr ⟨3,mode 3 (by decide),rfl,forced 3⟩
  refine ⟨gap,by simp [frame,mental],hit,fun yes => blocked yes.2.2,?_⟩
  have test := (tests ground (revised merge rfl) concepts transfer a2 need consistent
    (separates growth)).1
  exact fun share => blocked (((price ground test).mpr share 1 false gap _).mp hit)

/-- Even actual formation by II.3 and full causal correspondence by
II.7 hold in the failed case. The defect is in the essence assignment. -/
theorem stillParallel :
    (∀ x, Necessary frame (idea x) ∧ ∀ w, Acting live w (idea x)) ∧
    (∀ x y, frame.cause x y ↔ frame.cause (idea x) (idea y)) ∧
    (∀ x y, PartII.Path frame.cause x y ↔ PartII.Path frame.cause (idea x) (idea y)) ∧
    ¬ Reciprocal (revised merge rfl) concepts := by
  obtain ⟨_,_,i,_,_,_,each,_⟩ := II.p3 ground system (revised merge rfl) concepts
    access.presentations access.inherits thoughts (consistent _) (separates growth) object
    form calendar enacts closed
  have same : i = idea := by
    funext x
    exact (unique (each x).1).symm.trans (congrArg idea (each x).2.1)
  subst i
  obtain ⟨edges,paths,_⟩ := II.p7 ground ideas modal model (AnswerOrder.active ground mental) law
  exact ⟨fun x => ⟨(each x).2.2.2.2.1,(each x).2.2.2.2.2.1⟩,edges,paths,
    fun d2 => collision.2.2.2.2 (d2.shared ground)⟩

end Ethica.Proofs.II.FormalEssenceTests
