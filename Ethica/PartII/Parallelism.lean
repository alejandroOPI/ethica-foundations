import Ethica.PartI.Necessity

namespace Ethica.PartII

variable {Thing Idea Aspect : Type}

theorem attribute_of_mode (kind : Thing → Aspect) (expresses : Thing → Aspect → Prop)
    (divine : Aspect → Prop) (witness : Thing)
    (characteristic : ∀ thing, expresses thing (kind thing))
    (ground : ∀ thing aspect, expresses thing aspect → divine aspect) :
    divine (kind witness) :=
  ground witness _ (characteristic witness)

theorem e2p3 (conceives : Thing → Idea → Prop) (present : Idea → Prop)
    (relevant : Thing → Prop)
    (capacity : ∀ thing, relevant thing → ∃ idea, conceives thing idea)
    (realized : ∀ thing idea, conceives thing idea → present idea) :
    ∀ thing, relevant thing → ∃ idea, conceives thing idea ∧ present idea := by
  intro thing given
  obtain ⟨idea, represents⟩ := capacity thing given
  exact ⟨idea, represents, realized thing idea represents⟩

theorem e2p4 (content : Idea → Thing → Prop) (complete : Idea → Prop)
    (all : ∀ idea, complete idea → ∀ thing, content idea thing)
    (extensional : ∀ left right, (∀ thing, content left thing ↔ content right thing) → left = right)
    {left right : Idea} (first : complete left) (second : complete right) : left = right :=
  extensional left right fun thing => ⟨fun _ => all right second thing, fun _ => all left first thing⟩

theorem e2p6 (kind : Thing → Aspect) (causes needs : Thing → Thing → Prop)
    (a4 : ∀ source effect, causes source effect → needs effect source)
    (separate : ∀ effect source, needs effect source → kind effect = kind source)
    {source effect : Thing} (cause : causes source effect) : kind source = kind effect :=
  (separate effect source (a4 source effect cause)).symm

theorem e2p5 (kind : Thing → Aspect) (causes : Thing → Thing → Prop)
    (closed : ∀ source effect, causes source effect → kind source = kind effect)
    (thought : Aspect) {object idea : Thing} (thinking : kind idea = thought)
    (external : kind object ≠ thought) : ¬ causes object idea :=
  fun produces => external ((closed object idea produces).trans thinking)

inductive Path (rel : Thing → Thing → Prop) : Thing → Thing → Prop
  | edge {source target} : rel source target → Path rel source target
  | step {source middle target} : rel source middle → Path rel middle target → Path rel source target

theorem map_path (represent : Thing → Idea) (causes : Thing → Thing → Prop)
    (links : Idea → Idea → Prop)
    (preserves : ∀ first second, causes first second → links (represent first) (represent second))
    {first second : Thing} (path : Path causes first second) :
    Path links (represent first) (represent second) := by
  induction path with
  | edge relation => exact .edge (preserves _ _ relation)
  | step relation _ ih => exact .step (preserves _ _ relation) ih

theorem e2p7 (represent : Thing → Idea) (denote : Idea → Thing)
    (inverse : ∀ thing, denote (represent thing) = thing)
    (causes : Thing → Thing → Prop) (links : Idea → Idea → Prop)
    (forward : ∀ first second, causes first second → links (represent first) (represent second))
    (back : ∀ first second, links first second → causes (denote first) (denote second))
    (first second : Thing) : Path causes first second ↔ Path links (represent first) (represent second) := by
  constructor
  · exact map_path represent causes links forward
  · intro path
    simpa only [inverse] using map_path denote links causes back path

theorem one_way_only :
    (∀ first second : Bool, first = second → True) ∧
    Path (fun _ _ : Bool => True) false true ∧ ¬ Path Eq false true := by
  have collapse {first second : Bool} (path : Path Eq first second) : first = second := by
    induction path with
    | edge relation => exact relation
    | step relation _ ih => exact relation.trans ih
  exact ⟨fun _ _ _ => trivial, .edge trivial, fun path => Bool.false_ne_true (collapse path)⟩

theorem e2p8 (formal actual : Thing → Prop) (contained dated : Idea → Prop)
    (represent : Thing → Idea)
    (inclusion : ∀ thing, formal thing → contained (represent thing))
    (datedOnly : ∀ thing, dated (represent thing) → actual thing)
    {thing : Thing} (possible : formal thing) (absent : ¬ actual thing) :
    contained (represent thing) ∧ ¬ dated (represent thing) :=
  ⟨inclusion thing possible, fun present => absent (datedOnly thing present)⟩

theorem e2p9 (represent : Thing → Idea) (causes : Thing → Thing → Prop)
    (links : Idea → Idea → Prop) (actual : Thing → Prop) (dated : Idea → Prop)
    (injective : ∀ first second, represent first = represent second → first = second)
    (preserves : ∀ first second, causes first second → links (represent first) (represent second))
    (realized : ∀ thing, actual thing → dated (represent thing))
    {depth : Nat} {thing : Thing} (chain : PartI.Chain causes actual depth thing) :
    PartI.Chain links dated depth (represent thing) := by
  induction depth generalizing thing with
  | zero => exact realized thing chain
  | succ depth ih =>
    obtain ⟨existsNow, source, distinct, cause, prior⟩ := chain
    exact ⟨realized thing existsNow, represent source, fun same => distinct (injective _ _ same),
      preserves _ _ cause, ih prior⟩

end Ethica.PartII
