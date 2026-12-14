import Ethica.Proofs.LiteralVerdict

namespace Ethica.Proofs.II.RenamedQuestions
open I ModeIdentity AnswerOrder III.EssentialInputs SharedSource
variable {X A W K B D : Type} {f : Frame X A W} {r : Reading f} {m : Mechanism f B K D}

/-- Each individual can use its own permutation of the entire test
vocabulary. No constructor, topic or kind of question has to be fixed. -/
structure Keys (X K : Type) where
  send : X → K → K
  back : X → K → K
  left : ∀ x k, back x (send x k) = k
  right : ∀ x k, send x (back x k) = k

def original : Keys X K := ⟨fun _ => id,fun _ => id,fun _ _ => rfl,fun _ _ => rfl⟩

variable {e : Keys X K}

def translate (r : Reading f) (e : Keys X K) (v : Table X K D) : Table X K D :=
  fun x j => v (r.idea x) (e.send x j)

def Compare (r : Reading f) (e : Keys X K) (m : Mechanism f B K D) :=
  ∀ g, Root f g → ∀ x j u v,
    m.answer g x j (translate r e u) = m.answer g x j (translate r e v) ↔
      m.answer g (r.idea x) (e.send x j) u = m.answer g (r.idea x) (e.send x j) v

theorem forward (law : Compare r e m) {y x : X} {j k : K}
    (hit : sensitive m (y,j) (x,k)) :
    sensitive m (r.idea y,e.send y j) (r.idea x,e.send x k) := by
  obtain ⟨g,rt,u,v,same,ne⟩ := hit
  let lift (w : Table X K D) := push r.idea r.object (fun z a => w z (e.back z a))
  have cancelRow (w : Table X K D) : translate r e (lift w) = w := by
    funext z a
    simp [translate,lift,push,r.faithful,e.left]
  refine ⟨g,rt,lift u,lift v,?_,fun eq => ?_⟩
  · intro z a other
    unfold lift push
    split
    · rename_i yes
      apply same
      intro eq
      obtain ⟨h,l⟩ := Prod.mk.inj eq
      apply other
      exact Prod.ext (yes.symm.trans (congrArg r.idea h))
        ((e.right (r.object z) a).symm.trans (by rw [l,h]))
    rfl
  have agree := (law g rt x k _ _).mpr eq
  rw [cancelRow,cancelRow] at agree
  exact ne agree

theorem complete (law : Compare r e m) (eff : Effective m) : Incoming r := by
  intro u x
  constructor
  · intro edge
    obtain ⟨j,k,g,rt,v,w,same,diff⟩ := eff _ _ edge
    let a := e.back x k
    have ne : m.answer g x a (translate r e v) ≠ m.answer g x a (translate r e w) := by
      intro eq
      have hit := (law g rt x a v w).mp eq
      unfold a at hit
      rw [e.right] at hit
      exact diff hit
    have yes : r.idea (r.object u) = u := by
      apply Classical.byContradiction
      intro no
      have eq : translate r e v = translate r e w := by
        funext z b
        apply same
        intro bad
        have eq : r.idea z = u := congrArg Prod.fst bad
        exact no (by rw [← eq,r.faithful])
      exact ne (by rw [eq])
    have hit : sensitive m (r.object u,e.back (r.object u) j) (x,a) := by
      refine ⟨g,rt,_,_,?_,ne⟩
      intro z b other
      apply same
      intro bad
      obtain ⟨h,l⟩ := Prod.mk.inj bad
      apply other
      rw [← h,← l,r.faithful,e.left]
    exact ⟨_,yes,m.causal _ _ (necessary hit)⟩
  rintro ⟨y,rfl,edge⟩
  obtain ⟨j,k,hit⟩ := eff _ _ edge
  exact m.causal _ _ (necessary (forward law hit))

/-- Two different questions asked of this supplier can change some
answers. The recipient and output key may be different in each test. -/
def Multiple (m : Mechanism f B K D) (y : X) :=
  ∃ j k, j ≠ k ∧ (∃ x a, sensitive m (y,j) (x,a)) ∧ ∃ z b, sensitive m (y,k) (z,b)

theorem transfer (law : Compare r e m) {y} (multi : Multiple m y) : Multiple m (r.idea y) := by
  obtain ⟨j,k,diff,⟨x,a,h⟩,z,b,t⟩ := multi
  refine ⟨_,_,?_,⟨_,_,forward law h⟩,_,_,forward law t⟩
  exact fun eq => diff ((e.left y j).symm.trans ((congrArg (e.back y) eq).trans (e.left y k)))

open JointFoundation BodilyJudgment
open PrivationTests (viewer)

/-- A bounded, inhabited set of positive suppliers with this property
prevents every positive shift, regardless of question labels. -/
theorem bounded {d : Reading F} {l : Mechanism F B K D} {p : Keys Nat K}
    (law : Compare d p l) (eff : Effective l) {b n : Nat}
    (positive : 0 < b) (multi : Multiple l b) (bound : ∀ x, Multiple l x → x ≤ n) :
    ∀ x, d.idea x = x := by
  have copy := complete law eff
  obtain ⟨zero,step⟩ := shift copy
  have pos : d.idea 1 ≠ 0 := by
    intro eq
    have bad := congrArg d.object (eq.trans zero.symm)
    rw [d.faithful,d.faithful] at bad
    contradiction
  apply SharedSource.rigidity copy 1 Nat.one_ne_zero
  apply Classical.byContradiction
  intro diff
  have more (i : Nat) : ∃ x, i < x ∧ Multiple l x := by
    induction i with
    | zero => exact ⟨b,positive,multi⟩
    | succ i ih =>
      obtain ⟨x,lt,yes⟩ := ih
      have eq := step (x-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at eq
      exact ⟨_,by omega,transfer law yes⟩
  obtain ⟨x,lt,yes⟩ := more n
  exact Nat.not_lt_of_le (bound _ yes) lt

theorem relay (y : Nat) : Multiple mechanism y ↔ y = viewer.mind := by
  have name (x : Nat) (k j : Key) (hit : sensitive mechanism (y,j) (x,k))
      (other : y ≠ viewer.mind) : j = .name := by
    have h := (necessary hit).2
    cases k with
    | name => contradiction
    | check => exact h
    | report q => exact congrArg Prod.snd h
    | reply =>
      rcases h with h|h
      · exact congrArg Prod.snd h.2
      exact (other (congrArg Prod.fst h)).elim
  constructor
  · rintro ⟨j,k,diff,⟨x,a,h⟩,z,b,t⟩
    exact Classical.byContradiction fun no =>
      diff ((name _ _ _ h no).trans (name _ _ _ t no).symm)
  rintro rfl
  refine ⟨.report 7,.report 8,?_⟩
  refine And.intro (by intro h; cases h) ?_
  exact ⟨
    ⟨7,.reply,(LiteralVerdict.site viewer.mind 7 7).mpr ⟨rfl,rfl,by decide,by decide⟩⟩,
    8,.reply,(LiteralVerdict.site viewer.mind 8 8).mpr ⟨rfl,rfl,by decide,by decide⟩⟩

theorem identity (d : Reading F) :
    (∃ p, Compare d p mechanism) ↔ ∀ x, d.idea x = x := by
  refine ⟨?_,fun same => ⟨original,(LiteralVerdict.rigidity d).mpr same⟩⟩
  rintro ⟨p,law⟩
  exact bounded law effective (by decide : 0 < viewer.mind) ((relay _).mpr rfl)
    (n := viewer.mind) (fun _ h => Nat.le_of_eq ((relay _).mp h))

end Ethica.Proofs.II.RenamedQuestions
