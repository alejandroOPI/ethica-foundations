import Ethica.Proofs.Principles

namespace Ethica.Proofs.I

variable {X A W : Type} {f : Frame X A W}

namespace Counting

/-- I.8 scholium 2. Fix a domain of candidates and vary which of them
are included. Retain precisely the obligations that need no external
contributions. These populations need not be physically possible worlds. -/
def Forced (r : CausalAccount f) (k : X → Prop) (claim : (X → Prop) → Prop) :=
  ∀ p : X → Prop, (∀ x, p x → k x) →
    (∀ x, k x → SelfGrounded f r x → p x) → claim p

def AtLeast (n : Nat) (p : X → Prop) :=
  ∃ xs : List X, xs.Nodup ∧ xs.length = n ∧ ∀ x ∈ xs, p x

def Exactly (n : Nat) (p : X → Prop) := AtLeast n p ∧ ¬ AtLeast (n+1) p

def NoExactPlural (r : CausalAccount f) (k : X → Prop) :=
  ∀ n, 2 ≤ n → ¬ Forced r k (Exactly n)

def NoForcedPlural (r : CausalAccount f) (k : X → Prop) :=
  ¬ Forced r k (AtLeast 2)

variable (r : CausalAccount f) (k : X → Prop)

theorem fixedPopulation (own : ∀ x, k x → SelfGrounded f r x) (claim : (X → Prop) → Prop) :
    Forced r k claim ↔ claim k := by
  constructor
  · exact fun h => h k (fun _ => id) (fun _ m _ => m)
  · intro h p subset includes
    have eq : p = k := funext fun x => propext ⟨subset x, fun m => includes x m (own x m)⟩
    exact eq.symm ▸ h

theorem forcedLowerBound (n : Nat) :
    Forced r k (AtLeast n) ↔ AtLeast n (fun x => k x ∧ SelfGrounded f r x) := by
  constructor
  · exact fun h => h _ (fun _ m => m.1) (fun _ m g => ⟨m,g⟩)
  · rintro ⟨xs,nd,len,members⟩ p _ includes
    exact ⟨xs,nd,len,fun x h => includes x (members x h).1 (members x h).2⟩

theorem forcedExact (n : Nat) :
    Forced r k (Exactly n) ↔ Exactly n k ∧ ∀ x, k x → SelfGrounded f r x := by
  constructor
  · intro h
    have full := h k (fun _ => id) (fun _ m _ => m)
    refine ⟨full, ?_⟩
    obtain ⟨xs,nd,len,members⟩ := (forcedLowerBound r k n).mp
      (fun p sub inc => (h p sub inc).1)
    intro x m
    apply Classical.byContradiction
    intro no
    apply full.2
    refine ⟨x :: xs,List.nodup_cons.mpr ⟨fun hx => no (members x hx).2,nd⟩,
      by simp [len],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact m
    · exact (members y h').1
  · exact fun h => (fixedPopulation r k h.2 _).mpr h.1

def Outside (f : Frame X A W) (r : CausalAccount f) (w : W) (x : X) :=
  ∃ y, y ≠ x ∧ f.cause y x ∧ r.exerts w y x

theorem contribution {w : W} {x : X} (here : f.holds w x) (notOwn : ¬ SelfGrounded f r x) :
    Outside f r w x := by
  obtain ⟨req,rule,active⟩ := r.covers w x here
  apply Classical.byContradiction
  intro none
  have empty : req = fun _ => False := by
    funext y
    exact propext ⟨fun hy => none ⟨y,r.external x req rule y hy,
      r.produces x req rule y hy,active y hy⟩,False.elim⟩
  rw [empty] at rule
  exact notOwn rule

theorem someExternal {n : Nat} (plural : 2 ≤ n) (count : Exactly n k)
    (neutral : NoExactPlural r k) :
    ∃ x, k x ∧ ¬ SelfGrounded f r x := by
  apply Classical.byContradiction
  intro all
  exact neutral n plural ((forcedExact r k n).mpr ⟨count,fun x m =>
    Classical.byContradiction fun no => all ⟨x,m,no⟩⟩)

theorem twenty (w : W) (here : ∀ x, k x → f.holds w x) (count : Exactly 20 k)
    (neutral : NoExactPlural r k) : ∃ x, k x ∧ Outside f r w x := by
  obtain ⟨x,m,no⟩ := someExternal r k (by decide : 2 ≤ 20) count neutral
  exact ⟨x,m,contribution r (here x m) no⟩

/-- Counting those present is different from counting all candidates. -/
def Present (f : Frame X A W) (k : X → Prop) (w : W) (x : X) := k x ∧ f.holds w x

theorem censusDilemma (w : W) {n : Nat} (plural : 2 ≤ n)
    (count : Exactly n (Present f k w)) (neutral : NoExactPlural r k) :
    (∃ x, Present f k w x ∧ Outside f r w x) ∨ (∃ x, k x ∧ ¬ f.holds w x) := by
  by_cases missing : ∃ x, k x ∧ ¬ f.holds w x
  · exact Or.inr missing
  have here : ∀ x, k x → f.holds w x :=
    fun x h => Classical.byContradiction fun absent => missing ⟨x,h,absent⟩
  have eq : Present f k w = k := funext fun x =>
    propext ⟨And.left,fun h => ⟨h,here x h⟩⟩
  rw [eq] at count
  obtain ⟨x,h,no⟩ := someExternal r k plural count neutral
  exact Or.inl ⟨x,⟨h,here x h⟩,contribution r (here x h) no⟩

def Uniform (r : CausalAccount f) (k : X → Prop) :=
  ∀ x y, k x → k y → SelfGrounded f r x → SelfGrounded f r y

theorem eachExternal {n : Nat} (plural : 2 ≤ n) (count : Exactly n k)
    (neutral : NoExactPlural r k) (uniform : Uniform r k) (w : W)
    (here : ∀ x, k x → f.holds w x) : ∀ x, k x → Outside f r w x := by
  obtain ⟨y,m,no⟩ := someExternal r k plural count neutral
  exact fun x h => contribution r (here x h) (fun own => no (uniform x y h m own))

theorem twoIff : AtLeast 2 k ↔ ∃ x y, k x ∧ k y ∧ x ≠ y := by
  constructor
  · rintro ⟨xs,nd,len,all⟩
    match xs with
    | [x,y] => exact ⟨x,y,all x (by simp),all y (by simp),by simpa using nd⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  · rintro ⟨x,y,m,h,ne⟩
    exact ⟨[x,y],by simp [ne],rfl,by simp [m,h]⟩

/-- Restrict the class to substances occurring in at least one state.
I.7 then supplies the input-free explanation of each member. -/
def ClassOf (f : Frame X A W) (s x : X) :=
  Substance f x ∧ (∃ w, f.holds w x) ∧ PartI.SameProfile f.has x s

theorem classFixed (a4 : A4 f) (s : X) (claim : (X → Prop) → Prop) :
    Forced r (ClassOf f s) claim ↔ claim (ClassOf f s) :=
  fixedPopulation r _ (fun _ h => (fromAccount f a4 r h.1 h.2.1).1) claim

theorem finiteCost (a4 : A4 f) (s : X) (finite : ∃ n, Exactly n (ClassOf f s)) :
    NoExactPlural r (ClassOf f s) ↔ NoForcedPlural r (ClassOf f s) := by
  obtain ⟨n,atLeast,noMore⟩ := finite
  constructor
  · intro neutral forced
    obtain ⟨x,y,hx,hy,ne⟩ := (twoIff _).mp ((classFixed r a4 s _).mp forced)
    have ge : 2 ≤ n := by
      match n with
      | 0 => exact (noMore ⟨[x],by simp,rfl,by simp [hx]⟩).elim
      | 1 => exact (noMore ((twoIff _).mpr ⟨x,y,hx,hy,ne⟩)).elim
      | _+2 => omega
    exact neutral n ge ((classFixed r a4 s _).mpr ⟨atLeast,noMore⟩)
  · intro no n' ge forced
    apply no
    intro p sub inc
    obtain ⟨xs,nd,len,members⟩ := (forced p sub inc).1
    match xs with
    | [] | [_] => simp at len; omega
    | x :: y :: rest =>
      exact (twoIff _).mpr ⟨x,y,members x (by simp),members y (by simp),
        fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])⟩

theorem classCost (a4 : A4 f) (s : X) :
    NoForcedPlural r (ClassOf f s) ↔
      ∀ x y, ClassOf f s x → ClassOf f s y → x = y := by
  unfold NoForcedPlural
  rw [classFixed r a4 s, twoIff]
  constructor
  · exact fun no x y hx hy => Classical.byContradiction fun ne => no ⟨x,y,hx,hy,ne⟩
  · exact fun unique ⟨x,y,hx,hy,ne⟩ => ne (unique x y hx hy)

/-- Observation II read as excluding every definite number, including
one, is incompatible with the desired result for an inhabited class. -/
theorem forcedOne (a4 : A4 f) {s : X} (ss : Substance f s) (here : ∃ w, f.holds w s)
    (bound : NoForcedPlural r (ClassOf f s)) : Forced r (ClassOf f s) (Exactly 1) := by
  have member : ClassOf f s s := ⟨ss,here,fun _ => Iff.rfl⟩
  refine (classFixed r a4 s (Exactly 1)).mpr ?_
  exact ⟨⟨[s],by simp,rfl,by simp [member]⟩,
    fun two => bound ((classFixed r a4 s _).mpr two)⟩

def RealSubstances (f : Frame X A W) := ∀ x, Substance f x → ∃ w, f.holds w x

theorem viaNumber (a4 : A4 f) (real : RealSubstances f) (unity : AttributeUnity f)
    (bound : ∀ s, Substance f s → NoForcedPlural r (ClassOf f s)) : NoSharing f := by
  intro x y sx sy shared
  exact (classCost r a4 y).mp (bound y sy) x y
    ⟨sx,real x sx,unity x y sx sy shared⟩ ⟨sy,real y sy,fun _ => Iff.rfl⟩

theorem viaFinite (a4 : A4 f) (real : RealSubstances f) (unity : AttributeUnity f)
    (finite : ∀ s, Substance f s → ∃ n, Exactly n (ClassOf f s))
    (neutral : ∀ s, Substance f s → NoExactPlural r (ClassOf f s)) : NoSharing f :=
  viaNumber r a4 real unity (fun s sub => (finiteCost r a4 s (finite s sub)).mp (neutral s sub))

theorem scholiumMonism (a4 : A4 f) (real : RealSubstances f) (unity : AttributeUnity f)
    (bound : ∀ s, Substance f s → NoForcedPlural r (ClassOf f s))
    (endowed : Endowed f) (anchor : A) (joint : Hub f anchor) (many : Abundant A) :
    ∃ g, Sole f g ∧ Necessary f g := by
  have identity := viaNumber r a4 real unity bound
  obtain ⟨g,sg,all,only⟩ := singleSubstance f endowed anchor joint identity
  obtain ⟨series,inj⟩ := many
  refine ⟨g,⟨⟨sg,all,⟨series,inj,fun _ => all _⟩,?_⟩,only⟩,(fromAccount f a4 r sg (real g sg)).2⟩
  rintro ⟨x,sx,ne,_⟩
  exact ne (only x sx)

end Counting
end Ethica.Proofs.I
