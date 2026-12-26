import IU821Games

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-! Internal rankings for a strict transitive relation. Labels are actual
sets, formed as the set of earlier labels. This form of the Mostowski
recursion does not presume external correctness of internal well-foundedness. -/

def System (M X r f : Z) : Prop :=
  ∀ x ∈ X, ∀ y ∈ M, pair x y ∈ f →
    (∀ t ∈ X, pair t x ∈ r → ∃ u ∈ y, pair t u ∈ f) ∧
    (∀ u ∈ y, ∃ t ∈ X, pair t x ∈ r ∧ pair t u ∈ f)

def Label (M X r x y : Z) : Prop :=
  ∃ f ∈ M, System M X r f ∧ pair x y ∈ f

def Ranked (M X r x : Z) : Prop := ∃ y ∈ M, Label M X r x y

variable {X r f x y : Z}

theorem systemFormula (z : ZFModel M) {C : Context M}
    {A R F : C.Space → Z} (a : C.Reads A) (b : C.Reads R) (c : C.Reads F) :
    C.Expresses (fun i => System M (A i) (R i) (F i)) := by
  unfold System
  apply ball z a
  apply allIn
  apply Expresses.imp ((C.here.lift.opair C.more.here z).mem c.lift.lift)
  apply Expresses.conj
  · apply ball z a.lift.lift
    apply Expresses.imp ((C.more.more.here.opair C.here.lift.lift z).mem b.lift.lift.lift)
    apply bex z C.more.here.lift
    exact (C.more.more.here.lift.opair C.more.more.more.here z).mem c.lift.lift.lift.lift
  · apply ball z C.more.here
    apply bex z a.lift.lift.lift
    exact ((C.more.more.more.here.opair C.here.lift.lift.lift z).mem b.lift.lift.lift.lift).conj
      ((C.more.more.more.here.opair C.more.more.here.lift z).mem c.lift.lift.lift.lift)

theorem labelFormula (z : ZFModel M) {C : Context M}
    {A R U V : C.Space → Z} (a : C.Reads A) (b : C.Reads R)
    (u : C.Reads U) (v : C.Reads V) :
    C.Expresses (fun i => Label M (A i) (R i) (U i) (V i)) := by
  unfold Label
  apply existsIn
  exact (systemFormula z a.lift b.lift C.here).conj ((u.lift.opair v.lift z).mem C.here)

theorem rankedFormula (z : ZFModel M) {C : Context M}
    {A R U : C.Space → Z} (a : C.Reads A) (b : C.Reads R)
    (u : C.Reads U) :
    C.Expresses (fun i => Ranked M (A i) (R i) (U i)) := by
  unfold Ranked
  apply existsIn
  exact labelFormula z a.lift b.lift u.lift C.here

theorem Label.unique (z : ZFModel M) {w : Z} (hx : x ∈ X) (hy : y ∈ M) (hw : w ∈ M)
    (h : Label M X r x y) (k : Label M X r x w) : y = w := by
  induction y using ZFSet.inductionOn generalizing x w with
  | _ y ih =>
    obtain ⟨f,hf,s,e⟩ := h
    obtain ⟨g,hg,t,d⟩ := k
    obtain ⟨h₁,h₂⟩ := s x hx y hy e
    obtain ⟨k₁,k₂⟩ := t x hx w hw d
    refine ZFSet.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨a,ha,ar,au⟩ := h₂ u hu
      obtain ⟨v,hv,av⟩ := k₁ a ha ar
      have eq := ih u hu ha (z.down hy hu) (z.down hw hv) ⟨f,hf,s,au⟩ ⟨g,hg,t,av⟩
      exact eq.symm ▸ hv
    · obtain ⟨a,ha,ar,au⟩ := k₂ u hu
      obtain ⟨v,hv,av⟩ := h₁ a ha ar
      have eq := ih v hv ha (z.down hy hv) (z.down hw hu) ⟨f,hf,s,av⟩ ⟨g,hg,t,au⟩
      exact eq ▸ hv

theorem Label.previous (z : ZFModel M) (hx : x ∈ X) (hy : y ∈ M)
    (h : Label M X r x y) {t : Z} (ht : t ∈ X) (he : pair t x ∈ r) :
    ∃ u ∈ y, u ∈ M ∧ Label M X r t u := by
  obtain ⟨f,hf,s,e⟩ := h
  obtain ⟨u,hu,p⟩ := (s x hx y hy e).1 t ht he
  exact ⟨u,hu,z.down hy hu,f,hf,s,p⟩

theorem Label.origin (z : ZFModel M) (hx : x ∈ X) (hy : y ∈ M)
    (h : Label M X r x y) {u : Z} (hu : u ∈ y) :
    ∃ t ∈ X, pair t x ∈ r ∧ u ∈ M ∧ Label M X r t u := by
  obtain ⟨f,hf,s,e⟩ := h
  obtain ⟨t,ht,p,q⟩ := (s x hx y hy e).2 u hu
  exact ⟨t,ht,p,z.down hy hu,f,hf,s,q⟩

def Below (X r x : Z) : Z := ZFSet.sep (fun a => pair a x ∈ r) X

theorem ZFModel.below (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M) (hx : x ∈ M) :
    Below X r x ∈ M := by
  apply z.separate hX [r,x]
  · simp [hr,hx]
  · exact ((here _).opair (param (v:=[r,x]) hx 1 (by simp) rfl).lift z).mem
      (param (v:=[r,x]) hr 0 (by simp) rfl).lift

@[simp] theorem mem_below {t : Z} : t ∈ Below X r x ↔ t ∈ X ∧ pair t x ∈ r :=
  mem_sep

/-- The value set used at a new node is an image by a genuine instance
of Replacement, using uniqueness over all possible local systems. -/
theorem collectLabels (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M) {D : Z}
    (hd : D ∈ M) (sub : D ⊆ X) (ok : ∀ a ∈ D, Ranked M X r a) :
    ∃ A ∈ M, ∀ y ∈ M, y ∈ A ↔ ∃ x ∈ D, Label M X r x y := by
  apply z.replace hd [X,r] (by simp [hX,hr]) (Label M X r)
  · exact labelFormula z (param (v:=[X,r]) hX 0 (by simp) rfl).lift.lift
      (param (v:=[X,r]) hr 1 (by simp) rfl).lift.lift (here _).lift (here _)
  · intro a ha
    obtain ⟨b,hb,lab⟩ := ok _ ha
    exact ⟨b, ⟨hb,lab⟩,fun _ h => Label.unique z (sub ha) h.1 hb h.2 lab⟩


/-- Make one internal function from all the partial rank systems. -/
theorem assemble (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M) {D : Z}
    (hd : D ∈ M) (sub : D ⊆ X) (ok : ∀ a ∈ D, Ranked M X r a)
    (closed : ∀ a ∈ D, ∀ t ∈ X, pair t a ∈ r → t ∈ D) :
    ∃ f ∈ M, System M X r f ∧
      ∀ a b : Z, pair a b ∈ f ↔ a ∈ D ∧ b ∈ M ∧ Label M X r a b := by
  obtain ⟨A,ha,spec⟩ := collectLabels z hX hr hd sub ok
  let P (w : Z) := ∃ a ∈ M, ∃ b ∈ M, w = pair a b ∧ Label M X r a b
  let f := ZFSet.sep P (prod D A)
  have hf : f ∈ M := by
    apply z.separate (z.ground.prod hd ha) [X,r] (by simp [hX,hr]) P
    unfold P
    apply existsIn
    apply existsIn
    let C := root M [X,r]
    exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj
      (labelFormula z (param (v:=[X,r]) hX 0 (by simp) rfl).lift.lift.lift
        (param (v:=[X,r]) hr 1 (by simp) rfl).lift.lift.lift C.more.here.lift C.more.more.here)
  have read (a b : Z) : pair a b ∈ f ↔ a ∈ D ∧ b ∈ M ∧ Label M X r a b := by
    rw [show f = ZFSet.sep P (prod D A) from rfl,mem_sep,pair_mem_prod]
    constructor
    · rintro ⟨⟨h,_⟩,u,_,v,hv,e,l⟩
      obtain ⟨rfl,rfl⟩ := pair_injective e
      exact ⟨h,hv,l⟩
    · rintro ⟨h,hm,l⟩
      exact ⟨⟨h,(spec b hm).mpr ⟨a,h,l⟩⟩,a,z.down hd h,b,hm,rfl,l⟩
  refine ⟨f,hf,?_,read⟩
  intro a hx b hb he
  obtain ⟨had,_,lab⟩ := (read _ _).mp he
  constructor
  · intro t ht e
    obtain ⟨u,hu,hm,l⟩ := lab.previous z hx hb ht e
    exact ⟨u,hu,(read _ _).mpr ⟨closed a had t ht e,hm,l⟩⟩
  · intro u hu
    obtain ⟨t,ht,e,hm,l⟩ := lab.origin z hx hb hu
    exact ⟨t,ht,e,(read _ _).mpr ⟨closed a had t ht e,hm,l⟩⟩

def TransOn (X r : Z) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, pair a b ∈ r → pair b c ∈ r → pair a c ∈ r

theorem rankStep (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M)
    (tr : TransOn X r) (hx : x ∈ X)
    (ok : ∀ a ∈ X, pair a x ∈ r → Ranked M X r a) :
    Ranked M X r x := by
  let D := Below X r x
  have hd := z.below hX hr (z.down hX hx)
  have sub : D ⊆ X := fun _ h => (mem_below.mp h).1
  have good : ∀ a ∈ D, Ranked M X r a := fun a h =>
    ok a (sub h) (mem_below.mp h).2
  have closed : ∀ a ∈ D, ∀ t ∈ X, pair t a ∈ r → t ∈ D := fun a h t ht e =>
    mem_below.mpr ⟨ht,tr t ht a (sub h) x hx e (mem_below.mp h).2⟩
  obtain ⟨f,hf,s,read⟩ := assemble z hX hr hd sub good closed
  obtain ⟨y,hy,spec⟩ := collectLabels z hX hr hd sub good
  let g := insert (pair x y) f
  have hg : g ∈ M := by
    unfold g
    rw [ZFSet.insert_eq]
    exact z.ground.union (z.ground.singleton (z.ground.pair (z.down hX hx) hy)) hf
  refine ⟨y,hy,g,hg,?_,mem_insert _ _⟩
  intro a ha b hb he
  rcases mem_insert_iff.mp he with e|e
  · obtain ⟨rfl,rfl⟩ := pair_injective e
    constructor
    · intro t ht ar
      have h : t ∈ D := mem_below.mpr ⟨ht,ar⟩
      obtain ⟨u,hu,lab⟩ := good t h
      exact ⟨u,(spec _ hu).mpr ⟨t,h,lab⟩,mem_insert_of_mem _ ((read t u).mpr ⟨h,hu,lab⟩)⟩
    · intro u hu
      have hm := z.down hb hu
      obtain ⟨t,ht,l⟩ := (spec _ hm).mp hu
      exact ⟨t,sub ht,(mem_below.mp ht).2,mem_insert_of_mem _ ((read t u).mpr ⟨ht,hm,l⟩)⟩
  · obtain ⟨p,q⟩ := s _ ha _ hb e
    constructor
    · intro t ht ar
      obtain ⟨u,hu,k⟩ := p t ht ar
      exact ⟨u,hu,mem_insert_of_mem _ k⟩
    · intro u hu
      obtain ⟨t,ht,e',k⟩ := q u hu
      exact ⟨t,ht,e',mem_insert_of_mem _ k⟩

/-- The ordinary model-relative formulation of well-foundedness. -/
def InternalWF (M X r : Z) : Prop :=
  ∀ B ∈ M, B ⊆ X → (∃ t, t ∈ B) →
    ∃ t ∈ B, ∀ u ∈ B, pair u t ∉ r

theorem allRanked (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M)
    (tr : TransOn X r) (wf : InternalWF M X r) :
    ∀ a ∈ X, Ranked M X r a := by
  let bad := ZFSet.sep (fun x => ¬ Ranked M X r x) X
  have hm : bad ∈ M := by
    apply z.separate hX [X,r] (by simp [hX,hr])
    exact (rankedFormula z (param (v:=[X,r]) hX 0 (by simp) rfl).lift
      (param (v:=[X,r]) hr 1 (by simp) rfl).lift (here _)).neg
  intro a ha
  by_contra h
  obtain ⟨x,hx,least⟩ := wf bad hm sep_subset ⟨a,mem_sep.mpr ⟨ha,h⟩⟩
  obtain ⟨t,k⟩ := mem_sep.mp hx
  exact k (rankStep z hX hr tr t (fun b hb e => by
    by_contra nh
    exact least b (mem_sep.mpr ⟨hb,nh⟩) e))

theorem internalRanking (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M)
    (tr : TransOn X r) (wf : InternalWF M X r) :
    ∃ f ∈ M, System M X r f ∧
      (∀ a ∈ X, ∃! y, y ∈ M ∧ pair a y ∈ f) := by
  have ok := allRanked z hX hr tr wf
  obtain ⟨f,hf,s,read⟩ := assemble z hX hr hX (fun _ h => h) ok (fun _ _ _ ht _ => ht)
  refine ⟨f,hf,s,fun a ha => ?_⟩
  obtain ⟨v,hv,l⟩ := ok a ha
  exact ⟨v,⟨hv,(read _ _).mpr ⟨ha,hv,l⟩⟩,fun _ b =>
    Label.unique z ha b.1 hv ((read _ _).mp b.2).2.2 l⟩

theorem externalDescentImpossible (z : ZFModel M) (hX : X ∈ M) (hr : r ∈ M)
    (tr : TransOn X r) (wf : InternalWF M X r)
    (p : ℕ → Z) (hp : ∀ n, p n ∈ X) (step : ∀ n, pair (p (n+1)) (p n) ∈ r) :
    False := by
  obtain ⟨f,_,s,ok⟩ := internalRanking z hX hr tr wf
  obtain ⟨y,⟨hy,e⟩,_⟩ := ok _ (hp 0)
  suffices ∀ y : Z, y ∈ M → ∀ n, pair (p n) y ∈ f → False from this y hy 0 e
  intro b
  induction b using ZFSet.inductionOn with
  | _ b ih =>
    intro hb n hn
    obtain ⟨u,hu,k⟩ := (s _ (hp n) b hb hn).1 _ (hp (n+1)) (step n)
    exact ih u hu (z.down hb hu) (n+1) k

end IU821Internal
