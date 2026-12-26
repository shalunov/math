import Ordinal621

open IU16410
namespace IU621
universe u

def Near (M : Sets.{u}) (x n y : M.obj) : Prop :=
  ∀ j, M.mem j n → (M.mem j x ↔ M.mem j y)

def Perfect (M : Sets.{u}) (P : M.obj) : Prop :=
  M.sub P (Cantor M) ∧ (∃ x, M.mem x P) ∧
  (∀ x, M.mem x (Cantor M) → (∀ n, M.mem n M.omega → ∃ y, M.mem y P ∧ Near M x n y) →
    M.mem x P) ∧
  ∀ x, M.mem x P → ∀ n, M.mem n M.omega → ∃ y, M.mem y P ∧ Near M x n y ∧ x ≠ y

def DenseOpen (M : Sets.{u}) (P U : M.obj) : Prop :=
  M.sub U P ∧
  (∀ x, M.mem x U → ∃ n, M.mem n M.omega ∧
    ∀ y, M.mem y P → Near M x n y → M.mem y U) ∧
  ∀ x, M.mem x P → ∀ n, M.mem n M.omega → ∃ y, M.mem y U ∧ Near M x n y

def DenseSequence (M : Sets.{u}) (f : M.obj) : Prop :=
  M.Map f M.omega (M.power (Cantor M)) ∧
  ∀ n, M.mem n M.omega → DenseOpen M (Cantor M) (M.app f n)

def Meets (M : Sets.{u}) (f x : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → M.mem x (M.app f n)

def GenericClass (M : Sets.{u}) (f a : M.obj) : Prop :=
  ∃ x, M.mem x (Cantor M) ∧ Meets M f x ∧ EClass M x a

/-- The parts of ordered constancy used here. Constant on a residual
set of representatives, with the witness sequence inside the model. -/
def Readout (M : Sets.{u}) (q a : M.obj) : Prop :=
  ∀ f, M.Map f q a → ∃ v t, M.mem v a ∧ DenseSequence M t ∧
    ∀ z, GenericClass M t z → M.app f z = v

/-- Separate Baire input. No class meets all generic points for two
prescribed sequences of dense open sets. -/
def BairePairs (M : Sets.{u}) : Prop :=
  ∀ t u, DenseSequence M t → DenseSequence M u →
    ∃ x y, M.mem x (Cantor M) ∧ M.mem y (Cantor M) ∧
      Meets M t x ∧ Meets M t y ∧ Meets M u x ∧ Meets M u y ∧ ¬ EZero M x y

structure Readouts (M : Sets.{u}) (q : M.obj) : Prop where
  ord : ∀ k, M.Ordinal k → Readout M q k
  real : Readout M q (Cantor M)
  category : BairePairs M

variable {M : Sets.{u}} {E k q S d p : M.obj}

theorem ZF.emptyReal (h : ZF M) : M.mem M.empty (Cantor M) :=
  (h.power _ _).mpr (fun x e => (h.empty x e).elim)

theorem ZF.perfect (h : ZF M) : Perfect M (Cantor M) := by
  refine ⟨fun _ hx => hx,⟨_,h.emptyReal⟩,fun _ hx _ => hx,?_⟩
  intro x hx n hn
  have dx : D1 M (fun j => (j = n ∧ ¬ M.mem j x) ∨ (¬ j = n ∧ M.mem j x)) := by
    intro C j hj
    have a := Ctx.eq hj (C.const n)
    have b := Ctx.mem hj (C.const x)
    exact Ctx.disj (Ctx.conj a (Ctx.neg b)) (Ctx.conj (Ctx.neg a) b)
  obtain ⟨y,hy⟩ := h.sep M.omega dx
  refine ⟨y,(h.power _ _).mpr (fun j hj => ((hy j).mp hj).1),?_,?_⟩
  · intro j hj
    have ne : j ≠ n := fun e => h.irrefl n (e ▸ hj)
    exact ⟨fun hxj => (hy _).mpr ⟨(h.power _ _).mp hx _ hxj,.inr ⟨ne,hxj⟩⟩,
      fun hyj => (((hy _).mp hyj).2.resolve_left (fun a => ne a.1)).2⟩
  · intro e
    by_cases m : M.mem n x
    · have ny := (hy n).mp (e ▸ m)
      exact ny.2.elim (fun a => a.2 m) (fun a => a.1 rfl)
    · have ny := (hy n).mpr ⟨hn,.inl ⟨rfl,m⟩⟩
      exact m (e.symm ▸ ny)

theorem ZF.hasEclass (h : ZF M) (x : M.obj) : ∃ a, EClass M x a := by
  have d : D1 M (EZero M x) := by
    intro C y hy
    unfold EZero
    apply Ctx.ex
    refine Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) ?_
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.next.head (Ctx.const _ _))
      (Ctx.imp (Ctx.neg (Ctx.mem C.next.head (Ctx.lift C.head)))
        (Ctx.iff (Ctx.mem C.next.head (Ctx.const _ x))
          (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hy)))))
  exact h.sep (Cantor M) d

theorem GenericClass.mem {t z : M.obj} (e : GenericClass M t z)
    (Q : QuotientZero M q) : M.mem z q := by
  obtain ⟨x,hx,_,ex⟩ := e
  exact (Q z).mpr ⟨x,hx,ex⟩

theorem BairePairs.classes (B : BairePairs M) (h : ZF M) {t u : M.obj}
    (ht : DenseSequence M t) (hu : DenseSequence M u) :
    ∃ a b, GenericClass M t a ∧ GenericClass M t b ∧
      GenericClass M u a ∧ GenericClass M u b ∧ a ≠ b := by
  obtain ⟨x,y,hx,hy,tx,ty,ux,uy,ne⟩ := B t u ht hu
  obtain ⟨a,ea⟩ := h.hasEclass x
  obtain ⟨b,eb⟩ := h.hasEclass y
  refine ⟨a,b,⟨x,hx,tx,ea⟩,⟨y,hy,ty,eb⟩,⟨x,hx,ux,ea⟩,⟨y,hy,uy,eb⟩,?_⟩
  intro e
  have my := (eb y).mpr ⟨hy,M.empty,h.infinity.1.1,fun _ _ _ => Iff.rfl⟩
  exact ne ((ea y).mp (e.symm ▸ my)).2

/-- Only the one row obtained from the first generic value is classified. -/
theorem Rows.omit (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (Q : QuotientZero M q) (o : Readouts M q) (c : Classifiable M k E) :
    ¬ M.AtMost q S := by
  rintro ⟨f,hf,fi⟩
  obtain ⟨l,ml,least⟩ := hr.first h hs
  obtain ⟨g,mg,eg⟩ := h.comp hf ml
  obtain ⟨i,t,hi,ht,et⟩ := o.ord k hr.ordinal g mg
  obtain ⟨r,row⟩ := h.row E i
  obtain ⟨v,mv,vi⟩ := c i hi r row
  obtain ⟨w,mw,ew⟩ := h.extend mv S h.emptyReal
  obtain ⟨j,mj,ej⟩ := h.comp hf mw
  obtain ⟨z,u,_,hu,eu⟩ := o.real j mj
  have both (a) (ta : GenericClass M t a) (ua : GenericClass M u a) :
      M.mem (M.app f a) r ∧ M.app v (M.app f a) = z := by
    have ha := ta.mem Q
    have ma := (hf.2 _ ha).1
    have ha' := (least _ ma).1
    rw [← eg _ ha,et _ ta] at ha'
    have inrow := (row _).mpr ha'
    exact ⟨inrow,(ew _ ma inrow).symm.trans ((ej _ ha).symm.trans (eu _ ua))⟩
  obtain ⟨a,b,ta,tb,ua,ub,ne⟩ := o.category.classes h ht hu
  obtain ⟨ra,ea⟩ := both a ta ua
  obtain ⟨rb,eb⟩ := both b tb ub
  exact ne (fi _ _ (ta.mem Q) (tb.mem Q) (vi _ _ ra rb (ea.trans eb.symm)))

/-- Constancy of the two coordinate readouts is enough for the
lexicographically ordered product, even if the map changes every tag. -/
theorem Readouts.omitProduct (o : Readouts M q) (h : ZF M) (Q : QuotientZero M q)
    (hk : M.Ordinal k) (hp : Product M k (Cantor M) p) : ¬ M.AtMost q p := by
  rintro ⟨f,hf,fi⟩
  obtain ⟨l,r,ml,mr,split⟩ := h.projections hp
  obtain ⟨g,mg,eg⟩ := h.comp hf ml
  obtain ⟨j,mj,ej⟩ := h.comp hf mr
  obtain ⟨i,t,_,ht,et⟩ := o.ord k hk g mg
  obtain ⟨z,u,_,hu,eu⟩ := o.real j mj
  have both (a) (ta : GenericClass M t a) (ua : GenericClass M u a) :
      M.app f a = M.ordered i z := by
    have ha := ta.mem Q
    have e := split _ (hf.2 _ ha).1
    rw [← eg _ ha,← ej _ ha,et _ ta,eu _ ua] at e
    exact e
  obtain ⟨a,b,ta,tb,ua,ub,ne⟩ := o.category.classes h ht hu
  exact ne (fi _ _ (ta.mem Q) (tb.mem Q) ((both _ ta ua).trans (both _ tb ub).symm))

theorem Rows.omit_of_moving (hr : Rows M k E) (h : ZF M) (Q : QuotientZero M q)
    (o : Readouts M q) (hs : Family M k E S) (hd : Tagged M k E (Cantor M) d)
    (hp : Product M k (Cantor M) p) (move : M.AtMost d p) : ¬ M.AtMost q S := by
  obtain ⟨_,j,_,mj,ji,_⟩ := hr.split h hs hd
  exact fun e => o.omitProduct h Q hr.ordinal hp (h.trans (h.trans e ⟨j,mj,ji⟩) move)

end IU621
