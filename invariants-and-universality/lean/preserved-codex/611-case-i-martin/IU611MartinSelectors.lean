import IU611MartinReach

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Select one ordinal-valued function, without a choice principle,
for each ordered pair of inequivalent reals. Missing local tests
receive value zero. All least definitions use internal ordinals. -/

variable {u : M.obj}

def Splits (M : Sets.{u}) [ZF M] (c r u x y d i : M.obj) :=
  ∃ a, Test M c r u d i a ∧ ¬ (M.mem x a ↔ M.mem y a)

def Available (M : Sets.{u}) [ZF M] (c r u x y d : M.obj) :=
  ∃ i, Splits M c r u x y d i

def First (M : Sets.{u}) [ZF M] (c r u x y d i : M.obj) :=
  (Splits M c r u x y d i ∧ ∀ j, M.mem j i → ¬ Splits M c r u x y d j) ∨
  (¬ Available M c r u x y d ∧ i = M.empty)

theorem splitD {c r u x y d i : α → M.obj}
    (hc : E.V c) (hr : E.V r) (hu : E.V u) (hx : E.V x)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    D E (fun t => Splits M (c t) (r t) (u t) (x t) (y t) (d t) (i t)) := by
  unfold Splits
  repeat' first | apply testD | foStep

theorem firstD {c r u x y d i : α → M.obj}
    (hc : E.V c) (hr : E.V r) (hu : E.V u) (hx : E.V x)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    D E (fun t => First M (c t) (r t) (u t) (x t) (y t) (d t) (i t)) := by
  unfold First Available
  repeat' first | apply splitD | foStep

theorem Splits.ord (h : Splits M c r u x y d i) : M.Ordinal i := by
  obtain ⟨_,k,_⟩ := h
  exact k.1

theorem First.ord (h : First M c r u x y d i) : M.Ordinal i := by
  rcases h with ⟨k,_⟩|⟨_,rfl⟩
  · exact k.ord
  exact emptyOrdinal M

theorem First.unique (h : First M c r u x y d i) (k : First M c r u x y d j) : i = j := by
  rcases h with ⟨p,l⟩|⟨n,rfl⟩ <;> rcases k with ⟨q,t⟩|⟨m,rfl⟩
  · exact leastUnique p.ord q.ord p q l t
  · exact (m ⟨_,p⟩).elim
  · exact (n ⟨_,q⟩).elim
  rfl

theorem firstExists (c r u x y d : M.obj) : ∃ i, First M c r u x y d i := by
  by_cases h : Available M c r u x y d
  · obtain ⟨i,k⟩ := h
    obtain ⟨j,_,p,l⟩ := leastOrd (P:=Splits M c r u x y d)
      (by apply splitD <;> repeat' foStep) ⟨_,k.ord,k⟩
    exact ⟨_,.inl ⟨p,l⟩⟩
  exact ⟨_,.inr ⟨h,rfl⟩⟩

def Selector (M : Sets.{u}) [ZF M] (c r u d x y f : M.obj) :=
  GraphOn M f d ∧ ∀ j i, M.atPair f j i → First M c r u x y j i

theorem selectorD {c r u d x y f : α → M.obj}
    (hc : E.V c) (hr : E.V r) (hu : E.V u) (hd : E.V d)
    (hx : E.V x) (hy : E.V y) (hf : E.V f) :
    D E (fun w => Selector M (c w) (r w) (u w) (d w) (x w) (y w) (f w)) := by
  unfold Selector;repeat' first | apply firstD | foStep

theorem Selector.rep (s : Selector M c r u d x y f) : Rep M d f :=
  ⟨s.1,fun _ h => (s.2 _ _ (s.1.2 _ h)).ord⟩

theorem selectorExists (c r u d x y : M.obj) : ∃ f, Selector M c r u d x y f := by
  obtain ⟨f,h,k⟩ := buildGraph d (R:=First M c r u x y)
    (by apply firstD <;> repeat' foStep) (fun j _ => by
      obtain ⟨_,l⟩ := firstExists c r u x y j
      exact ⟨_,l,fun _ w => w.unique l⟩)
  refine ⟨_,h,fun j i e => ?_⟩
  obtain ⟨l,rfl⟩ := val h e
  exact k _ l

theorem Selector.unique (h : Selector M c r u d x y f) (k : Selector M c r u d x y g) :
    f = g := by
  have eq (i) (hi : M.mem i d) : M.app f i = M.app g i :=
    (h.2 _ _ (h.1.2 _ hi)).unique (k.2 _ _ (k.1.2 _ hi))
  apply z.ext
  intro t
  constructor
  · intro l
    obtain ⟨_,m,rfl⟩ := h.1.1 t l
    rw [eq _ m]
    exact k.1.2 _ m
  intro l
  obtain ⟨_,m,rfl⟩ := k.1.1 t l
  rw [← eq _ m]
  exact h.1.2 _ m

def Selected (M : Sets.{u}) [ZF M] (c r u d a : M.obj) :=
  ∀ f, M.mem f a ↔ ∃ x y, M.mem x c ∧ M.mem y c ∧ ¬ M.atPair r x y ∧ Selector M c r u d x y f

theorem selectedExists (hc : Cantor M c) (r u d : M.obj) :
    ∃ a, Selected M c r u d a ∧ RealImage M c a := by
  obtain ⟨p,hp⟩ := productExists c c
  have sm := (realSelf c).product (realSelf c) hc hp
  obtain ⟨t,ht⟩ := separate p (P:=fun w => ¬ M.mem w r) (by repeat' foStep)
  let R := fun w f => ∃ x y, w = M.ordered x y ∧ Selector M c r u d x y f
  have tot (w) (hw : M.mem w t) : ∃ f, R w f ∧ ∀ g, R w g → g = f := by
    obtain ⟨x,y,_,_,rfl⟩ := (hp _).mp ((ht _).mp hw).1
    obtain ⟨f,hf⟩ := selectorExists c r u d x y
    refine ⟨_,⟨_,_,rfl,hf⟩,?_⟩
    rintro g ⟨_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact k.unique hf
  obtain ⟨g,m,l⟩ := buildGraph t (R:=R)
    (by unfold R;repeat' first | apply selectorD | foStep) tot
  obtain ⟨a,ha⟩ := rangeExists m
  have st : RealImage M c t := sm.sub fun _ h => ((ht _).mp h).1
  have mg : M.Map g t a := ⟨m.1,fun _ h => ⟨(ha _).mpr ⟨_,h,m.2 _ h⟩,m.2 _ h⟩⟩
  have onto : M.Onto g t a := by
    intro f h
    obtain ⟨_,k,e⟩ := (ha _).mp h
    exact ⟨_,k,(val m e).2.symm⟩
  refine ⟨_,?_,st.forward mg onto⟩
  intro f
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := onto _ h
    obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp ((ht _).mp hw).1
    obtain ⟨_,_,e,k⟩ := l _ hw
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact ⟨_,_,hx,hy,((ht _).mp hw).2,k⟩
  rintro ⟨x,y,hx,hy,no,k⟩
  have hw := (ht (M.ordered x y)).mpr ⟨(hp _).mpr ⟨_,_,hx,hy,rfl⟩,no⟩
  obtain ⟨_,_,e,j⟩ := l _ hw
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  rw [k.unique j]
  exact (mg.2 _ hw).1

end IU611.Martin
