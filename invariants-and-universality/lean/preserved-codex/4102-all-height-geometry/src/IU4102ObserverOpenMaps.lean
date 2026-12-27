import IU4102ObserverForce
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

theorem SameWord.symm (same : SameWord x y k) : SameWord y x k :=
  fun n v nk => (same n v nk).symm

theorem SameWord.trans (ab : SameWord x y k) (bc : SameWord y z k) : SameWord x z k :=
  fun n v nk => (ab n v nk).trans (bc n v nk)

def RealStream (w x : V) := maps x w w

/-- A continuous open map, with no injectivity or global surjectivity condition. -/
structure OpenParam (w g : V) : Prop where
  fn : graph g (RealStream w) (RealStream w)
  continuous : ∀ x y k, val g x y → k ∈ w → ∃ l, l ∈ w ∧
    ∀ u v, val g u v → SameWord x u l → SameWord y v k
  openMap : ∀ x y k, val g x y → k ∈ w → ∃ l, l ∈ w ∧
    ∀ v, maps v w w → SameWord y v l → ∃ u, val g u v ∧ SameWord x u k

def DoubleTest (w D g f i x : V) : Prop :=
  maps x w w ∧ ∃ y z, val g x y ∧ val f x z ∧ row D i y ∧ row D i z

def doubleTestF (w D g f i x : Nat) : F :=
  both (mapsF x w w) (ex (ex (both (valF (g+2) (x+2) 1) (both (valF (f+2) (x+2) 0)
    (both (rowF (D+2) (i+2) 1) (rowF (D+2) (i+2) 0))))))

theorem doubleTestS (s : Nat → V) (w D g f i x : Nat) :
    sat (doubleTestF w D g f i x) s ↔
      DoubleTest (s w) (s D) (s g) (s f) (s i) (s x) := by
  simp only [doubleTestF,DoubleTest,mapsS,andS,exS,valS,rowS,push]

def DoubleSet (w D g f i U : V) : Prop :=
  ∀ x, x ∈ U ↔ DoubleTest w D g f i x

def doubleSetF (w D g f i U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (doubleTestF (w+1) (D+1) (g+1) (f+1) (i+1) 0))

theorem doubleSetS (s : Nat → V) (w D g f i U : Nat) :
    sat (doubleSetF w D g f i U) s ↔
      DoubleSet (s w) (s D) (s g) (s f) (s i) (s U) := by
  simp only [doubleSetF,DoubleSet,sat,iffS,doubleTestS,push]

theorem OpenParam.pullOpen (op : OpenParam w g) (tests : RealTests w D)
    (xy : val g x y) (ok : row D i y) :
    ∃ k, k ∈ w ∧ ∀ u v, val g u v → SameWord x u k → row D i v := by
  obtain ⟨U,iU,yU⟩ := ok
  obtain ⟨l,lw,p⟩ := (typed tests iU).2.2.1 y yU
  obtain ⟨k,kw,h⟩ := op.continuous x y l xy lw
  exact ⟨k,kw,fun u v uv eq => ⟨U,iU,p v (typed op.fn uv).2 (h u v uv eq)⟩⟩

theorem OpenParam.pullDense (op : OpenParam w g) (tests : RealTests w D)
    (iw : i ∈ w) (gx : maps x w w) (kw : k ∈ w) :
    ∃ u v, val g u v ∧ SameWord x u k ∧ row D i v := by
  obtain ⟨U,iU⟩ := total tests iw
  obtain ⟨y,xy⟩ := total op.fn gx
  obtain ⟨l,lw,p⟩ := op.openMap x y k xy kw
  obtain ⟨v,gv,eq,vU⟩ := (typed tests iU).2.2.2 y l (typed op.fn xy).2 lw
  obtain ⟨u,uv,same⟩ := p v gv eq
  exact ⟨u,v,uv,same,U,iU,vU⟩

theorem doubleTests (H : ZF V) (hw : omega w) (tests : RealTests w D)
    (a : OpenParam w g) (b : OpenParam w f) :
    ∃ T, RealTests w T ∧
      ∀ x y z, val g x y → val f x z → Passes w T x → Passes w D y ∧ Passes w D z := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨T,gT,eT⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (DoubleSet w D g f) (doubleSetF 2 3 4 5 1 0)
    (push w (push D (push g fun _ => f))) (by intros; simp only [doubleSetS,push])
    (by
      intro i iw
      obtain ⟨U,e⟩ := sep H X (DoubleTest w D g f i) (doubleTestF 1 2 3 4 5 0)
        (push w (push D (push g (push f fun _ => i)))) (by intro; simp only [doubleTestS,push])
      have hU : DoubleSet w D g f i U := fun x => (e x).trans
        (and_iff_right_of_imp fun p => (hX x).mpr p.1)
      refine ⟨U,⟨fun x xu => ((hU x).mp xu).1,?_,?_⟩,
        fun V' => ⟨fun h => ext H fun x => (h x).trans (hU x).symm,fun eq => eq.symm ▸ hU⟩⟩
      · intro x xu
        obtain ⟨_,y,z,xy,xz,ey,ez⟩ := (hU x).mp xu
        obtain ⟨k,kw,p⟩ := a.pullOpen tests xy ey
        obtain ⟨l,lw,q⟩ := b.pullOpen tests xz ez
        obtain ⟨j,jw,kj,lj⟩ := jointLength H hw kw lw
        refine ⟨j,jw,?_⟩
        intro r gr eq
        obtain ⟨u,ru⟩ := total a.fn gr
        obtain ⟨v,rv⟩ := total b.fn gr
        exact (hU r).mpr ⟨gr,u,v,ru,rv,p r u ru (eq.cut kj),q r v rv (eq.cut lj)⟩
      · intro x k gx kw
        obtain ⟨u,v,uv,eq,ok⟩ := a.pullDense tests iw gx kw
        obtain ⟨l,lw,p⟩ := a.pullOpen tests uv ok
        obtain ⟨j,jw,kj,lj⟩ := jointLength H hw kw lw
        obtain ⟨r,t,rt,e',ot⟩ := b.pullDense tests iw (typed a.fn uv).1 jw
        obtain ⟨s,rs⟩ := total a.fn (typed b.fn rt).1
        exact ⟨r,(typed b.fn rt).1,eq.trans (e'.cut kj),
          (hU r).mpr ⟨(typed b.fn rt).1,s,t,rs,rt,p r s rs (e'.cut lj),ot⟩⟩)
  refine ⟨T,gT,?_⟩
  intro x y z xy xz pass
  have both' (i : V) (iw : i ∈ w) : row D i y ∧ row D i z := by
    obtain ⟨U,iU,xU⟩ := pass i iw
    obtain ⟨_,v,t,xv,xt,ok⟩ := (((eT i U).mp iU).2 x).mp xU
    have ev := unique a.fn xv xy
    have et := unique b.fn xt xz
    subst v; subst t
    exact ok
  exact ⟨fun i iw => (both' i iw).1,fun i iw => (both' i iw).2⟩


end IU4102.Native
