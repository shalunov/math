import UniformSquares1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {N V I D F X : ZFSet.{u}} (U : TransitiveZFC N) (inc : M ⊆ N)

include B U inc in
theorem restrict_small (vm : V ∈ N) (xm : X ∈ N) (b : Below N X omega) (h : V ⊆ X) :
    Below N V omega := by
  have u := U.toSpace
  have d : relation V X (fun x y => x = y) ∈ N :=
    relation_mem u vm xm (two vm xm) (Test.eq Slot.new.up Slot.new)
  exact least_index u vm xm (inc B.nat) B.natInfinite.1.1 b d
    (fun _ i => ⟨_,h i,rel_mem.mpr ⟨i,h i,rfl⟩⟩)
    (fun _ _ _ a b => (rel_mem.mp a).2.2.trans (rel_mem.mp b).2.2.symm)

def ColumnCover (N V D i : ZFSet.{u}) :=
  ∃ A ∈ N, Below N A omega ∧ ∀ x ∈ V, pair i x ∈ D → x ∈ A

include B U inc in
theorem countable_rows (vm : V ∈ N) (dm : D ∈ N)
    (hit : ∀ x ∈ V, ∃ i ∈ omega, pair i x ∈ D)
    (h : ∀ i ∈ omega, ColumnCover N V D i) : Below N V omega := by
  have w := inc B.nat
  have u := U.toSpace
  obtain ⟨W,a⟩ := u.power (u.prod vm w)
  let Y := ZFSet.sep (fun f => ∀ x ∈ V, ∀ y ∈ V, ∀ n ∈ omega,
    pair x n ∈ f → pair y n ∈ f → x = y) W
  have t := two vm w
  have ym : Y ∈ N := coded u a.1 t (by space_def u t; all_goals exact input.up.up.up)
  have un (f) (i : f ∈ Y) (x y n) (p : pair x n ∈ f) (q : pair y n ∈ f) : x = y := by
    obtain ⟨e,d⟩ := mem_sep.mp i
    have s := ((a.2 _).mp e).2
    obtain ⟨b,c⟩ := pair_mem_prod.mp (s p)
    exact d x b y (pair_mem_prod.mp (s q)).1 n c p q
  obtain ⟨K,km,o,b⟩ := U.choice ym
  obtain ⟨L,lm,f,e⟩ := column_choice u vm w w dm ym km o b (by
    intro i k
    obtain ⟨A,_,⟨F,fm,r⟩,cover⟩ := h i k
    let H := relation V omega (fun x n => pair x n ∈ F)
    have p := two fm w
    have q := (p.cons w).cons vm
    have hm : H ∈ N := relation_mem u vm w p (by space_def u q)
    have hy : H ∈ Y := mem_sep.mpr ⟨(a.2 _).mpr ⟨hm,fun _ b => (mem_sep.mp b).1⟩,
      fun _ _ _ _ _ _ m n => r.2 _ _ _ (rel_mem.mp m).2.2 (rel_mem.mp n).2.2⟩
    refine ⟨H,hy,?_⟩
    intro x j l
    obtain ⟨n,y,_⟩ := r.1.2 x (cover x j l)
    have p := (pair_mem_prod.mp (r.1.1 y)).2
    exact ⟨_,p,rel_mem.mpr ⟨j,p,y⟩⟩)
  obtain ⟨J,jm,r⟩ := B.grid_small
  obtain ⟨A,am,s,l⟩ := column_index u vm w w dm ym lm f un e B.natInfinite.1.1 ⟨J,inc jm,r⟩
  apply restrict_small B U inc vm am s
  intro x j
  obtain ⟨i,k,m⟩ := hit x j
  exact l _ k _ j m

include B U inc in
theorem small_columns (vm : V ∈ N) (im : I ∈ N) (dm : D ∈ N) (size : Below N I omega)
    (hit : ∀ x ∈ V, ∃ i ∈ I, pair i x ∈ D)
    (h : ∀ i ∈ I, ColumnCover N V D i) : Below N V omega := by
  obtain ⟨F,fm,r⟩ := size
  have u := U.toSpace
  have w := inc B.nat
  let E := relation omega V (fun n x => ∃ i ∈ I, pair i n ∈ F ∧ pair i x ∈ D)
  have p := (two fm dm).cons im
  have t := (p.cons vm).cons w
  have m : E ∈ N := relation_mem u w vm p (by space_def u t)
  apply countable_rows B U inc vm m
  · intro x j
    obtain ⟨i,k,y⟩ := hit _ j
    obtain ⟨n,a,_⟩ := r.1.2 i k
    have e := (pair_mem_prod.mp (r.1.1 a)).2
    exact ⟨n,e,rel_mem.mpr ⟨e,j,i,k,a,y⟩⟩
  intro n k
  by_cases z : ∃ i ∈ I, pair i n ∈ F
  · obtain ⟨i,j,q⟩ := z
    obtain ⟨A,a,b,c⟩ := h i j
    refine ⟨A,a,b,?_⟩
    intro x o f
    obtain ⟨_,_,i',_,d,e⟩ := rel_mem.mp f
    exact c x o (r.2 _ _ _ d q ▸ e)
  obtain ⟨L,lm,a⟩ := B.idBound B.nat
  refine ⟨omega,w,⟨L,inc lm,a⟩,?_⟩
  intro x _ f
  obtain ⟨_,_,i,j,d,_⟩ := rel_mem.mp f
  exact (z ⟨i,j,d⟩).elim

end IU1634.Internal
