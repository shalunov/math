import CollapseRun16410

/-! The internal Mostowski image. Its ordinal trace is an actual ordinal
bounded in cardinality by the domain. The collapse fixes a transitive seed
pointwise and all its subsets that belong to the domain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

def Extensional (M : ZFCModel.{0}) (H : M.obj) : Prop :=
  ∀ x y, M.mem x H → M.mem y H →
    (∀ z, M.mem z H → (M.mem z x ↔ M.mem z y)) → x = y

structure Collapse (M : ZFCModel.{0}) (H F R : M.obj) : Prop where
  graph : M.Map F H R
  injective : M.InjOn F H
  onto : M.Onto F H R
  equation : ∀ x, M.mem x H → Rule M H F x (M.ev F x)

theorem collapse_exists (ext : Extensional M H) : ∃ F R, Collapse M H F R := by
  obtain ⟨f,r,map,onto,val⟩ := total_graph M H
  refine ⟨f,r,map,?_,onto,val⟩
  intro a b ha hb e
  have eq : M.ev f a = M.ev f b := by rw [ev_map map ha,ev_map map hb,e]
  by_contra ne
  obtain ⟨B,d⟩ := M.defineSet H (fun i =>
    ∃ j, M.mem j H ∧ M.ev f i = M.ev f j ∧ ¬ i = j) (by stage16410)
  obtain ⟨x,w,minimal⟩ := M.laws.foundation B (nonempty_set ((d a).mpr ⟨ha,b,hb,eq,ne⟩))
  obtain ⟨hx,y,hy,r,n⟩ := (d x).mp w
  apply n
  apply ext _ _ hx hy
  intro z hz
  constructor
  · intro zx
    have v := (val x hx _).mpr ⟨z,hz,zx,rfl⟩
    rw [r] at v
    obtain ⟨u,hu,uy,p⟩ := (val y hy _).mp v
    have same : z = u := Classical.byContradiction fun q =>
      minimal z zx ((d z).mpr ⟨hz,u,hu,p.symm,q⟩)
    exact same.symm ▸ uy
  intro zy
  have v := (val y hy _).mpr ⟨z,hz,zy,rfl⟩
  rw [← r] at v
  obtain ⟨u,hu,ux,p⟩ := (val x hx _).mp v
  have same : u = z := Classical.byContradiction fun q =>
    minimal u ux ((d u).mpr ⟨hu,z,hz,p,q⟩)
  exact same ▸ ux

namespace Collapse
variable (h : Collapse M H F R)
include h

theorem range_iff (z) : M.mem z R ↔ ∃ i, M.mem i H ∧ M.ev F i = z := by
  constructor
  · intro m
    obtain ⟨i,hi,e⟩ := h.onto _ m
    exact ⟨i,hi,(ev_map h.graph hi).trans e⟩
  rintro ⟨i,hi,rfl⟩
  exact ev_mem h.graph hi

theorem transitive : M.isTrans R := by
  intro z m y p
  obtain ⟨i,hi,rfl⟩ := (h.range_iff z).mp m
  obtain ⟨j,hj,_,rfl⟩ := (h.equation _ hi _).mp p
  exact ev_mem h.graph hj

theorem mem_iff (a : M.mem x H) (b : M.mem y H) :
    M.mem (M.ev F x) (M.ev F y) ↔ M.mem x y := by
  refine ⟨fun e => ?_,fun e => (h.equation y b _).mpr ⟨_,a,e,rfl⟩⟩
  obtain ⟨j,hj,jy,p⟩ := (h.equation y b _).mp e
  exact ev_inj h.graph h.injective hj a p ▸ jy

theorem fixes (hx : M.mem x H) (u : M.sub x H)
    (e : ∀ y, M.mem y x → M.ev F y = y) : M.ev F x = x := by
  refine M.laws.ext _ _ fun z => (h.equation x hx z).trans ⟨?_,?_⟩
  · rintro ⟨i,_,hi,rfl⟩
    rw [e i hi]; exact hi
  exact fun p => ⟨z,u _ p,p,e _ p⟩

theorem fixes_subsets (tr : M.isTrans t) (inc : M.sub t H)
    (hx : M.mem x H) (sub : M.sub x t) : M.ev F x = x := by
  have idt : ∀ j, M.mem j t → M.ev F j = j :=
    Construct.induct (fun i => M.ev F i = i) (by stage16410) tr
      (fun i hi ih => h.fixes (inc _ hi) (fun _ p => inc _ (tr _ hi _ p)) ih)
  exact h.fixes hx (fun _ p => inc _ (sub _ p)) (fun _ p => idt _ (sub _ p))

theorem ordinal_trace :
    ∃ i, M.Ordinal i ∧ M.AtMost i H ∧ ∀ j, M.mem j i ↔ M.mem j R ∧ M.Ordinal j := by
  obtain ⟨i,d⟩ := M.defineSet R M.Ordinal (ord_df (DF.input M))
  have small : M.AtMost i H := ZFCModel.trans (sub_bound (fun j hj => ((d j).mp hj).1))
    (sym_bound ⟨F,h.graph,h.injective,h.onto⟩)
  refine ⟨i,⟨?_,fun j m => ((d j).mp m).2.1,?_⟩,small,d⟩
  · intro j m k p
    obtain ⟨u,v⟩ := (d _).mp m
    exact (d _).mpr ⟨h.transitive _ u _ p,ord_mem v p⟩
  · exact fun j k m p => compare_ord ((d j).mp m).2 ((d k).mp p).2

end Collapse
end IU16410.Construct.Condense
