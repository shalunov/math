import RelayDirectedLimitRelationOperationsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem directed_limit_tail_coherent_reads {I O n L K G i U V W : M.obj}
    (lm : M.Map L I U) (km : M.Map K I V) (gm : M.Map G I W)
    (codes' : ∀ j, M.mem j I → codes M n (M.app L j) (M.app K j))
    (h : DirectedRelationOnTail M I O i n L K G)
    {j k : M.obj} (jw : M.mem j I) (kw : M.mem k I)
    (ij : M.atPair O i j) (jk : M.atPair O j k) :
    ∀ H, Closed M n (M.app L j) (M.app L k) (M.app K j) (M.app K k) H →
      M.atPair H (M.app G j) (M.app G k) :=
  (least_comparison_code_iff (codes' _ jw) (codes' _ kw)).mp
    (h _ _ _ _ _ _ _ _ jw kw ij jk (lm.2 _ jw).2 (lm.2 _ kw).2 (km.2 _ jw).2 (km.2 _ kw).2
      (gm.2 _ jw).2 (gm.2 _ kw).2)

theorem actual_directed_limit_project_tail {I O n L J T C B i K G G' a b b' U V W W' A p : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J) (mount : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I U) (km : M.Map K I V) (gm : M.Map G I W)
    (gm' : M.Map G' I W') (bd : ∀ j, M.mem j I → M.sub (M.app L j) A)
    (code : ∀ j, M.mem j I → codes M n (M.app L j) (M.app K j))
    (nw : M.mem n M.omega) (pw : M.mem p n) (iw : M.mem i I)
    (h : DirectedLimitRelationTail M I O i n L K G B T a b)
    (cp : ∀ j, M.mem j I → IU13B1.Large.project M n (M.app L j)
      (M.app G j) p (M.app G' j))
    (tp : IU13B1.Large.project M n T b p b') :
    DirectedLimitRelationTail M I O i n L K G' B T (M.app G' i) b' := by
  have coh : DirectedRelationOnTail M I O i n L K G' := by
    intro j k X Y S D u v jw kw ij jk jX kY jS kD ju kv
    rw [← map_at lm jX,← map_at lm kY,← map_at km jS,← map_at km kD,← map_at gm' ju,← map_at gm' kv]
    apply (least_comparison_code_iff (code _ jw) (code _ kw)).mpr
    intro H cl
    exact cl.some _ pw _ _ (directed_limit_tail_coherent_reads lm km gm code h.1 jw kw ij jk _ cl)
      _ _ (cp _ jw) (cp _ kw)
  refine ⟨coh,(gm'.2 _ iw).2,?_⟩
  intro j S D e s t jw ij jS jD je ss tm col
  rw [← map_at km jS] at ss
  rw [← map_at mount.maps je] at col
  rw [← map_at gm' jD]
  have sm := (code _ jw _).mp ss
  have em := (mount.stage _ jw).1.map
  have coord k (kk : M.mem k n) : M.atPair t k (M.app (M.app B j) (M.app s k)) := by
    obtain ⟨x,y,kx,xy,ky⟩ := col _ kk
    rw [map_at sm kx,map_at em xy]
    exact ky
  constructor
  · intro sa
    obtain ⟨u,ua,su⟩ := (cp _ jw _).mp sa
    obtain ⟨v,vm,uv⟩ := actual_model_map_values em su.2.1
    have vb := (actual_directed_limit_relation_evaluation mount km gm code h jw ij su.2.1 vm uv).mp ua
    exact (tp _).mpr ⟨_,vb,tm,vm,fun k kk ne => by
      rw [uv _ kk,← su.2.2 _ kk ne,map_at tm (coord _ kk)]⟩
  · intro tb
    obtain ⟨v,vb,tv⟩ := (tp _).mp tb
    obtain ⟨k,u,kw,jk,um,vu⟩ := actual_directed_limit_mount_internal_tuple dr d mount lm bd nw jw tv.2.1
    obtain ⟨f,jf⟩ := d.arrow _ _ jw kw jk
    have jf' := d.admissible _ _ _ jw kw jk jf
    obtain ⟨s',sm',ss'⟩ := actual_model_map_values jf'.1 sm
    have uv := (actual_directed_limit_relation_evaluation mount km gm code h kw (dr.transitive _ _ _ ij jk) um tv.2.1
      (fun _ q => (vu _ q).symm)).mpr vb
    have cu : column M n (M.app L k) s' u p := by
      refine ⟨sm',um,?_⟩
      intro l ll no
      have bmap := (mount.stage _ kw).1.map
      have same : M.app (M.app B k) (M.app s' l) = M.app (M.app B k) (M.app u l) := by
        rw [ss' _ ll,mount.commute _ _ _ _ jw kw jk jf (sm.2 _ ll).1,vu _ ll,
          ← tv.2.2 _ ll no,map_at tv.1 (coord _ ll)]
      exact ((mount.stage _ kw).2 _ _ _ _ (bmap.2 _ (sm'.2 _ ll).1).2
        (bmap.2 _ (um.2 _ ll).1).2).1.mpr same
    have sp := (cp _ kw _).mpr ⟨_,uv,cu⟩
    exact (jf'.2.2 _ nw _ _ (code _ jw) (code _ kw) _ _
      (directed_limit_tail_coherent_reads lm km gm' code coh jw kw ij jk) _ _ ss ((code _ kw _).mpr sm') ss').mpr sp

end IU13B2.Dyadic.InternalTree.Loom
