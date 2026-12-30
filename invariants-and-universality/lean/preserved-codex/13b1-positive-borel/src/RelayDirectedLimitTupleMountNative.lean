import RelayLimitInternalTupleMountNative
import RelayFiniteDirectedStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

structure ActualDirectedElementaryDiagram (M : ZFCModel.{0}) (I O L J : M.obj) : Prop where
  ranks : ∀ i, M.mem i I → M.isTrans (M.app L i)
  arrow : ∀ i k, M.mem i I → M.mem k I → M.atPair O i k → ∃ f, StageArrow M J i k f
  admissible : ∀ i k f, M.mem i I → M.mem k I → M.atPair O i k →
    StageArrow M J i k f → Elementary M (M.app L i) (M.app L k) f
  unique : ∀ i k f g, StageArrow M J i k f → StageArrow M J i k g → f = g
  cocycle : ∀ i k l f g h, M.mem i I → M.mem k I → M.mem l I →
    M.atPair O i k → M.atPair O k l → StageArrow M J i k f → StageArrow M J k l g →
    StageArrow M J i l h → ∀ x, M.mem x (M.app L i) → M.app h x = M.app g (M.app f x)

structure ActualDirectedLimitMount (M : ZFCModel.{0}) (I O L J T C B : M.obj) : Prop where
  maps : M.Map B I C
  stage : ∀ i, M.mem i I → AttemptAtomic M (M.app B i) (M.app L i) T
  commute : ∀ i k f x, M.mem i I → M.mem k I → M.atPair O i k →
    StageArrow M J i k f → M.mem x (M.app L i) →
    M.app (M.app B k) (M.app f x) = M.app (M.app B i) x
  cover : ∀ y, M.mem y T →
    ∃ i x, M.mem i I ∧ M.mem x (M.app L i) ∧ M.app (M.app B i) x = y

theorem actual_directed_limit_mount_internal_tuple {I O L J T C B A U n t i : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (mount : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I U) (bound : ∀ k, M.mem k I → M.sub (M.app L k) A)
    (nw : M.mem n M.omega) (iw : M.mem i I) (tm : M.Map t n T) :
    ∃ k s, M.mem k I ∧ M.atPair O i k ∧ M.Map s n (M.app L k) ∧
      ∀ j, M.mem j n → M.app (M.app B k) (M.app s j) = M.app t j := by
  obtain ⟨P,pp⟩ := M.cartesian I A
  obtain ⟨R,r⟩ := M.relate n P (push L (push B (M.env t)))
    (fun q => PackedStageRead M (q 2) (q 3) (q 4) (q 0) (q 1))
    (by unfold PackedStageRead; sets16410)
  change M.Rel n P R (PackedStageRead M L B t) at r
  obtain ⟨Z,zm,zr⟩ := select r (by
    intro j jj
    obtain ⟨k,x,kw,xl,read⟩ := mount.cover _ (tm.2 _ jj).1
    have xA := bound _ kw _ xl
    exact ⟨_,(pp _).mpr ⟨k,x,kw,xA,rfl⟩,k,x,_,_,_,rfl,(lm.2 _ kw).2,xl,
      (mount.maps.2 _ kw).2,(LevyGraph.map (mount.stage _ kw).1 |>.2 _ xl).2,
      read.symm ▸ (tm.2 _ jj).2⟩)
  obtain ⟨Index,ir⟩ := M.relate n I (push Z (M.env A))
    (fun q => ∃ x p, p = M.ordered (q 1) x ∧ M.atPair (q 2) (q 0) p ∧ M.mem x (q 3))
    (by sets16410)
  change M.Rel n I Index (fun j k => ∃ x p, p = M.ordered k x ∧ M.atPair Z j p ∧ M.mem x A) at ir
  obtain ⟨im,ids⟩ := ir.map (by
    intro j jj
    obtain ⟨k,x,kw,xa,eq⟩ := (pp _).mp (zm.2 _ jj).1
    refine ⟨k,kw,⟨x,_,eq,(zm.2 _ jj).2,xa⟩,?_⟩
    rintro l _ ⟨y,p,r,zp,_⟩
    exact (ordered_inj (M := M) (r.symm.trans ((map_at zm zp).symm.trans eq))).1)
  obtain ⟨k,kw,ik,bk⟩ := actual_directed_finite_image_bound dr nw im iw
  obtain ⟨Q,qr⟩ := M.relate n (M.app L k) (push Z (push J (M.env k)))
    (fun q => ∃ p l x a u, p = M.ordered l x ∧ M.atPair (q 2) (q 0) p ∧
      u = M.ordered l (q 4) ∧ M.atPair (q 3) u a ∧ M.atPair a x (q 1)) (by sets16410)
  change M.Rel n (M.app L k) Q (fun j y => ∃ p l x a u, p = M.ordered l x ∧
    M.atPair Z j p ∧ u = M.ordered l k ∧ M.atPair J u a ∧ M.atPair a x y) at qr
  have source j (jj : M.mem j n) :
      ∃ x, M.app Z j = M.ordered (M.app Index j) x ∧ M.mem x (M.app L (M.app Index j)) ∧
        M.app (M.app B (M.app Index j)) x = M.app t j := by
    obtain ⟨l,x,X,e,y,p,zz,xX,be,xy,ty⟩ := zr _ jj
    obtain ⟨x',p',ep,zp',_⟩ := ids _ jj
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (p.symm.trans ((map_at zm zp').trans ep))
    have lw := (im.2 _ jj).1
    rw [← map_at lm zz] at xX
    rw [← map_at mount.maps be] at xy
    exact ⟨x,p,xX,(map_at (mount.stage _ lw).1.map xy).trans (map_at tm ty).symm⟩
  obtain ⟨s,ss,sr⟩ := select qr (by
    intro j jj
    obtain ⟨x,zj,xl,_⟩ := source _ jj
    have lw := (im.2 _ jj).1
    obtain ⟨a,aa⟩ := d.arrow _ _ lw kw (bk _ jj)
    have e := d.admissible _ _ _ lw kw (bk _ jj) aa
    obtain ⟨u,eu,ua⟩ := aa
    exact ⟨_,(e.1.2 _ xl).1,_,_,_,a,u,zj,(zm.2 _ jj).2,eu,ua,(e.1.2 _ xl).2⟩)
  refine ⟨k,s,kw,ik,ss,?_⟩
  intro j jj
  obtain ⟨x,zj,xl,read⟩ := source _ jj
  obtain ⟨p,l,y,a,u,pz,zp,eu,ua,ay⟩ := sr _ jj
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (pz.symm.trans ((map_at zm zp).symm.trans zj))
  have lw := (im.2 _ jj).1
  have aa : StageArrow M J _ _ a := ⟨u,eu,ua⟩
  have ea := d.admissible _ _ _ lw kw (bk _ jj) aa
  rw [← map_at ea.1 ay,mount.commute _ _ _ _ lw kw (bk _ jj) aa xl,read]

end IU13B2.Dyadic.InternalTree.Loom
