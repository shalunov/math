import IU13BSuccessorBoth

namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection Rank
variable {M : ZFCModel.{0}} {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {B A S α h P I D H Q R T V C : M.obj}
set_option maxHeartbeats 1500000

open IU11121.Forcing IU11121.Extension IU13B1
open Rank.Successor
open IU13B2.Dyadic (Stock EdgeName Ext successor secondPresentation F ck f_bit inputs)

def JointTrace (E : ZFCModel.{0}) (B A D : E.obj) :=
  ∀ (M : ZFCModel.{0}) (S : Stock M) (N : M.obj) (a : EdgeName S N)
    (G : Set M.obj) (g : Generic (IU13B2.Dyadic.first M) G)
    (Y : Set (Ext g).obj) (h : Generic (successor S g) Y)
    (i : Inclusion (extension (secondPresentation S a g) h) E),
    let e := through g (later (secondPresentation S a g) h i)
    ∃ U V, E.mem U B ∧ E.mem V B ∧ complement E (E.power E.omega) U V ∧
      ∀ x y, (Ext g).atPair (IU13B2.Dyadic.F g) (ck g x) (ck g y) →
        (E.mem (e.j x) U ↔ E.atPair A (e.j x) (e.j y)) ∧
        (E.mem (e.j x) V ↔ E.atPair D (e.j x) (e.j y))

theorem joint_trace (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) P)
    (cd : complement M P A D) (tr : Traces M T C A) : JointTrace M C A D := by
  intro V S N a G g Y h i e
  obtain ⟨U,u,t⟩ := trace_above g a h i top sigma tr
  obtain ⟨W,w,v⟩ := sigma.sigma.compl _ u
  refine ⟨U,W,u,w,v,?_⟩
  intro x y r
  obtain ⟨p,hp,b⟩ := (f_bit g x y).mp r
  have q := inputs (g.valid _ hp) b
  have l := real_image e q.1
  have k := real_image e q.2
  have eq : M.mem (e.j x) U ↔ M.atPair A (e.j x) (e.j y) := t _ _ r
  exact ⟨eq,(v _).trans ((and_iff_right l).trans ((not_congr eq).trans
    ((and_iff_right ((prod _).mpr ⟨_,_,l,k,rfl⟩)).symm.trans (cd _).symm)))⟩

end IU13B.ModelBT.Wadge.Projective
