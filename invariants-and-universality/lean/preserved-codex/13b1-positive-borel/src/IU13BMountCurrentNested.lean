import IU13BMountCurrentReadRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree
variable (w₀ : Walk M L O J F Q π P C V)
include w₀
variable (rows : OddRows M L O J I W G T₀ p₀)
include rows

theorem Walk.nested (ty : M.isTrans Q)
    (iw : M.mem i M.omega) (ip : M.mem (M.app P i) I)
    (jw : M.mem j M.omega) (jp : M.mem (M.app P j) I) (lt : M.mem i j)
    (old : M.app (M.app C i) (M.app W (M.app P i)) = M.ordered (M.ordered s t) u)
    (new : M.app (M.app C j) (M.app W (M.app P j)) = M.ordered (M.ordered s' t') u') :
    M.sub t t' ∧ ¬M.sub t' t ∧ M.sub u u' := by
  obtain ⟨_,a,b,c,eq,bx,cx,img,_⟩ := w₀.row rows ty iw ip
  obtain ⟨_,d,e,g,eq',ey,gy,img',_⟩ := w₀.row rows ty jw jp
  obtain ⟨ab,rfl⟩ := ordered_inj (M := M) (img.symm.trans old)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ab
  obtain ⟨de,rfl⟩ := ordered_inj (M := M) (img'.symm.trans new)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) de
  have step := w₀.legal _ _ jw lt
  have pw := (w₀.paths.2 _ iw).1
  have qw := (w₀.paths.2 _ jw).1
  obtain ⟨f,ff⟩ := w₀.tree.arrow _ _ pw qw (.inr step)
  obtain ⟨be,eb,cg⟩ := rows.extend _ _ _ _ _ _ _ _ _ ip step ff eq eq'
  have fe := w₀.tree.admissible _ _ _ pw qw (.inr step) ff
  have tr := w₀.tree.ranks _ qw
  have el := w₀.chart _ jw
  have fb := (fe.1.2 _ bx).1
  have fc := (fe.1.2 _ cx).1
  rw [w₀.commute jw lt f ff bx,w₀.commute jw lt f ff cx]
  exact ⟨(el.sub_iff tr ty fb ey).mpr be,fun h => eb ((el.sub_iff tr ty ey fb).mp h),
    (el.sub_iff tr ty fc gy).mpr cg⟩

end Current
end Arena
end IU13B1.Neeman
