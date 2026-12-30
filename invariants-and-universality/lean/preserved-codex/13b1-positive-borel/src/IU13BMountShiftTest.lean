import IU13BMountShiftInput
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

namespace Transfer
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
include d

theorem lift_test {bit : Bool} (u : Entry M Z κ ρ E f a) (v : Entry M Z κ ρ E g b)
    (test : ShortBinaryTest M f g S bit) (row : M.atPair F S C) :
    ShortBinaryTest M (M.app π f) (M.app π g) (M.app σ S) bit ∧
    M.atPair (M.app σ F) (M.app σ S) (M.app σ C) ∧
    (M.atPair (M.app σ C) (M.app σ a) (M.app σ b) ↔ M.atPair C a b) := by
  have sy := key_mem d.fromIssuer.trans d.second row
  have cy := edge_mem d.fromIssuer.trans d.second row
  have sl := d.square sy (by
    obtain ⟨_,_,_,_,mf,_,_⟩ := u
    obtain ⟨_,_,_,_,mg,_,_⟩ := v
    intro x xs
    obtain ⟨i,j,_,_,t,r,e,_⟩ := (test _).mp xs
    exact ⟨i,j,mf.1 _ (pair_domain mf.2.map t).1,mg.1 _ (pair_domain mg.2.map r).1,e⟩)
  have sz := d.common _ sl
  have pr := d.fromIssuer.ordered (d.fromIssuer.trans _ d.r _ u.2.1)
    (d.fromIssuer.trans _ d.r _ v.2.1)
  have equ := d.issuer.mem_iff pr cy
  rw [d.issuer.ordered d.fromIssuer.trans d.toIssuer.trans pr] at equ
  refine ⟨?_,d.issuer.atPair d.fromIssuer.trans d.toIssuer.trans d.second row,equ⟩
  rw [←d.fix _ sl]
  have same := d.pred.transfer3 (binary_test_in_adm M bit) u.1 v.1 sz
  have raw := (binary_test_in_iff d.fromSource.trans u.1 v.1 sz (fun _ _ => d.fromSource.ordered)).mpr test
  exact (binary_test_in_iff d.toSource.trans (d.pred.1.2 _ u.1).1 (d.pred.1.2 _ v.1).1
    (d.pred.1.2 _ sz).1 (fun _ _ => d.toSource.ordered)).mp (same.mp raw)
end Transfer
end IU13B1.Neeman
