import IU13BMountWidthImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000

variable (src : Extended M X α W' Y j κ ρ E F H K l r T R P G f)
    (inc : Inaccessible M δ) (lev : levels M δ W)
    (ad : M.mem α δ) (same : M.app W' α = M.app W α)
    (into : M.sub (M.app W δ) X)

include src inc lev ad same into

theorem Extended.fixes_delta (rank : M.mem (M.app W δ) X) (dx : M.mem δ X) :
    M.app f δ = δ := by
  have small := src.below_delta inc lev ad same into rank
  have sub := (src.arrow.sub_iff src.plane.loc.trans src.plane.trans dx rank).mpr
    (lev.ordinals inc.1.1 (at_top _ _))
  have ord := Arena.Policies.NodeCode.Witness.image_ordinal src.arrow src.plane.loc.trans
    src.plane.trans dx inc.1.1
  apply M.laws.ext
  intro y
  exact ⟨fun hy => Rule5.ordinal_in_actual_rank inc.1.1 lev (at_top _ _)
    (ord_mem ord hy) (small _ (sub _ hy)),
    src.arrow.ordinal_sub_image src.plane.loc.trans src.plane.trans dx inc.1.1 y⟩

end Derived
end IU13B1.Neeman
