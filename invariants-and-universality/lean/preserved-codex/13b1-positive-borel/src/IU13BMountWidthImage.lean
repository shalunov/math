import IU13BMountWidthSmall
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

theorem Extended.below_delta (rank : M.mem (M.app W δ) X) :
    M.sub (M.app f (M.app W δ)) (M.app W δ) := by
  intro y hy
  obtain ⟨g,b,D,C,gx,br,_,dk,gm,dc,bc,eq,low⟩ :=
    src.plane.from_fixed rank (src.constants.values _ rank) hy
  have kd := inc.1.1.1 _ ad _ (src.source.cut.1.1.1 _ src.source.below _ src.source.past)
  obtain ⟨β,bd,kb,bound⟩ := range_level inc lev kd dk gm low
  have bx : M.mem (M.app W β) (M.app W δ) :=
    (lev.2 _ (at_top _ _) _).mpr ⟨β,bd,fun _ h => h⟩
  have tr := lev.trans inc.1.1 (below_top bd)
  have localImage := src.local_rank inc lev ad same into bx tr
    (tr _ (lev.ordinals inc.1.1 (below_top bd) _ kb))
  rw [←eq]
  exact lev.trans inc.1.1 (at_top _ _) _ localImage _
    (src.plane.into_fixed src.source.regular.2.1 (src.constants.values _ (into _ bx))
      ⟨gx,br,D,C,⟨dk,LevyGraph.of_map gm⟩,dc,bc⟩ gm bound)

end Derived
end IU13B1.Neeman
