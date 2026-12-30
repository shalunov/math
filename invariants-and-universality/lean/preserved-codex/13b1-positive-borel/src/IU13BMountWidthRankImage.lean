import IU13BMountWidthContained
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
variable (src : Contained M δ W X κ ρ E F H K l r T R P G f)
include src

theorem Contained.rank_image : M.sub (M.app f (M.app W δ)) (M.app W δ) := by
  have rank := src.rank
  have inc := src.inc
  have lev := src.lev
  have into := src.plane.loc.trans _ rank
  intro y hy
  obtain ⟨g,b,D,C,gx,br,_,dk,gm,dc,bc,eq,low⟩ :=
    src.plane.from_fixed rank (src.constants.values _ rank) hy
  obtain ⟨β,bd,kb,bound⟩ := range_level inc lev src.below dk gm low
  have bx : M.mem (M.app W β) (M.app W δ) :=
    (lev.2 _ (at_top _ _) _).mpr ⟨β,bd,fun _ h => h⟩
  have tr := lev.trans inc.1.1 (below_top bd)
  have localImage := src.local_rank bx tr (tr _ (lev.ordinals inc.1.1 (below_top bd) _ kb))
  rw [←eq]
  exact lev.trans inc.1.1 (at_top _ _) _ localImage _
    (src.plane.into_fixed src.omega (src.constants.values _ (into _ bx))
      ⟨gx,br,D,C,⟨dk,LevyGraph.of_map gm⟩,dc,bc⟩ gm bound)

theorem Contained.fixes_delta : M.app f δ = δ := by
  have sub := (src.arrow.sub_iff src.plane.loc.trans src.plane.trans src.dx src.rank).mpr
    (src.lev.ordinals src.inc.1.1 (at_top _ _))
  have ord := Arena.Policies.NodeCode.Witness.image_ordinal src.arrow src.plane.loc.trans
    src.plane.trans src.dx src.inc.1.1
  apply M.laws.ext
  intro y
  exact ⟨fun hy => Rule5.ordinal_in_actual_rank src.inc.1.1 src.lev (at_top _ _)
    (ord_mem ord hy) (src.rank_image _ (sub _ hy)),
    src.arrow.ordinal_sub_image src.plane.loc.trans src.plane.trans src.dx src.inc.1.1 y⟩
end Derived
end IU13B1.Neeman
