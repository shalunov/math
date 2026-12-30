import IU13BMountWitnessMapRange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

theorem at_low (a₀ : Materials M δ W θ Tower νL Pool Par) (bt : M.mem β (M.succ θ))
    (db : M.mem δ β) (ad : M.mem α δ) :
    M.mem (M.app W α) (M.app Tower β) :=
  inside_stage a₀ bt db _ (level_mem a₀.stages (at_top _ _) ad)

theorem pair_high (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (gap : M.mem (nativeRankFour M (M.succ η)) β)
    (xL : M.mem x (M.app Tower (M.succ η))) (yL : M.mem y (M.app Tower (M.succ η))) :
    M.mem (M.ordered x y) (M.app Tower β) := by
  have ob := ordinal_le a₀.ord bt
  have sb := ob.1 _ gap _ (below_top (below_top (at_top M (M.succ (M.succ η)))))
  exact ordered_at a₀.lev (below_top (below_le a₀.ord bt sb)) bt (at_top _ _) sb xL yL

theorem bounded_permutation (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β)
    (nw : M.mem n M.omega) (pr : Perm M n s) : M.mem s (M.app Tower β) := by
  have nd := a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ nw)
  exact inside_stage a₀ bt db _ (Rule5.rank_map_mem a₀.inc a₀.stages nd nd pr.1)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
