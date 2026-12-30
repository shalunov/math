import IU13BMountWitnessDecode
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

theorem cells (a₀ : Materials M δ W θ Tower νL Pool Par)
    (et : M.mem (M.succ η) (M.succ θ)) (de : M.mem δ η)
    (ad : M.mem α δ) (ta : M.mem τ α) (nw : M.mem n M.omega)
    (pl : M.mem p (M.app Tower η)) (su : M.mem S (M.app Tower (M.succ η)))
    (cu : M.mem C (M.app Tower (M.succ η))) (bu : M.mem B (M.app Tower (M.succ η)))
    (row : RankedRows M (M.app Tower (M.succ η)) (M.app Tower η) (M.app W α)
      M.omega M.empty M.one M.two (tag M 3) (tag M 4) (tag M 5) (tag M 6) (tag M 7) Par a₀.var a₀.main δ a₀.rawStock a₀.F a₀.enc
      n p S τ (M.app W τ) C B) :
    Inside M (M.app Tower (M.succ η)) (M.app Tower η) (M.app W α)
      M.omega M.empty M.one M.two (tag M 3) (tag M 4) (tag M 5) (tag M 6) (tag M 7) Par a₀.var a₀.main δ a₀.rawStock a₀.F a₀.enc
      n p S τ (M.app W τ) C B := by
  have tr := a₀.lev.trans a₀.ord et
  have du := below_top de
  have sub := inside_stage a₀ et du
  have ow := sub _ (Rule5.rank_omega_mem a₀.inc a₀.stages)
  have num := tr _ ow
  have raw := parse_raw_rank a₀.inc a₀.stages a₀.sy
  have lo := level_mem a₀.lev et (at_top _ _)
  have td := a₀.inc.1.1.1 _ ad _ ta
  exact ⟨tr,⟨lo,at_low a₀ et du ad,ow,num _ (tag_nat M 0),
    num _ (tag_nat M 1),
    num _ (tag_nat M 2),
    num _ (tag_nat M 3),
    num _ (tag_nat M 4),
    num _ (tag_nat M 5),
    num _ (tag_nat M 6),
    num _ (tag_nat M 7),
    sub _ a₀.parδ,sub _ a₀.varδ,num _ a₀.addr.globalNat,a₀.lev.ordinals a₀.ord et _ du,
    sub _ raw,sub _ (raw_free_rank a₀.inc a₀.stages raw a₀.rawFree),sub _ a₀.encδ,
    num _ nw,tr _ lo _ pl,su,sub _ (a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ td),
    at_low a₀ et du td,cu,bu⟩,row⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
