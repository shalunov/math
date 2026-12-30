import IU13BMountWitnessSplit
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
def key (a₀ : Materials M δ W θ Tower νL Pool Par) (q : M.obj) :=
  (M.ordered M.omega
    (M.ordered M.empty
    (M.ordered M.one
    (M.ordered M.two
    (M.ordered (tag M 3)
    (M.ordered (tag M 4)
    (M.ordered (tag M 5)
    (M.ordered (tag M 6)
    (M.ordered (tag M 7)
    (M.ordered Par
    (M.ordered a₀.var
    (M.ordered a₀.main
    (M.ordered a₀.rawStock
    (M.ordered a₀.F
    (M.ordered a₀.enc
    q)))))))))))))))

theorem key_mem (a₀ : Materials M δ W θ Tower νL Pool Par)
    {Y : M.obj} (inc : Inaccessible M d) (lev : levels M d Y)
    (pm : M.mem Par (M.app Y d)) (vm : M.mem a₀.var (M.app Y d)) (qw : M.mem q M.omega) :
    M.mem (key a₀ q) (M.app Y d) := by
  have ow := Rule5.rank_omega_mem inc lev
  have num := lev.trans inc.1.1 (at_top _ _) _ ow
  have raw := parse_raw_rank inc lev a₀.sy
  have em := Rule5.rank_map_mem inc lev ow ow a₀.addr.enc
  have pair {x y} (xr : M.mem x (M.app Y d)) (yr : M.mem y (M.app Y d)) :=
    Rule5.rank_limit_closed_ordered lev inc.1.1 (Rule5.inaccessible_no_last_rank inc) xr yr
  exact pair ow (
    pair (num _ (tag_nat M 0)) (
    pair (num _ (tag_nat M 1)) (
    pair (num _ (tag_nat M 2)) (
    pair (num _ (tag_nat M 3)) (
    pair (num _ (tag_nat M 4)) (
    pair (num _ (tag_nat M 5)) (
    pair (num _ (tag_nat M 6)) (
    pair (num _ (tag_nat M 7)) (
    pair pm (
    pair vm (
    pair (num _ a₀.addr.globalNat) (
    pair raw (
    pair (raw_free_rank inc lev raw a₀.rawFree) (
    pair em (
    (num _ qw))))))))))))))))

theorem key_small (a₀ : Materials M δ W θ Tower νL Pool Par) (qw : M.mem q M.omega) :
    M.mem (key a₀ q) (M.app W δ) :=
  key_mem a₀ a₀.inc a₀.stages a₀.parδ a₀.varδ qw

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
