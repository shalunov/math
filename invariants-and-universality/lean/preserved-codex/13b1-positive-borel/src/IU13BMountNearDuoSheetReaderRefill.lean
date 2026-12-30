import IU13BMountNearDuoSheetReaderFillCodes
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

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem FillCodes.keep (law : FillCodes M P M.omega (M.power M.omega) a₁.rawStock a₁.enc L K)
    (tp : M.isTrans P) (lp : M.mem L P) (tr : M.isTrans L)
    (pc : M.mem p a₁.codes) (pl : M.mem p L) : M.mem p K := by
  obtain ⟨c,cr,m,eq,n,nw,D,dw,mm,dom⟩ := decoder a₁ _ pc
  subst p
  have ml := (ordered_parts tr pl).2
  exact law _ pl _ cr _ (tp _ lp _ ml) rfl n nw D dw
    ⟨mm.1,fun _ i => ⟨edge_mem tr ml (mm.2 _ i).2,(mm.2 _ i).2⟩⟩ dom

theorem refill (m₀ : AtCut e₁ d u R Z P f)
    (rank : M.mem (M.app W δ) Z) (codes : M.mem a₁.codes Z)
    (pc : M.mem p a₁.codes) (pl : M.mem p (M.app f (M.app W δ))) :
    M.mem p (M.app f a₁.codes) := by
  obtain ⟨V,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)
  have om := Rule5.rank_omega_mem m₀.strong lev
  have pw := Rule5.rank_power_mem m₀.strong lev om
  have raw := parse_raw_rank m₀.strong lev a₁.sy
  have enc := Rule5.rank_map_mem m₀.strong lev om om a₁.addr.enc
  rw [←eq] at pw raw enc om
  have lift := lift_fillCodes m₀.arrow m₀.source m₀.target (m₀.rank _ om) (m₀.rank _ pw)
    (m₀.rank _ raw) (m₀.rank _ enc) rank codes (fill_codes a₁ Z)
  rw [m₀.fixed _ om,m₀.fixed _ pw,m₀.fixed _ raw,m₀.fixed _ enc] at lift
  have tr := m₀.arrow.map_trans m₀.target rank (a₁.stages.trans a₁.inc.1.1 (at_top _ _))
  exact lift.keep m₀.target (m₀.arrow.1.2 _ rank).1 tr pc pl
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
