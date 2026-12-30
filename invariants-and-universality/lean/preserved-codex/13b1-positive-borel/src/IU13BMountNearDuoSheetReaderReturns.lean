import IU13BMountNearDuoSheetReaderRepeat
import IU13BMountWidthRankImage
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
structure Returns (e₁ : Equipped a₁ Tree Subtype High Cap) (τ w R Z P f L : M.obj) : Prop extends
    Along e₁ τ w R Z P f L where
  still : M.app f δ = δ
  sub : M.sub (M.app f (M.app W δ)) (M.app W δ)

theorem reverse_cut (om : M.mem M.omega ρ)
    (ext : Expanded p₀ I₀ E₀ Γ A τ w R u L ρ l t U μ V P f) :
    Returns e₁ τ w R (M.app V μ) P f L := by
  obtain ⟨E,F,H,K,T,B,G,_,_,_,_,table,plane,co,path,_⟩ := ext
  have core : Derived.Contained M δ W (M.app V μ) τ ρ E F H K l t T B P G f :=
    ⟨a₁.inc,a₁.stages,table,plane,path.step.arrow,co,om,path.step.below,path.rank,path.dx⟩
  exact ⟨path,core.fixes_delta,core.rank_image⟩

variable (path : Returns e₁ τ w R Z P f L)
include path

theorem Returns.codes_back : M.sub (M.app f a₁.codes) a₁.codes := by
  have m₀ := path.step
  obtain ⟨W',lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)
  have om := Rule5.rank_omega_mem m₀.strong lev
  have pw := Rule5.rank_power_mem m₀.strong lev om
  have rw₀ := parse_raw_rank m₀.strong lev a₁.sy
  have en := Rule5.rank_map_mem m₀.strong lev om om a₁.addr.enc
  rw [←eq] at pw rw₀ en om
  have dec := lift_decoded m₀.arrow m₀.source m₀.target (m₀.rank _ om) (m₀.rank _ pw)
    (m₀.rank _ rw₀) (m₀.rank _ en) path.rank path.codes (decoder a₁)
  rw [m₀.fixed _ om,m₀.fixed _ pw,m₀.fixed _ rw₀,m₀.fixed _ en] at dec
  exact dec.subset a₁ path.sub
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
