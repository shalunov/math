import IU13BMountNearDuoSheetReaderBookChoice
import IU13BMountWidthLaterPlane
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
structure LocalStage (M : ZFCModel.{0}) (X : M.obj) : Prop where
  loc : Local M X
  bounds : Bounds M X
  lists : HasLists M X X

theorem prior_working (env : Envelope a₁ α ρ d T j f U μ V P' f') (dt : M.mem δ θ)
    (fix : M.app f' δ = δ) :
    LocalStage M P' ∧ ∀ i, M.mem i δ → Los.Selects M P' i := by
  have dm := env.cf.1.1.1 _ env.above _ dt
  have wm := env.cf.1.1.1 _ dm _ a₁.inc.2.1
  have old := initial_stock env.cf wm env.lev
  obtain ⟨loc,lists⟩ := prior_local env dt
  have bound := (bounds_transfer env.arrow old.trans env.trans old.nat).mp old.bounds
  refine ⟨⟨loc,bound,lists⟩,fun i id => ?_⟩
  exact Bank.ranks_select env.cf wm env.lev dm env.arrow env.trans (by rwa [fix])

theorem odd_working (dt : M.mem δ θ)
    (ext : Expanded p₀ I₀ E₀ Γ A τ w R u L ρ l t U μ V P f)
    (rd : M.mem ρ δ) (dr : M.mem τ ρ) (region : M.sub ρ L) (closed : HasLists M L L) :
    LocalStage M P := by
  have stk := odd_stock dt ext rd dr region closed
  obtain ⟨E,F,H,K,T,B,G,cf,lev,tm,_,_,_,_,path,_⟩ := ext
  have wm := cf.1.1.1 _ tm _ (a₁.ord.1 _ dt _ a₁.inc.2.1)
  have old := initial_stock cf wm lev
  have tr := path.step.target
  have bound := (bounds_transfer path.step.arrow old.trans tr old.nat).mp old.bounds
  exact ⟨old.toLocal.up path.step.arrow tr,bound,stk.lists⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
