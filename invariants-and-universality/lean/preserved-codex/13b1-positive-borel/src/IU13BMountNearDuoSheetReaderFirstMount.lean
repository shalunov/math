import IU13BMountNearDuoSheetReaderRelayLegal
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
variable {r₂ : Loom.GStarRound M}

structure FirstMount (p₀ : Policy e₁ Clock νH) (I₀ E₀ μ V f X d u R i : M.obj) : Prop where
  cm : M.Cofinality μ μ
  lev : levels M μ V
  dm : M.mem δ μ
  di : M.mem d i
  oi : M.Ordinal i
  step : AtCut e₁ d u R (M.app V μ) X f
  rank : M.mem (M.app W δ) (M.app V μ)
  codes : M.mem a₁.codes (M.app V μ)
  stock : Supplies p₀ I₀ E₀ (M.app V μ)
  filter : M.mem p₀.filter (M.app V μ)
  fix : M.app f δ = δ
  under : Under a₁ d

theorem first_mount (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (stage : Staged e₁ (full_box p₀ h₀ r₁ U) α ρ d T j f μ V P' f' τ w r₁)
    (m₀ : AtCut e₁ d r₁.u R (M.app V μ) P' f')
    (stock : Supplies p₀ I₀ E₀ (M.app V μ))
    (past : M.mem d τ)
    (step : Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w M.empty b b y r₂ i) :
    FirstMount p₀ I₀ E₀ μ V f' P' d r₁.u R i := by
  have env := stage.held
  obtain ⟨_,reg⟩ := env.original.region cf dt ad
  have fx := (offered_parts m₀.source stage.keeps).2.1
  have oi := step.growth.ordinal
  exact ⟨env.cf,env.lev,env.cf.1.1.1 _ env.above _ dt,oi.1 _ step.growth.newer _ past,oi,m₀,
    env.includes _ reg.rank,env.includes _ (reg.inside a₁ a₁.codes_low),stock,fx,(delta env reg ad).1,
    fun _ _ z => reg.mark_rank (a₁ := a₁) z⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
