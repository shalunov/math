import IU13BMountNearDuoSheetReaderHit
import IU13BMountNearDuoSheetReaderSharedStart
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

theorem hit_at (wood : Woodin M δ) (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (env : Envelope a₁ α ρ d T j f U μ V P' f') (tr : M.mem τ ρ)
    (m₀ : AtCut e₁ d r₁.u R (M.app V μ) P' f') (stock : Supplies p₀ I₀ E₀ (M.app V μ))
    (ans : OddComparison e₁ νH r₁.k A r₁.s r₁.t r₁.u d x τ w g h)
    (step : Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w flag want b y r₂ i)
    (book : Booked e₁ f' r₂ i) :
    Under a₁ τ ∧ ∃ c, ProgramAt a₁ (M.succ r₂.k) c Require ∧ Hit e₁ r₂.k r₂.u i c := by
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  have under : Under a₁ τ := by
    intro a b pair
    obtain ⟨ka,kb⟩ := reg.mark_rank (a₁ := a₁) pair
    have mono := a₁.stages.mono a₁.inc.1.1 (below_top ans.small) ans.jump
    exact ⟨mono _ ka,mono _ kb⟩
  have now := step.growth.step.next
  obtain ⟨c,pr⟩ := program a₁ require_code (M.laws.infinity.1.2 _ now.legal.2.1)
  have sub := m₀.source _ (env.includes _ reg.rank)
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 ans.small
  have ia := (true_ranks env tr ans.inc lev ans.jump).1
  exact ⟨under,c,pr,hit wood stable rank m₀ stock sub now book step.growth.below step.growth.newer ia pr⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
