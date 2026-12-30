import IU13BMountNearDuoSheetReaderLow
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

structure Following (p₀ : Policy e₁ Clock νH) (I₀ E₀ h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P d ξ w flag want b y : M.obj) (r₂ : Loom.GStarRound M) (k₀ : M.obj) : Prop where
  growth : Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀
  recorded : ImageLedger p₀ f y r₂.n
  empty : LowRoot e₁ f r₂
  nonempty : SelectedCross p₀ h₀ r₁ f P w b y r₂

theorem following (m : AtCut e₁ d r₁.u R Z P f) (turn : Turn p₀ h₀ r₁)
    (stock : Resources p₀ I₀ E₀ Z) (sv : RuleSeven e₁)
    (accept : ∀ v, M.mem v E₀ → Placed e₁ v) (ledger : GroundLedger p₀ h₀ r₁.n)
    (leg : Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w))
    (node : (shiftedAtoms e₁ f).node w M.empty M.empty)
    (step : Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀) :
    Following p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀ := by
  have law := future m stock.data stock.stock stock.dx stock.rz stock.sz stock.lz sv accept
  have last := latest_cert leg node
  exact ⟨step,image_ledger m stock.data.d11 turn ledger last step,low_root m stock step.step.next,
    selected_cross m turn stock.data.d11 stock.power law ledger last step⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
