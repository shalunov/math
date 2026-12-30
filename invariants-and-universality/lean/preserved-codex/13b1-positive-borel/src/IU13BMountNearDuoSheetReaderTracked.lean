import IU13BMountNearDuoSheetReaderSelection
import IU13BMountNearDuoSheetReaderMarkedStart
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

structure Tracked (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) : Prop where
  valid : Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i
  room : StageRoom M δ θ μ V X
  records : MarkedTape p₀ f h₀ r₁.n i

theorem tracked_start
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (turn : Turn p₀ h₀ r₁) (start : r₁.n = M.empty)
    (low : M.mem w (M.app f' (M.app W d))) (bit : M.mem b M.two)
    (prepared : ReadyReply e₁ νH r₁.k M.empty r₁.s r₁.t r₁.u d x τ w g h)
    (cpl : Coupled a₁ (M.succ r₁.k) c (tuning a₁ (M.succ r₁.k)) run_test)
    (paid : M.mem (sample a₁ (M.succ r₁.k) c τ) (M.app e₁.payload w))
    (room : StageRoom M δ θ μ V P')
    (now : Guarded p₀ I₀ E₀ d r₁.u R (M.app V μ) P' f' y r₂ k₀)
    (ans : Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w flag want b y r₂ k₀) :
    Tracked p₀ I₀ E₀ d r₁.u R μ V P' f' y r₂ k₀ := by
  have a := prepared.1
  have stamp : MarkedReply e₁ r₁.k w τ := ⟨a.small,a.ready,a.dom,a.arity,a.issued,c,cpl,paid⟩
  exact ⟨now,room,marked_start stage now.stage turn start low bit stamp ans⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
