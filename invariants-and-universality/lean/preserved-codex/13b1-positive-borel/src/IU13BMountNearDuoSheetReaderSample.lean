import IU13BMountNearDuoSheetReaderRealizeTest
import IU13BMountNearDuoSheetReaderOldBlock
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
def sample (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (q c τ : M.obj) :=
  M.ordered c (TwinKey.dict M a₁.enc (tuning a₁ q) τ)

theorem sample_hit (stable : Stable a₁)
    (ready : ReadyReply e₁ νH k X s t u d x τ w g h)
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree)
    (ht : M.mem (triple M νL) (M.succ θ))
    (cpl : Coupled a₁ (M.succ k) c (tuning a₁ (M.succ k)) run_test) :
    M.mem (sample a₁ (M.succ k) c τ) (M.app e₁.payload w) := by
  have cmp := ready.1
  have qw := M.laws.infinity.1.2 _ kw
  have last := below_top (below_top (below_top a₁.high))
  have td := a₁.stages.ordinals a₁.inc.1.1 (at_top _ _) _ cmp.small
  have past := a₁.inc.1.1.1 _ a₁.inc.2.1 _ qw
  have ob := ord_mem (ordinal_le a₁.ord a₁.anchor) (at_top _ _)
  have low := ob.1 _ a₁.high _ past
  have move := ready.2.1.applyAt ht (below_top (below_top a₁.high)) cmp.lowerMap cmp.lowerTruth
  refine (cmp.lowerTruth _).mpr ⟨native_row stable cmp.small cmp.inc qw cpl.1 cmp.ready cmp.dom cmp.arity,?_⟩
  exact (cpl.2 _ ht last _ td _ cmp.lowerMap).mpr
    (realize_test ht qw low cmp.lowerMap (old_block cmp tree kw vm node) move)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
