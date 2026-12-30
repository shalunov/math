import IU13BMountNearDuoSheetReaderReplyPayload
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
theorem saved_code (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G : M.obj) (l τ : Nat) :
    CodeWith M (fun s => Saved p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G (s l) (s τ)) := by
  change CodeWith M (fun s => (s l = M.empty ∧ s τ = τ₀) ∨
    ∃ j, M.mem j M.omega ∧ s l = M.succ j ∧
      ReplyAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U j (M.app G j) (s τ))
  apply CodeWith.either
  · playcode ok
  apply CodeWith.some
  apply CodeWith.both
  · playcode ok
  apply CodeWith.both
  · playcode ok
  have val : TermWith M (fun s => M.app G (s 0)) := by playcode ok
  exact val.bind (fun s q => ReplyAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U (s 0) q (s (τ+1)))
    (reply_at_code ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U 1 0 (τ+2))

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
