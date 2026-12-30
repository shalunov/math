import IU13BMountNearDuoSheetReaderBasedPlay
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
theorem code_play (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (X f h n l k t u w x s i models labels : Nat) :
    CodeWith M (fun q => BasedPlay p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q X) (q f) (q h)
      ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩ (q i) (q models) (q labels)) := by
  unfold BasedPlay
  apply CodeWith.both (code_moving_stage ok δ W d Z X f)
  apply CodeWith.both (code_turn ok p₀ I₀ E₀ f h n l k t u w x s)
  apply CodeWith.both ((param_fixed M d).mem (param_var M i))
  apply CodeWith.both ((param_var M i).mem (param_fixed M δ))
  apply CodeWith.both
  · playcode ok
  apply CodeWith.both (code_tape ok p₀ Γ Catalog d Z τ₀ w₀ X f h n i models labels)
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

