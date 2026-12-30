import IU13BMountNearDuoSheetReaderReflectEntry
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
variable {D₁ D₂ Picker Out Q N row : M.obj}
variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)
variable (desk : Desk M δ L A D₁ D₂ Picker) (keep : M.mem Picker A₂)

include fold in
theorem Counted.restricts
    (qa : M.mem Q A₂) (wa : M.mem W A₂) (ka : M.mem k A₂)
    (km : M.Map k Q W) (same : ∀ x, M.mem x Q → M.app k x = M.app g x)
    (read : ∀ x, M.mem x A₂ → M.mem x Q → M.app (M.app f₂ g) (M.app f₂ x) = M.app f₂ (M.app g x))
    (small : Elementary M (M.app f₂ Q) (M.app f₂ W) j)
    (agree : ∀ x, M.mem x (M.app f₂ Q) → M.app j x = M.app (M.app f₂ g) x) :
    M.app f₂ k = j := by
  apply M.map_ext (fold.map ka qa wa km) small.1
  intro u h
  obtain ⟨x,xa,xq,rfl⟩ := (fold.cut.graph.image qa).mp h
  rw [fold.eval ka qa wa km xa xq,same _ xq,agree _ h,read _ xa xq]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


