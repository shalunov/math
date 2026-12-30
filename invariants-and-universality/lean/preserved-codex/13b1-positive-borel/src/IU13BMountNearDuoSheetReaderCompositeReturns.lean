import IU13BMountNearDuoSheetReaderLandedHeight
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

variable {N : M.obj}

theorem composite_returns (m₀ : AtCut e₁ d u R Z X f)
    (m₁ : AtCut e₁ d u R Z N h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (dx : M.mem δ Z) (wx : M.mem W Z) (rank : M.mem (M.app W δ) Z)
    (names : M.mem a₁.names Z) (cx : M.mem a₁.codes Z)
    (fix : M.app f δ = δ) (sub : M.sub (M.app f (M.app W δ)) (M.app W δ))
    (rest : M.sub K (M.app W δ))
    (oi : M.mem M.omega ρ) (id : M.mem i δ) (rd : M.mem ρ δ)
    (land : Landed M X P C Y j i ρ K l t L N g) :
    Returns e₁ d u R Z N h (M.app W d) := by
  obtain ⟨gf,gs⟩ := landed_height m₀ dx wx rank fix sub rest oi id rd land
  have vd : M.mem (M.app W d) Z :=
    (cell m₁.source wx (a₁.stages.1.choose_spec.2 _ (below_top m₁.below)).2).2
  have tr := a₁.stages.trans a₁.inc.1.1 (below_top m₁.below)
  have into : M.sub (M.app W d) (M.app h (M.app W d)) := by
    intro y yd
    have im := image_mem m₁.arrow m₁.source m₁.target vd yd
    rwa [m₁.fixed _ yd] at im
  exact ⟨⟨m₁,tr,into,dx,rank,names,cx⟩,by rw [comp _ dx,fix,gf],by rwa [comp _ rank]⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
