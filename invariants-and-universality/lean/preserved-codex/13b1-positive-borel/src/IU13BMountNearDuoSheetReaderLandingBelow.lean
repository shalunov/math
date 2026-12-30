import IU13BMountNearDuoSheetReaderAlignedCuts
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
theorem common_landing
    (src : RegularCut M N α U A) (drop : M.mem ρ α)
    (old : RegularCut M Y ρ J L) (into : M.sub L N)
    (big : RegularCut M N b H C) (rb : M.mem ρ b) (inside : M.mem C Y) :
    M.atPair U ρ L := by
  obtain ⟨D,d⟩ := src.hist.exists_at (below_top drop)
  obtain ⟨D',d'⟩ := big.hist.exists_at (below_top rb)
  have h := src.hist.lower drop
  have c := big.hist.lower rb
  have sub := h.common c d d'
  have dx := src.hist.trans _ (edge_mem src.hist.trans src.hist.book d)
  have dy : M.sub D Y := fun x p =>
    old.hist.trans _ inside _ ((big.hist.below (at_top _ _) big.top rb d').2 _ (sub x p (dx x p)))
  have eq := M.laws.ext D L fun x => ⟨fun p => h.common old.hist d old.top x p (dy x p),
    fun p => old.hist.common h old.top d x p (into x p)⟩
  rwa [←eq]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


