import IU13BMountNearDuoSheetReaderTuple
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
theorem spell (c : Crossing e w u p q η ξ args σ f h) (qw : M.mem q M.omega) :
    Spell M p q (M.app Tower ξ) h args σ f := by
  refine ⟨c.am,c.pr,?_,?_⟩
  · intro i ip x _ ix
    have iw := M.omega_ord.1 _ qw _ (c.size _ ip)
    have eq := (c.front _ ip).symm.trans (map_at c.am ix)
    exact eq ▸ (c.fm.2 _ iw).2
  intro i iq j _ x _ ij jx
  have iw := M.omega_ord.1 _ qw _ iq
  have eq := c.order i iq
  rw [map_at c.pr.1 ij,map_at c.am jx] at eq
  exact eq ▸ (c.hm.2 _ iw).2

theorem packet_stock (cf : M.Cofinality μ μ) (lev : levels M μ V) (wm : M.mem M.omega μ) :
    Cut.LocalStock M (M.app V μ) := by
  have stock := initial_stock cf wm lev
  exact ⟨stock.toFragment,stock.lists,Cut.finite_cuts lev⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
