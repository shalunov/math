import IU13BMountNearDuoSheetReaderRanksBelow
import IU13BMountNearDuoSheetReaderRankTables
import IU13BMountNearDuoSheetReaderNarrowCarrier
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
variable {Q Q' H' b' N : M.obj}
variable (cutX : RegularCut M X b H Q) (cutP : RegularCut M P b' H' Q')
variable (db : M.mem δ b) (db' : M.mem δ b')
variable (issued : Issuance M δ X P K N g τ η)

include cutX cutP db db' in
theorem common_graphs (c : CommonCut M δ ρ X P τ β C B)
    (sx : Sheltered M X δ) (sp : Sheltered M P δ) :
    M.mem B Q ∧ M.mem B Q' ∧ M.isTrans B ∧ M.sub τ B ∧
      AgreeOn M Q' Q τ B ∧ AgreeOn M Q' Q τ τ := by
  obtain ⟨cx,cp,bc,tb,sb,_,_⟩ := common_base c cutX cutP db db'
  have px := cutX.hist.trans _ cutX.inner
  have pp := cutP.hist.trans _ cutP.inner
  have hx := sx _ c.bound c.left _ c.cp c.wc
  have hp := sp _ c.bound c.right _ c.cx c.wc'
  have tx := cutX.hist.transitive (at_top _ _) cutX.top
  have tp := cutP.hist.transitive (at_top _ _) cutP.top
  have tc := hx.2.1 _ c.between
  have agree L (lc : M.mem L C) : AgreeOn M Q' Q τ L := by
    intro a' typed
    exact ⟨fun p' => tx _ cx _ ((within_rank hp (cutP.hist.trans _ c.cx) tc lc _ typed).mp (pp _ p')),
      fun x' => tp _ cp _ ((within_rank hx (cutX.hist.trans _ c.cp) tc lc _ typed).mp (px _ x'))⟩
  exact ⟨tx _ cx _ bc,tp _ cp _ bc,tb,sb,agree _ bc,agree _ tc⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
