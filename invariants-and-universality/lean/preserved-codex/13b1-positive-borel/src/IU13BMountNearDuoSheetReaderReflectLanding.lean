import IU13BMountNearDuoSheetReaderLandedRow
import IU13BMountNearDuoSheetReaderReflectBacked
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

variable {Q' H' : M.obj}
include fold in
theorem LandedRow.reflect
    (loc : Local M D₂) (pa : M.mem D₂ A₂)
    (qa : UnderRank M A₂ D₂ Q) (ia : UnderRank M A₂ D₂ Q')
    (ya : UnderRank M A₂ D₂ W) (ta' : UnderRank M A₂ D₂ τ)
    (ma : M.mem η A₂) (ha : M.mem H A₂) (ha' : M.mem H' A₂)
    (xa : M.mem X A₂) (ua : M.mem P A₂) (da : M.mem δ A₂) (na : M.mem N A₂)
    (tx : M.isTrans X) (tp : M.isTrans P) (dx : M.mem δ X) (dp : M.mem δ P)
    (tq : M.isTrans Q') (ix : Local M (M.app f₂ Q')) (px : Local M (M.app f₂ Q))
    (bx : Bounds M (M.app f₂ Q))
    (bnd : LandedRow M A₂ D₂ δ X P N Q Q' W H H' τ η k) :
    M.mem k A₂ ∧ M.Map k Q W ∧
    ∃ ρ B β C L, IndexedRow M (M.app f₂ Q) (M.app f₂ Q') (M.app f₂ W)
      (M.app f₂ H) (M.app f₂ H') (M.app f₂ τ) (M.app f₂ η) (M.app f₂ k) ρ B ∧
      HeldRanks M (M.app f₂ δ) (M.app f₂ X) (M.app f₂ P) (M.app f₂ τ) ρ β C L ∧ M.sub L (M.app f₂ N) := by
  obtain ⟨row,u,ρ,B,β,C,L,ra,ba,ca,la,rfl,br,wt,rd,c,lp,en,sub⟩ := bnd
  obtain ⟨ka,m,a,_,hit⟩ := BoundRow.indexed fold loc pa qa ia ya ta' ma ha ha' ra tq ix px bx br
  exact ⟨ka,m,_,_,_,_,_,hit,fold.inward_pair xa ua da ta'.1 a ba.1 ca.1 la.1
    tx tp dx dp wt rd c lp en,fold.sub na la.1 sub⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


