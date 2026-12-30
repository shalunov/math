import IU13BMountNearDuoSheetReaderCertifiedEntry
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
variable {Q N : M.obj}
theorem Supported.package (cutX : RegularCut M X b H Q) (db : M.mem δ b)
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ μ V X)
    (issued : Supported M δ X P N g τ η) (od : M.Ordinal δ)
    (wide : Wider M X δ b) (e : Elementary M Q (M.app g Q) k)
    (same : ∀ y, M.mem y Q → M.app k y = M.app g y) :
    ∃ row, CertifiedEntry M δ X P (M.app f (M.app W δ)) N g τ η Q (M.app g Q) row := by
  obtain ⟨ρ,β,C,B,Y,j,l,t,L,tm,mr,m,support⟩ := issued
  obtain ⟨rel,land⟩ := m.identify stage room old
  obtain ⟨I,J,D,A,E,F,S,S',T,R,G,ek,fk,sk,sk',kit,read,_,_,plane,co⟩ := land.records
  have td := od.1 _ m.2.1 _ rel.above
  have tk := cutX.hist.ord.1 _ db _ td
  have w := cutX.hist.ord.1 _ tk _ m.1
  have wr := (ord_mem od m.2.1).1 _ rel.above _ m.1
  have trQ := cutX.hist.transitive (at_top _ _) cutX.top
  obtain ⟨U,R',G',low',car,agree⟩ := Wider.carrier plane co wr wide cutX w tk
    (land.arrow.map_trans land.trans cutX.inner trQ)
  refine ⟨_,_,_,ρ,B,β,C,L,Y,j,l,t,rfl,rfl,⟨ρ,β,C,B,Y,j,l,t,L,E,F,S,S',U,R',G',k,rfl,tm,mr,m,
    ⟨I,J,D,A,kit.sq,kit.sq',kit.tri,kit.tri',kit.unary,kit.pair,kit.row,read⟩,
    ek,fk,sk,sk',car,Wider.constants plane co wr wide cutX w tk low' car agree e.1 same,same⟩,m,support⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


