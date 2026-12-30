import IU13BMountNearDuoSheetReaderWideRows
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

variable {N L₁ ρ₁ : M.obj}

theorem landed_low (inc : Inaccessible M δ) (rows : WideRows M X δ (M.app f W))
    (pair : PairRanks M δ i X P L₁ ρ₁ β C B)
    (arrow : RelativeMap M C B Y j i ρ L l t)
    (di : Diagram M P M.omega C B Y j i ρ L l t)
    (land : Landed M X P C Y j i ρ K l t L N g) :
    M.sub L (M.app g (M.app (M.app f W) i)) := by
  obtain ⟨ib,_,bd,_,_,_,cx,_,wc,_,_,bx,_,wb,_⟩ := pair
  obtain ⟨_,tr,mem⟩ := rows _ bd _ cx wc

  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,I,ic,F,fc,J,_,G,_,_,map,ij,fg,all⟩ := di
  have cut := rows _ (inc.1.1.1 _ bd _ ib) _ bx wb
  have bc := mem i ib _ bx cut.1.1
  have img := image_map arrow.elem tr arrow.trans ic bc fc map
  rw [map_at arrow.elem.1 ij,map_at arrow.elem.1 fg] at img
  rw [cut.1.read]
  intro x xl
  obtain ⟨a,_,_,hit⟩ := all _ xl
  exact (land.read _ bc _ xl).mpr (pair_domain img hit).2

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
