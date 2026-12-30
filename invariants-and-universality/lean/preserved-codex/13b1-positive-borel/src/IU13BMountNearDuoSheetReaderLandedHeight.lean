import IU13BMountNearDuoSheetReaderStageHeight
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
theorem landed_height (m : AtCut e₁ d u R Z X f) (dx : M.mem δ Z)
    (wx : M.mem W Z) (rank : M.mem (M.app W δ) Z)
    (fix : M.app f δ = δ) (sub : M.sub (M.app f (M.app W δ)) (M.app W δ))
    (rest : M.sub K (M.app W δ))
    (oi : M.mem M.omega ρ) (id : M.mem i δ) (rd : M.mem ρ δ)
    (land : Landed M X P C Y j i ρ K l t L N g) :
    M.app g δ = δ ∧ M.sub (M.app g (M.app f (M.app W δ))) (M.app W δ) := by
  obtain ⟨_,_,_,_,E,F,H,S,T,B,G,ek,_,_,_,_,_,_,_,plane,constants⟩ := land.records
  have x := (m.arrow.1.2 _ dx).1
  have c := lift_rankchain m.arrow m.source m.target dx wx rank (rank_chain a₁.inc a₁.stages)
  have ords := (m.arrow.sub_iff m.source m.target dx rank).mpr
    (a₁.stages.ordinals a₁.inc.1.1 (at_top _ _))
  rw [fix] at x c ords
  have b : Derived.BoundedPlane M δ W X i ρ E F H T B N G g :=
    ⟨a₁.inc,a₁.stages,plane,land.arrow,constants,oi,id,rd,rest _ ek,x⟩
  exact stage_height b c (m.arrow.1.2 _ rank).1 sub ords

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
