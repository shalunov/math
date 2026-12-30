import IU13BMountNearDuoSheetReaderRankBound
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

open IU13B1.Neeman.Derived

theorem stage_height (plane : BoundedPlane M δ W X d ρ E F H T B P G g)
    (c : RankChain M δ D R) (rx : M.mem R X)
    (sub : M.sub R (M.app W δ)) (ords : M.sub δ R) :
    M.app g δ = δ ∧ M.sub (M.app g R) (M.app W δ) := by
  have inc := plane.inc
  have lev := plane.lev
  have into := plane.plane.loc.trans _ rx
  have small : M.sub (M.app g R) (M.app W δ) := by
    intro y hy
    obtain ⟨f,b,A,C,fx,br,_,ak,fm,ac,bc,eq,low⟩ :=
      plane.plane.from_fixed rx (plane.constants.values _ rx) hy
    obtain ⟨L,lr,tr,kl,bound⟩ := c.bound inc plane.below ak fm low
    have image := plane.local_rank (into _ lr) (sub _ lr) tr kl
    rw [←eq]
    exact lev.trans inc.1.1 (at_top _ _) _ image _
      (plane.plane.into_fixed plane.omega (plane.constants.values _ (into _ lr))
        ⟨fx,br,A,C,⟨ak,LevyGraph.of_map fm⟩,ac,bc⟩ fm bound)
  have tx := plane.plane.loc.trans
  have tp := plane.plane.trans
  have contained := (plane.arrow.sub_iff tx tp plane.dx rx).mpr ords
  have ord := image_ordinal plane.arrow tx tp plane.dx inc.1.1
  refine ⟨M.laws.ext _ _ fun y => ?_,small⟩
  exact ⟨fun hy => Rule5.ordinal_in_actual_rank inc.1.1 lev (at_top _ _)
    (ord_mem ord hy) (small _ (contained _ hy)),
    plane.arrow.ordinal_sub_image tx tp plane.dx inc.1.1 y⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
