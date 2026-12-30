import IU13BMountNearDuoSheetReaderNativeRow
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
theorem old_block (cmp : OddComparison e₁ νH k X s t u d x τ w g h)
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree) :
    ∀ i, M.mem i (M.succ k) → M.mem (M.app h i) (M.app Tower νL) := by
  have tr := a₁.lev.trans a₁.ord (below_top (below_le a₁.ord a₁.anchor (at_top _ _)))
  have vx := (Current.fields tr (tr _ tree _ node)).2
  intro i ik
  rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ ik) with rfl|⟨j,_,rfl⟩
  · rw [map_at cmp.lowerMap cmp.lowerTuple.1]
    exact tree
  have jk := below_le (ord_mem M.omega_ord kw) ik (at_top _ _)
  rw [map_at cmp.lowerMap (cmp.lowerTuple.2.1 _ _ jk (vm.2 _ jk).2)]
  exact tr _ vx _ (vm.2 _ jk).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
