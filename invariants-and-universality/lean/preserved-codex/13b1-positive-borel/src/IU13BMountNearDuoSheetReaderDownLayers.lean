import IU13BMountNearDuoSheetReaderRankTables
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
variable {κ : M.obj}
variable (core : FiniteCore M Y) (rise : Elementary M Y X σ) (tx : M.isTrans X)
variable (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y)
variable (hy : M.mem H Y) (bookY : M.mem K Y) (dy : M.mem D Y)

include core rise tx ky ry fy bookY in
theorem layers_down (src : Cylinders M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ K)) :
    Cylinders M κ ρ F K := by
  let a := fun i : Nat => if i = 12 then κ else if i = 13 then ρ else if i = 14 then F else K
  have mem i (_ : i < 16) : M.mem (a i) Y := by
    unfold a
    split_ifs <;> assumption
  have q : LayerAt M Y M.omega κ ρ F K ↔
      LayerAt M X (M.app σ M.omega) (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ K) :=
    elementary_transfer_parameters rise (layer_adm M) 16 a core.nat mem
  rw [image_omega rise core.trans tx core.nat] at q
  apply (layer_iff core ky ry fy bookY).mp
  exact q.mpr ((layer_iff (core.up rise tx) (rise.1.2 _ ky).1 (rise.1.2 _ ry).1
    (rise.1.2 _ fy).1 (rise.1.2 _ bookY).1).mpr src)

include core rise tx ky ry bookY in
theorem complete_down (src : StageComplete M X (M.app σ κ) (M.app σ ρ) (M.app σ K)) :
    StageComplete M Y κ ρ K := by
  let a := fun i : Nat => if i = 6 then κ else if i = 7 then ρ else K
  have mem i (_ : i < 9) : M.mem (a i) Y := by
    unfold a
    split_ifs <;> assumption
  have q : CompleteIn M Y κ ρ K M.omega ↔
      CompleteIn M X (M.app σ κ) (M.app σ ρ) (M.app σ K) (M.app σ M.omega) :=
    elementary_transfer_parameters rise (complete_adm M) 9 a core.nat mem
  rw [image_omega rise core.trans tx core.nat] at q
  exact (complete_iff core ky ry bookY).mp (q.mpr
    ((complete_iff (core.up rise tx) (rise.1.2 _ ky).1 (rise.1.2 _ ry).1 (rise.1.2 _ bookY).1).mpr src))

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


