import IU13BMountNearDuoSheetReaderDownBoolean
import IU13BMountNearDuoSheetReaderDownLayers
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

include core rise tx in
theorem trans_down (dY : M.mem D Y) (h : M.isTrans (M.app σ D)) : M.isTrans D :=
  (transport_local (trans_code 0) rise core.trans tx 0 (fun _ => D) dY (fun _ _ => dY)).mpr h

include core rise tx ky ry fy hy in
theorem normal_down (c : OrderProjection M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H)) :
    OrderProjection M κ ρ F H := by
  let v := fun i : Nat => if i = 4 then κ else if i = 5 then ρ else F
  have mem i (_ : i < 7) : M.mem (v i) Y := by unfold v; split_ifs <;> assumption
  have q : NormalAt M Y κ ρ F H ↔
      NormalAt M X (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H) :=
    elementary_transfer_parameters rise (normal_adm M) 7 v hy mem
  apply (normal_iff core ky ry fy hy (trans_down core rise tx ky c.small)
    (trans_down core rise tx ry c.big)).mp
  exact q.mpr ((normal_iff (core.up rise tx) (rise.1.2 _ ky).1 (rise.1.2 _ ry).1
    (rise.1.2 _ fy).1 (rise.1.2 _ hy).1 c.small c.big).mpr c)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


