import IU13BMountNearDuoSheetReaderSelected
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
def request (p₀ : Policy e₁ Clock νH) (I₀ E₀ U : M.obj) :=
  cache p₀ I₀ E₀ (M.ordered Tower (M.ordered a₁.sats (M.ordered e₁.lang
    (M.ordered (M.power a₁.codes) (M.ordered Tree (M.ordered νL U))))))

structure Resources (p₀ : Policy e₁ Clock νH) (I₀ E₀ Z : M.obj) : Prop where
  stock : Cut.LocalStock M Z
  data : Data p₀ I₀ E₀ Z
  dx : M.mem δ Z
  rz : M.mem Tower Z
  sz : M.mem a₁.sats Z
  lz : M.mem e₁.lang Z
  power : M.mem (M.power a₁.codes) Z
  tree : M.mem Tree Z
  low : M.mem νL Z

theorem resources (cf : M.Cofinality μ μ) (lev : levels M μ V)
    (dt : M.mem δ θ) (tm : M.mem θ μ)
    (full : M.mem (request p₀ I₀ E₀ U) (M.app V μ)) :
    Resources p₀ I₀ E₀ (M.app V μ) ∧ M.mem U (M.app V μ) := by
  have tx := lev.trans cf.1.1 (at_top _ _)
  obtain ⟨o,q⟩ := packed tx full
  obtain ⟨_,q⟩ := ordered_parts tx q
  obtain ⟨dx,q⟩ := ordered_parts tx q
  obtain ⟨_,q⟩ := ordered_parts tx q
  obtain ⟨rz,q⟩ := ordered_parts tx q
  obtain ⟨sz,q⟩ := ordered_parts tx q
  obtain ⟨lz,q⟩ := ordered_parts tx q
  obtain ⟨power,q⟩ := ordered_parts tx q
  obtain ⟨tree,q⟩ := ordered_parts tx q
  obtain ⟨low,extra⟩ := ordered_parts tx q
  have wm := cf.1.1.1 _ (cf.1.1.1 _ tm _ dt) _ a₁.inc.2.1
  exact ⟨⟨packet_stock cf lev wm,o,dx,rz,sz,lz,power,tree,low⟩,extra⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
