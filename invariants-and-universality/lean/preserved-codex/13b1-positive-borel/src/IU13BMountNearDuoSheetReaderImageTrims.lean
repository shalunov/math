import IU13BMountNearDuoSheetReaderLiftTrims
import IU13BMountNearDuoSheetReaderGroundTrims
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
theorem image_trims (wood : Woodin M δ) (kw : M.mem k M.omega)
    (m₀ : AtCut e₁ τ w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (hx : M.mem νH Z) :
    Trims M P M.empty M.omega (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain)
      (M.app f e₁.atoms.arity) (M.app f e₁.payload) (M.app f e₁.lang) (M.app f Tower)
      (M.app f a₁.sats) (M.app f Tree) k (M.succ k) (M.succ (M.succ k)) (M.app f νH)
      a₁.F (M.app f δ) := by
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  have raw := raw_small a₁ m₀.below m₀.strong
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have up := lift_trims m₀.arrow m₀.source m₀.target stock.data.d0 stock.data.d2 m₀.types
    m₀.dom m₀.arity m₀.pay stock.lz stock.rz stock.sz stock.tree (m₀.nat kw).1
    (m₀.nat sw).1 (m₀.nat dw).1 hx (m₀.rank _ raw) stock.dx
    (ground_trims wood kw m₀.source m₀.pay)
  rw [(m₀.nat M.laws.infinity.1.1).2,m₀.fixed _ om,(m₀.nat kw).2,
    (m₀.nat sw).2,(m₀.nat dw).2,m₀.fixed _ raw] at up
  exact up
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
