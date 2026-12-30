import IU13BMountNearDuoSheetReaderGroundRegistered
import IU13BMountNearDuoSheetReaderClosedOffersAt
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
theorem registered_offers_at (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ)
    (path : Returns e₁ τ w R (M.app V μ) P f L) (stock : Supplies p₀ I₀ E₀ (M.app V μ))
    (gx : M.mem Γ (M.app V μ)) (hh : M.mem (M.succ νH) (M.app V μ))
    (high : M.mem Table (M.app V μ)) (cat : M.mem Catalog (M.app V μ))
    (tu : M.mem (triple M νL) (M.app V μ)) :
    RegisteredOffers M P M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Catalog) (M.app f Tree) k
      (M.app f νH) (M.succ (M.app f νH)) (M.app f νL) (triple M (M.app f νL))
      (M.succ k) (M.succ (M.succ k)) δ (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain)
      (M.app f e₁.atoms.arity) (M.app f Γ) (M.app f a₁.codes) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) := by
  have m₀ := path.step
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  have hu := m₀.source _ hh _ (at_top _ _)
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have kd := fixed_key stable m₀.below m₀.strong sw
  obtain ⟨pd,bd⟩ := full.1.small m₀.below m₀.strong
  have up := lift_registered_offers m₀.arrow m₀.source m₀.target stock.data.d0 stock.data.d2
    stock.rz stock.sz stock.lz m₀.pay high cat stock.tree (m₀.nat kw).1 hu hh stock.low tu
    (m₀.nat sw).1 (m₀.nat dw).1 stock.dx m₀.types m₀.dom m₀.arity gx path.codes
    (m₀.rank _ pd) (m₀.rank _ bd) (m₀.rank _ kd)
    (ground_registered_offers names wood stable cf dt p₀.guard.bound p₀.guard.above gap kw full tbl o v dm)
  rw [(m₀.nat M.laws.infinity.1.1).2,m₀.fixed _ om,(m₀.nat kw).2,
    next_image m₀.arrow m₀.source m₀.target hh,triple_image m₀.arrow m₀.source m₀.target tu,
    (m₀.nat sw).2,(m₀.nat dw).2,path.still,m₀.fixed _ pd,m₀.fixed _ bd,m₀.fixed _ kd] at up
  exact up
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

