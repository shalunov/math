import IU13BMountNearDuoSheetReaderBackChecks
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
variable {root mark : M.obj}

theorem permits_in_odd (m₀ : AtCut e₁ τ w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (gx : M.mem Γ Z) (under : Under a₁ τ)
    (prov : M.mem (provisions e₁ Catalog (M.ordered νH (M.ordered (triple M νL) U))) Z)
    (wood : Woodin M δ) (seven : RuleSeven e₁)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g)) :
    M.mem U Z ∧ M.mem νH Z ∧ Branch.OnImage e₁ f Catalog Γ νH k s t root mark := by
  have tr := m₀.source
  obtain ⟨b₀,r₀⟩ := ordered_parts tr prov
  obtain ⟨hu,b₁⟩ := ordered_parts tr b₀
  obtain ⟨tu,zu⟩ := ordered_parts tr b₁
  obtain ⟨cx,r₁⟩ := ordered_parts tr r₀
  obtain ⟨hi,r₂⟩ := ordered_parts tr r₁
  obtain ⟨cap,r₃⟩ := ordered_parts tr r₂
  obtain ⟨exc,r₄⟩ := ordered_parts tr r₃
  obtain ⟨mx,r₅⟩ := ordered_parts tr r₄
  obtain ⟨ix,r₆⟩ := ordered_parts tr r₅
  obtain ⟨ina,st⟩ := ordered_parts tr r₆
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  obtain ⟨_,rr⟩ := under _ _ rt
  obtain ⟨pair,mr⟩ := under _ _ mt
  have raw := raw_small a₁ m₀.below m₀.strong
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have up := lift_permits m₀.arrow tr m₀.target stock.data.d0 stock.data.d2
    stock.rz stock.sz stock.lz m₀.pay cx stock.tree (m₀.nat kw).1 stock.low tu
    (m₀.nat sw).1 (m₀.nat dw).1 stock.dx m₀.types m₀.dom m₀.arity hi cap exc mx ix ina st
    (m₀.rank _ rr) (m₀.rank _ mr) hu (m₀.rank _ raw) gx (m₀.rank _ pair)
    (ground_permits wood seven gap ht tree empty kw sm tm rt mt cat)
  rw [(m₀.nat M.laws.infinity.1.1).2,m₀.fixed _ om,(m₀.nat kw).2,
    triple_image m₀.arrow tr m₀.target tu,(m₀.nat sw).2,(m₀.nat dw).2,
    m₀.fixed _ rr,m₀.fixed _ mr,m₀.fixed _ raw,m₀.fixed _ pair] at up
  exact ⟨zu,hu,up⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
