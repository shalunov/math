import IU13BMountNearDuoSheetReaderGroundTags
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
theorem image_tags (wood : Woodin M δ) (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (m₀ : AtCut e₁ τ w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (sub : M.sub (M.app W δ) Z)
    (kw : M.mem k M.omega) (pr : ProgramAt a₁ (M.succ k) c Require) :
    Tags M P (M.app f E₀) (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity)
      (M.app f e₁.payload) (M.app f δ) (M.succ (M.succ k))
      (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (operand a₁ (M.succ k)) c := by
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have kd := small_operand stable m₀.below m₀.strong sw
  have cd : M.mem c (M.app W τ) := by
    obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)]
    exact lev.trans m₀.strong.1.1 (at_top _ _) _ (parse_raw_rank m₀.strong lev a₁.sy) _ pr.1.1
  have zw := M.laws.infinity.1.1
  have lw := (a₁.addr.enc.2 _ zw).1
  have rw₁ := (a₁.addr.enc.2 _ (M.laws.infinity.1.2 _ zw)).1
  have up := lift_tags m₀.arrow m₀.source m₀.target stock.data.d20 m₀.dom m₀.arity
    m₀.pay stock.dx (m₀.nat dw).1 (m₀.nat lw).1 (m₀.nat rw₁).1 (m₀.rank _ kd) (m₀.rank _ cd)
    (ground_tags wood stable rank m₀.source sub kw pr)
  rw [(m₀.nat dw).2,(m₀.nat lw).2,(m₀.nat rw₁).2,m₀.fixed _ kd,m₀.fixed _ cd] at up
  exact up
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
