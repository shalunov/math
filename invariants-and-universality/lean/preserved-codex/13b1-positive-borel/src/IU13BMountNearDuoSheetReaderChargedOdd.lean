import IU13BMountNearDuoSheetReaderHit
import IU13BMountNearDuoImage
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
theorem charged_odd (stable : Stable a₁)
    (m₀ : AtCut e₁ τ w R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (gx : M.mem Γ Z) (under : Under a₁ τ)
    (hh : M.mem (M.succ νH) Z) (tbl : M.mem Table Z)
    (pr : ProgramAt a₁ (M.succ k) c Require)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (tree : M.mem Tree (M.app Tower νL))
    (mt : M.atPair a₁.marks (M.ordered s t) m)
    (cat : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g)) :
    Charged e₁ f Table Γ νH k s t c := by
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  have raw := raw_small a₁ m₀.below m₀.strong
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
  have hu := m₀.source _ hh _ (at_top _ _)
  have pair := (under _ _ mt).1
  have up := lift_governs m₀.arrow m₀.source m₀.target stock.data.d0 stock.data.d2
    stock.rz stock.sz stock.lz m₀.pay tbl stock.tree (m₀.nat kw).1 hu hh
    (m₀.nat sw).1 (m₀.nat dw).1 stock.dx m₀.types m₀.dom m₀.arity
    (m₀.rank _ raw) gx (m₀.rank _ pair) (m₀.nat lw).1 (m₀.nat rw₁).1
    (m₀.rank _ kd) (m₀.rank _ cd)
    (Duo.original pr p₀.guard.bound p₀.guard.above gap kw tree
      (a₁.stages.mono a₁.inc.1.1 (at_top _ _) m₀.below _ kd) cat)
  rw [(m₀.nat zw).2,m₀.fixed _ om,(m₀.nat kw).2,next_image m₀.arrow m₀.source m₀.target hh,
    (m₀.nat sw).2,(m₀.nat dw).2,m₀.fixed _ raw,m₀.fixed _ pair,(m₀.nat lw).2,
    (m₀.nat rw₁).2,m₀.fixed _ kd,m₀.fixed _ cd] at up
  exact up
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
