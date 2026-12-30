import IU13BMountNearDuoSheetReaderEnterRows
import RelayCopyElementaryTransferNative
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
theorem join_cut (m₀ : AtCut e₁ d u R (M.app V μ) X f)
    (cm : M.Cofinality μ μ) (lev : levels M μ V) (dm : M.mem δ μ)
    (di : M.mem d i) (oi : M.Ordinal i)
    (step : Elementary M X P g) (tp : M.isTrans P)
    (fix : ∀ a, M.mem a i → M.app g a = a) :
    ∃ h, AtCut e₁ d u R (M.app V μ) P h ∧
      ∀ b, M.mem b (M.app V μ) → M.app h b = M.app g (M.app f b) := by
  obtain ⟨h,m,r⟩ := internal_map_compose m₀.arrow.1 step.1
  have el := Loom.actual_coded_composite_elementary m₀.arrow step m r
  have dd := m₀.below
  have fixed (x) (xd : M.mem x d) : M.app h x = x := by
    have vx := a₁.stages.ordinals a₁.inc.1.1 (below_top dd) _ xd
    rw [r _ (m₀.rank _ vx),m₀.fixed _ vx,fix _ (oi.1 _ di _ xd)]
  have same : ∀ x, M.mem x (M.app W d) → M.app h x = x := by
    have dt := cm.1.1.1 _ dm _ dd
    intro x xd
    rw [←lev.agree a₁.stages cm.1.1 (below_top dm) (below_top dd)] at xd
    exact el.fix_level lev cm.1.1 ⟨m₀.strong.1,.inr m₀.strong.2.1⟩ (below_top dt) tp fixed xd
  exact ⟨h,⟨el,m₀.source,tp,dd,m₀.strong,m₀.rank,same,m₀.rx,m₀.ux,m₀.types,m₀.dom,
    m₀.arity,m₀.pay,m₀.high,m₀.cap,m₀.subtype⟩,r⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
