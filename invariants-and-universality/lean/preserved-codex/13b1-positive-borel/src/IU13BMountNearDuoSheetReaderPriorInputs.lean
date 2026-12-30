import IU13BMountNearDuoSheetReaderPriorScore
import IU13BMountNearDuoSheetReaderConsistent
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

theorem prior_inputs (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z)

    (now : ImageTurn p₀ I₀ E₀ f h₀ r₁) :
    M.app (M.app h p₀.book.Inputs) (M.app g h₀) = M.app (M.app f p₀.book.Inputs) h₀ := by
  have down := (composite_read m₀ m₁ comp step o.d18 rows.inputs o.d17
    p₀.scheme.mount.inputs now.hist).2
  have xm := now.legal.2.2.2.2.2.2.1
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx,(m₀.nat (q := M.two) tw).2]
  rw [bit] at xm
  have small : M.mem (M.app (M.app f p₀.book.Inputs) h₀) (M.app W d) := by
    obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)]
    have tr := lev.trans m₀.strong.1.1 (at_top _ _)
    have nat := Rule5.rank_omega_mem m₀.strong lev
    exact Rule5.rank_map_mem m₀.strong lev (tr _ nat _ now.legal.1) (tr _ nat _ tw) xm
  have rwg := comp _ (m₀.rank _ small)
  rw [m₀.fixed _ small,m₁.fixed _ small] at rwg
  exact down.trans rwg.symm

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
