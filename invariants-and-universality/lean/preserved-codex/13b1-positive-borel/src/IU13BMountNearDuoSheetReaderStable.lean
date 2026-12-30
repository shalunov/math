import IU13BMountNearDuoSheetReaderToken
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
variable {r₂ : Loom.GStarRound M}

theorem stable_reply (m : AtCut e₁ d r₁.u R Z P f)
    (turn : Turn p₀ h₀ r₁) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (nonzero : r₁.k ≠ M.empty) (entry : M.atPair (M.app p₀.book.Tape h₀) r₁.l (Loom.packet r₂))
    (cmp : OddComparison e₁ νH r₂.k X r₂.s r₂.t r₂.u i x τ r₂.w g h) :
    M.mem τ d ∧ M.mem r₂.w (M.app W d) ∧ M.app f r₂.w = r₂.w ∧
    M.app f r₂.k = r₂.k ∧ M.app f r₂.t = r₂.t := by
  obtain ⟨_,pred,lt,_⟩ := read_nonroot turn nonzero entry
  have td := domain_lt cmp.dom ud lt
  have wr := reply_low cmp m.strong m.below td
  refine ⟨td,wr,m.fixed _ wr,(m.nat pred.1).2,m.fixed _ ?_⟩
  obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)]
  have nat := Rule5.rank_omega_mem m.strong lev
  exact Rule5.rank_map_mem m.strong lev ((lev.trans m.strong.1.1 (at_top _ _)) _ nat _ pred.1)
    nat pred.2.2.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
