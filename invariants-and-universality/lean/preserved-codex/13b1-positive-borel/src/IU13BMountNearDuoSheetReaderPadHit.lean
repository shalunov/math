import IU13BMountNearDuoSheetReaderPadShift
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

theorem Guarded.program_hit (wood : Woodin M δ) (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i) :
    ∃ c, ProgramAt a₁ (M.succ r₁.k) c Require ∧ Hit e₁ r₁.k r₁.u i c := by
  have m := now.stage.cut
  have k := now.stage.kit
  have sub := m.source _ k.rank
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
  have fixed := now.stage.returns.covered
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)] at fixed
  have ia := native_rank_inaccessible_true m.strong lev fixed
  obtain ⟨c,pr⟩ := program a₁ require_code (M.laws.infinity.1.2 _ now.move.legal.2.1)
  have bd : M.mem i (M.app f δ) := by rw [now.stage.fix]; exact now.book.below
  exact ⟨c,pr,hit wood stable rank m k.stock sub now.move now.book bd now.older ia pr⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
