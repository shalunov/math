import IU13BMountNearDuoSheetReaderSourcePad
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
theorem initial_agree
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (reg : Inaccessible M ρ) (tr : M.mem τ ρ) :
    AgreeOn M (M.app V μ) P' τ τ := by
  obtain ⟨W',j₀,E',F',H',K',l',r',T',R',G',lev,_,_,_,ext⟩ := stage.held.tables
  have cut := ext.source.cut
  have ra := ext.source.below
  obtain ⟨J,q⟩ := lev.restrict cut.1.1 ra
  have eq := lev.agree q cut.1.1 (below_top ra) (at_top _ _)
  have small := q.ordinals reg.1.1 (at_top _ _) _ tr
  intro x sq
  have xr := Large.Lift.has_tables reg.1.1 (regular_limit reg.2.2.1 reg.2.1) q small small x sq
  rw [←eq] at xr
  exact ⟨fun _ => ext.covered _ xr,
    fun _ => ext.inside _ (lev.mono cut.1.1 (at_top _ _) ra _ xr)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
