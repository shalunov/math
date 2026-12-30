import IU13BMountNearDuoSheetReaderHullBuild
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

include ex
theorem Execution.tape :
    M.mem p (M.app W d) ∧ M.mem p (M.app V μ) ∧ M.mem Tree (M.app V μ) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have m := level.cut
  have small : M.mem p (M.app W d) := by
    obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)]
    have nat := Rule5.rank_omega_mem m.strong lev
    have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
    exact Rule5.rank_map_mem m.strong lev nat ((lev.trans m.strong.1.1 (at_top _ _)) _ nat _ tw) ex.read.1
  exact ⟨small,m.rank _ small,level.kit.stock.tree⟩

include it
theorem Execution.collapse (params : List M.obj) :
    ∃ Y I R₀ X A₀ B f π, M.Map L M.omega Y ∧ MarkOdd M Clock I ∧ Meter p₀ U R₀ ∧
      Reduced M L T A F Y R₀ I X A₀ B f π ∧
      M.mem Tree A₀ ∧ M.mem p A₀ ∧ M.mem I A₀ ∧
      M.app π (M.app f Tree) = Tree ∧ M.app π (M.app f p) = p ∧
      ∀ x ∈ params, M.mem x A₀ := by
  obtain ⟨I,odd⟩ := odd_indices ex.ok it.net.clk
  obtain ⟨R₀,mt⟩ := ex.meter
  obtain ⟨D₀,rm⟩ := mt.1
  obtain ⟨Y,lm⟩ := it.net.carriers
  have drop := (Execution.immediate_drop ex it mt odd).exact it.grove it.full rm
  obtain ⟨X,A₀,B,f,c,room⟩ := counted ex.ok (L :: A :: F :: Y :: R₀ :: Tree :: p :: I :: params)
  simp only [List.forall_mem_cons] at room
  obtain ⟨la,aa,fa,ya,ra,ta,pa,ia,kept⟩ := room
  have start : M.mem p (M.app L M.empty) := it.base.symm ▸ ex.tape.2.1
  obtain ⟨π,pack⟩ := c.reduce it.full lm rm drop it.root la aa fa ya ra pa start
  exact ⟨_,_,_,_,_,_,_,_,lm,odd,mt,pack,ta,pa,ia,
    pack.undo _ ta (by rw [it.base]; exact ex.tape.2.2),pack.undo _ pa start,kept⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

