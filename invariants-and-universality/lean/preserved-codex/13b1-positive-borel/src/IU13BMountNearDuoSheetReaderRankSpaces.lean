import IU13BMountNearDuoSheetReaderMatchedTests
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

variable (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
variable (el : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
variable (qx : M.mem Q (M.app V μ)) (nw : M.mem n M.omega) (src : codes M n Q U)

include cf wm lev
theorem limit_power (a : M.mem X (M.app V μ)) :
    M.mem (M.power X) (M.app V μ) := by
  obtain ⟨i,im,s⟩ := (lev.2 _ (at_top _ _) _).mp a
  have k := regular_limit cf wm i im
  refine (lev.2 _ (at_top _ _) _).mpr ⟨_,k,fun y hy => ?_⟩
  exact (lev.2 _ (below_top k) _).mpr
    ⟨i,at_top _ _,fun _ t => s _ ((M.laws.power_spec _ _).mp hy _ t)⟩

theorem limit_graph (ax : M.mem X (M.app V μ)) (ay : M.mem Y (M.app V μ))
    (g : ∀ t, M.mem t G → ∃ x y, M.mem x X ∧ M.mem y Y ∧ t = M.ordered x y) :
    M.mem G (M.app V μ) := by
  obtain ⟨a,am,r⟩ := Lift.rank_rows cf.1.1 (regular_limit cf wm) lev ax ay
  exact lev.sub_top cf.1.1 (below_top am) _ (r G g)

include el ty qx nw src in
theorem shifted_space (dst : Cut.LocalStock M Y) :
    M.mem U (M.app V μ) ∧ codes M n (M.app j Q) (M.app j U) := by
  have tx := lev.trans cf.1.1 (at_top _ _)
  have wx := lev.ordinals cf.1.1 (at_top _ _) _ wm
  have nx := tx _ wx _ nw
  have ux := Lift.rank_tuples cf.1.1 (regular_limit cf wm) lev nx qx src
  have eq := elementary_full_function_space el tx ty nx qx ux src
  rw [(RankSets.actual_selected_omega_fixed el tx ty wx).2 _ nw] at eq
  refine ⟨ux,fun s => ⟨fun m => (eq _ (ty _ (el.1.2 _ ux).1 _ m)).mp m,?_⟩⟩
  intro m
  exact (eq _ (dst.assignment (el.1.2 _ qx).1 nw m)).mpr m
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

