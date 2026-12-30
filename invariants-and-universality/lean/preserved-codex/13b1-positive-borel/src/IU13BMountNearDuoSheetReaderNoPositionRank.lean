import IU13BMountNearDuoSheetReaderRecallCode
import IU13BMountNearDuoSheetReaderCutDescent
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

variable {A₀ F₀ R₀ : M.obj}


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable (res : Reserve p₀ Q S₀ H ζ₀ ζ₁ g₀ N)
variable (j₀ : M.mem (provision M Q H ζ₁ N) (M.app V μ))

variable (sg : SupportedRun p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G)

include ex it cp res j₀ sg in
theorem Comparison.no_position_rank :
    ¬ CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q := by
  intro rank
  obtain ⟨_,_,hist⟩ := res.record ex.data.seed.room.cut.stock.trans j₀
  obtain ⟨B₁,X₂,A₂,B₂,f₂,Ξ₂,Z₁,Z₂,pack,ready,params⟩ :=
    Comparison.ready_play ex it cp res j₀ sg rank [τ₀]
  have ta := params τ₀ (List.mem_singleton_self _)
  let P := Front p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂
  have code : CodeWith M (fun s => P (s 0)) := by
    apply (state_front_code ex.ok p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ 0).congr
    exact fun _ => state_front_iff ex it cp.roots pack.hull pack.levels
  obtain ⟨X',start⟩ := SecondHull.first_front ex it cp.roots pack.hull pack.levels ta
  have tx : M.isTrans X' := by
    obtain ⟨_,_,_,p,_⟩ := start
    exact p.1.stock.trans
  exact defeats_foundation (R := P) code tx start fun _ front =>
    Front.descend ex it cp.roots hist.book pack.hull pack.levels pack.original pack.widths ready front

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


