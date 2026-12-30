import IU13BMountNearDuoSheetReaderScoredGrade
import IU13BMountNearDuoSheetReaderReservedStrategy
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

structure RegularFall (M : ZFCModel.{0}) (δ L T A C ζ N B : M.obj) : Prop where
  continuous : ContinuousFall M L T A B
  origin : M.Cofinality (M.app B M.empty) (M.app B M.empty)
  grades : ∀ i, M.mem i M.omega → Grade M (M.app L i) M.omega δ (M.app B i)
  higher : ∀ i, M.mem i M.omega → M.mem (M.app B i) (M.app (M.app C i) ζ)
  history : ∀ i, M.mem i M.omega →
    History M (M.app L i) (M.app (M.app C i) ζ) (M.app (M.app C i) N)

theorem RegularFall.cut (rf : RegularFall M δ L T A C ζ₁ N B₁) (iw : M.mem i M.omega) :
    ∃ P, RegularCut M (M.app L i) (M.app B₁ i) (M.app (M.app C i) N) P := by
  have h := rf.history i iw
  obtain ⟨P,atP⟩ := h.exists_at (below_top (rf.higher _ iw))
  exact ⟨P,(rf.grades _ iw).regular h (rf.higher _ iw) atP⟩

include ex it cp res j₀ in
theorem Comparison.regular_fall
    (rank : CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) :
    ∃ B₁, RegularFall M δ L T A C ζ₁ N B₁ := by
  obtain ⟨qz,sx,hist⟩ := res.record ex.data.seed.room.cut.stock.trans j₀
  obtain ⟨D₀,E,r₀,B₁,tbl,map,tall,s⟩ :=
    Comparison.scored_high ex it cp res.frame qz res.scale hist.height rank
  refine ⟨B₁,Scored.descending ex it cp tbl s,Scored.regular_origin ex it cp tbl s tall,
    fun _ iw => Scored.grade ex it cp tbl s tall map iw,
    fun _ iw => (Scored.value_at ex it cp tbl s iw).1,?_⟩
  intro i iw
  have st := cp.roots.stage _ iw
  exact hist.shift st.1 st.2.1 sx

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


