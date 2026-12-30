import IU13BMountNearDuoSheetReaderContinuousFall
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

include it cp in
theorem Comparison.path
    (live : ¬ CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) :
    ∃ P C₀ V₀, Current.Walk M (M.app f Λ) T (M.app f Ψ) (M.app f Δ)
      Q (M.app Ξ M.empty) P C₀ V₀ := by
  have c := cp.localCopy
  have root := c.origin
  rw [cp.cols.head] at root
  obtain ⟨_,s⟩ := actual_copy_stock_from_no_position_rank c.tree c.roster c.rank root it.full.trans live
  obtain ⟨P,C₀,V₀,m,start,legal,cm,chart,first,sq⟩ :=
    actual_elementary_copy_path_on_stock c.tree c.roster c.rank it.full.trans root s
  exact ⟨_,_,_,c.tree,m,start,legal,cm,chart,first,sq⟩

include ex it cp in
theorem Comparison.recognized {Pay : M.obj → M.obj → Prop}
    (typed : Current.Shaped M Γ Tree) (game : Current.Contest M Clock Γ Tree Pay)
    (rl : M.mem z (M.power M.omega)) (rr : M.mem r (M.power M.omega))
    (live : ¬ CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) :
    Current.Hit M Clock Γ Tree z r ∧ Pay z r := by
  obtain ⟨_,_,_,walk⟩ := Comparison.path it cp live
  have c := cp.localCopy
  have sh := typed
  rw [←c.exactTree] at sh
  obtain ⟨_,ch⟩ := walk.collect c.carried cp.cutoff c.descent sh
  rw [c.exactTree,c.exactTape] at ch
  obtain ⟨t,v,through⟩ := ch.through game ex.read.1
  exact ⟨⟨p,t,v,ex.read,through⟩,ch.won game ex.read rl rr⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
