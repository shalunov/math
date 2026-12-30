import IU13BMountNearDuoSheetReaderCollapsePlay
import IU13BMountNearDuoSheetReaderSupportedRetreat
import IU13BMountNearDuoSheetReaderCertifiedCopy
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

def CertifiedReplies (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G A C N A₂ f₂ Z₁ Z₂ : M.obj) :=
  ∀ n, M.mem n M.omega → ∃ S B : Snapshot M, ∃ P F₀ H g v ξ π,
    Selected p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G n S B P F₀ H g v ξ π ∧
    let i := M.app Clock (M.succ n)
    let u := M.succ i
    let j := M.app Clock (M.succ (M.succ n))
    let a := M.succ (M.app Clock S.turn.l)
    M.mem S.i A₂ ∧ M.mem v A₂ ∧ M.mem ξ A₂ ∧
    CertifiedCopy M δ A C N A₂ f₂ Z₁ Z₂ i u j g S.i ξ ∧
    (S.turn.k ≠ M.empty → ∃ τ, CertifiedCopy M δ A C N A₂ f₂ Z₁ Z₂ a i u π τ S.i)

include ex it cp res j₀ sg in
theorem Comparison.certified_play
    (rank : CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) (params : List M.obj) :
    ∃ B₁ X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂,
      CollapsedPlay p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂ ∧
      CertifiedReplies p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G A C N A₂ f₂ Z₁ Z₂ ∧
      ∀ x ∈ params, M.mem x A₂ := by
  obtain ⟨_,_,hist⟩ := res.record ex.data.seed.room.cut.stock.trans j₀
  obtain ⟨D₁,D₂,Picker,selector,file,bank⟩ := support_bank ex.ok a₁.inc.1.1 L A
  obtain ⟨B₁,X₂,A₂,B₂,f₂,Ξ₂,Z₁,Z₂,pack,all⟩ :=
    Comparison.collapsed_play ex it cp res j₀ rank (selector :: D₂ :: M.app W δ :: params)
  simp only [List.forall_mem_cons] at all
  obtain ⟨sa,high,low,extra⟩ := all
  refine ⟨_,_,_,_,_,_,_,_,pack,?_,extra⟩
  intro n nw
  obtain ⟨S,B,P,F₀,H,g,v,ξ,π,s,top,prev⟩ := SupportedRun.selected sg nw
  obtain ⟨ia,va,xa,_⟩ := pack.copies _ nw _ _ _ _ _ _ _ _ _ s
  have iw := (it.net.clk.1.2 _ (M.laws.infinity.1.2 _ nw)).1
  have uw := M.laws.infinity.1.2 _ iw
  obtain ⟨_,_,c⟩ := s.2.2.2.1
  have crown := (Execution.crown ex it n nw).at_key s.1 s.2.1
  have odd := crown.2
  rw [(c.row (ex.fit nw s.1)).chart] at odd
  refine ⟨_,_,_,_,_,_,_,_,_,s,ia,va,xa,Launched.certified_copy ex it pack.fall cp.roots
    hist.book pack.hull pack.levels pack.uniform pack.original file high low bank sa
    uw odd (Selected.advance ex it s nw) (Selected.supported_advance ex it s nw top) xa,?_⟩
  intro pos
  obtain ⟨τ,edge,cert⟩ := Selected.supported_retreat ex it s nw pos (prev pos)
  exact ⟨τ,Launched.certified_copy ex it pack.fall cp.roots hist.book pack.hull pack.levels
    pack.uniform pack.original file high low bank sa iw crown.1 edge cert ia⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
