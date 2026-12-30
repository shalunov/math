import IU13BMountNearDuoSheetReaderOddGrow
import IU13BMountNearDuoSheetReaderOddPrior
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

variable (book : OddBook M Clock U I W' R₀)
variable (odd : MarkOdd M Clock I)

variable (start : Current.At M Tree M.empty M.empty M.empty)

include ex it book odd start
theorem Selected.step_rows (nw : M.mem n M.omega)
    (s : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π)
    (pos : Aₛ.turn.k ≠ M.empty) :
    RowGrowth M W' (M.succ (M.app Clock Aₛ.turn.l)) (M.succ (M.app Clock (M.succ n))) π := by
  obtain ⟨a,b,c,k,p₁,pred,labels⟩ := OddBook.link ex book nw s pos
  have p₂ := OddBook.selected ex book nw s
  have lw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ (Selected.pointer ex s nw pos)
  have iw := M.laws.infinity.1.2 _ (it.net.clk.1.2 _ lw).1
  have jw := M.laws.infinity.1.2 _ (it.net.clk.1.2 _ (M.laws.infinity.1.2 _ nw)).1
  have ii := (odd _).mpr ⟨_,lw,rfl⟩
  have tr := it.full.tree.ranks _ iw
  have bP := (row_parts tr p₁ (OddBook.member ex it book odd start ii)).2.1
  obtain ⟨_,par,edge⟩ := it.net.odd (f := π) nw s.1 s.2.1 (.inr ⟨pos,rfl,g,s.2.2.1⟩)
  have el := it.grove.edge _ jw
  rw [par,edge] at el
  obtain ⟨τ,jump⟩ := Selected.jumps ex it nw s pos
  refine grow_rows p₁ p₂ ?_ labels
  rw [fixed_word a₁.inc.1.1 el tr (it.full.tree.ranks _ jw) jump bP pred.1 pred.2.2.1]
  exact next_word pred (ex.fit nw s.1).chart.1.1.2.1.legal.2.2.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

