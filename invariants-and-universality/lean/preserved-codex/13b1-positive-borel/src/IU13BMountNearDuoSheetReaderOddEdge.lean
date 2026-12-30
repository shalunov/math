import IU13BMountNearDuoSheetReaderOddAdjacent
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
theorem Execution.immediate_rows (jw : M.mem j M.omega) (nz : j ≠ M.empty)
    (ii : M.mem (M.app O j) I) :
    RowGrowth M W' (M.app O j) j (M.app J j) := by
  obtain ⟨_,_,keep⟩ := Execution.even_drop ex it odd
  have ji := keep _ _ ii (it.incoming j jw nz).1
  obtain ⟨k,kw,rfl⟩ := (odd _).mp ji
  rcases index_split ex.ok kw with rfl|⟨n,nw,rfl⟩
  · rw [it.net.clk.2.1,(it.net.initial (.inr rfl)).2.1] at ii
    exact (odd.zero ii).elim
  obtain ⟨S,B,P,F₀,H,g,v,ξ,π,s⟩ := ex.select nw
  by_cases pos : S.turn.k = M.empty
  · obtain ⟨f,id⟩ := ident M (M.app B.models (M.succ n))
    obtain ⟨_,par,_⟩ := it.net.odd (f := f) nw s.1 s.2.1 (.inl ⟨pos,rfl,id⟩)
    rw [par] at ii
    exact (odd.even it.net.clk kw ii).elim
  obtain ⟨_,par,edge⟩ := it.net.odd (f := π) nw s.1 s.2.1 (.inr ⟨pos,rfl,g,s.2.2.1⟩)
  rw [par,edge]
  exact Selected.step_rows ex it book odd start nw s pos
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

