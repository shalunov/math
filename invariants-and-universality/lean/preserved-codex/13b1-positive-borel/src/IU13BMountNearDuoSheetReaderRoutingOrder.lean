import IU13BMountNearDuoSheetReaderAssignedOld
import IU13BMountNearDuoSheetReaderMatchRoute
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

theorem clock_growth (clk : HistoryMark.GStarBinaryClock M Clock)
    (iw : M.mem i M.omega) :
    M.mem (M.app Clock i) (M.app Clock (M.succ i)) := by
  rw [clk.2.2.1 _ iw]
  exact below_top (at_top _ _)

theorem Route.descends (clk : HistoryMark.GStarBinaryClock M Clock)
    (r : Route M Clock Z U G n X m f)
    (dates : ∀ i, M.mem i M.omega → ∀ A : Snapshot M, A.At U i →
      A.turn.k ≠ M.empty → M.mem A.turn.l (M.succ i))
    (nz : n ≠ M.empty) : M.mem m n := by
  rcases r with ⟨e,_,rfl,_⟩|⟨i,iw,a⟩
  · rw [e.resolve_left nz]
    exact at_top _ _
  rcases a with ⟨rfl,_,_,_,rfl,_⟩|⟨rfl,A,_,atA,_,_,b⟩
  · exact clock_growth clk iw
  rcases b with ⟨_,rfl,_⟩|⟨positive,rfl,_⟩
  · exact at_top _ _
  have l := dates _ iw A atA positive
  have sw := M.laws.infinity.1.2 _ iw
  exact below_top (clk.2.2.2.1 _ _ (M.omega_ord.1 _ sw _ l) sw l)

include ex in
theorem Execution.dates (iw : M.mem i M.omega) (A : Snapshot M) (a : A.At U i)
    (positive : A.turn.k ≠ M.empty) : M.mem A.turn.l (M.succ i) := by
  obtain ⟨B,_,_,_,_,_,_,_,_,sel⟩ := ex.select iw
  obtain rfl := Snapshot.same a sel.1
  exact Selected.pointer ex sel iw positive
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
