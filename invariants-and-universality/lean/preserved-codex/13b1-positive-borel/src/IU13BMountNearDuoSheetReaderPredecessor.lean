import IU13BMountNearDuoSheetReaderIndexedRows
import IU13BMountNearDuoSheetReaderRankLink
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

def SourceLink (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z u τ₀ w₀ U : M.obj)
    (A : Snapshot M) (P F H : M.obj) :=
  (A.turn.l = M.empty ∧ ∃ B : Snapshot M, B.At U M.empty ∧
    Birth p₀ I₀ E₀ d Z u τ₀ w₀ B ∧
    ∃ π, RankLink p₀ Z A P F H Z (M.app B.charts M.empty) M.empty w₀ τ₀ M.empty M.empty π) ∨
  (∃ j, M.mem j M.omega ∧ A.turn.l = M.succ j ∧ ∃ B C : Snapshot M, B.At U j ∧ C.At U (M.succ j) ∧
    ∃ Q G L g v ξ flag want π, Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ B C Q G L g v ξ flag want ∧
      RankLink p₀ Z A P F H Q G L v ξ B.turn.k B.turn.t π)

include sys o ok run
theorem RunSystem.predecessor (nw : M.mem n M.omega)
    (atA : Aₛ.At U n)
    (c : Circuit p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want)
    (positive : Aₛ.turn.k ≠ M.empty) :
    SourceLink p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ U Aₛ P F H := by
  have fit := sys.at_stage ok run nw atA
  obtain ⟨_,odd,_⟩ := c.joint.2.1
  have le := (odd.resolve_left (fun h => positive h.1)).2.1
  rw [fit.date] at le
  have lw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ le
  rcases index_split ok lw with zero|⟨j,jw,eq⟩
  · obtain ⟨B,b,birth,l,row⟩ := sys.ground_row o ok run nw atA
    have old : RowAt p₀ Aₛ Aₛ.turn.l l M.empty M.empty w₀ B.bit M.empty (M.app V μ) M.empty (M.app B.charts M.empty) := by rw [zero];exact row
    obtain ⟨π,link⟩ := c.from_row o fit old o.seed.stamp.dom positive
    exact .inl ⟨zero,_,b,birth,π,link.realize o fit o.seed.room⟩
  rw [eq] at le
  obtain ⟨B,C,b,c',Q,G,L,g',v',ξ',flag',want',earlier,row⟩ := sys.prior_row o ok run nw le atA
  rw [←eq] at row
  obtain ⟨room,dom⟩ := earlier.origin_room o.seed
  obtain ⟨π,link⟩ := c.from_row o fit row dom positive
  exact .inr ⟨j,jw,eq,_,_,b,c',Q,G,L,g',v',ξ',flag',want',π,earlier,link.realize o fit room⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

