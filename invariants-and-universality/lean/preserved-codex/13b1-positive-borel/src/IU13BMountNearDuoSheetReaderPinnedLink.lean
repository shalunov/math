import IU13BMountNearDuoSheetReaderPinned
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

include o
theorem Pinned.attached
    (pin : Pinned p₀ (M.app V μ) Aₛ P F H π)
    (fit : Aₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ n)
    (row : RowAt p₀ Aₛ Aₛ.turn.l l k t w x s P₁ H₁ G₁)
    (room : StageRoom M δ θ μ V P₁)
    (dom : M.atPair e₁.atoms.domain w τ) (positive : Aₛ.turn.k ≠ M.empty) :
    RankLink p₀ (M.app V μ) Aₛ P F H P₁ G₁ H₁ w τ k t π := by
  obtain ⟨_,before,_,_,_,τ',ρ,β,C,B,Y,j,l',b,L,src,lab,chart,below,up,issuer,
    sub,chain,old,tab,domain,pred,exceeds⟩ := pin.resolve_left (fun h => positive h.1)
  obtain ⟨_,rfl⟩ := row.table o fit tab
  obtain rfl := (map_at e₁.dm dom).symm.trans (map_at e₁.dm domain)
  rw [src,row.model] at issuer
  rw [chart,row.chart] at chain
  rw [lab,row.label] at sub
  exact Linked.realize o ⟨before,below,⟨ρ,β,C,B,Y,j,l',b,L,up,issuer⟩,sub,chain,pred,exceeds,dom⟩
    fit room

include sys ok run
theorem Pinned.assigned
    (pin : Pinned p₀ (M.app V μ) Aₛ P F H π)
    (nw : M.mem n M.omega) (atA : Aₛ.At U n) (positive : Aₛ.turn.k ≠ M.empty)
    (atC : Cₛ.At U Aₛ.turn.l)
    (row : RowAt p₀ Cₛ Aₛ.turn.l l k t w x s P₁ H₁ G₁)
    (room : StageRoom M δ θ μ V P₁)
    (dom : M.atPair e₁.atoms.domain w τ) :
    RankLink p₀ (M.app V μ) Aₛ P F H P₁ G₁ H₁ w τ k t π := by
  have fit := sys.at_stage ok run nw atA
  have earlier := (pin.resolve_left (fun h => positive h.1)).2.1
  rw [fit.date] at earlier
  exact pin.attached o fit (sys.preserve o ok run nw earlier atC atA row) room dom positive
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

