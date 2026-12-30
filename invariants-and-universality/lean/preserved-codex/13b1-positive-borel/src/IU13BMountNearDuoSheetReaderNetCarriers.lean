import IU13BMountNearDuoSheetReaderNetRead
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

variable (net : Network M Clock (M.app V μ) U G L O J)

include ex net
theorem Network.at_even (iw : M.mem i M.omega) (a : Aₛ.At U i) :
    M.app L (M.app Clock (M.succ i)) = Aₛ.X := by
  obtain ⟨_,_,_,B,b,rfl,rfl,eq⟩ := ex.straight iw
  obtain rfl := Snapshot.same b a
  exact (net.even iw a eq).1

theorem Network.at_odd (iw : M.mem i M.omega) (b : Bₛ.At U (M.succ i)) :
    M.app L (M.succ (M.app Clock (M.succ i))) = M.app Bₛ.models (M.succ i) := by
  obtain ⟨_,_,_,A,B,a,c,rfl,eq⟩ := ex.fork iw
  obtain rfl := Snapshot.same c b
  exact (net.odd iw a b eq).1

theorem Network.original (x : M.mem i M.omega) (a : Aₛ.At U i) :
    M.app L (M.succ (M.app Clock i)) = M.app Aₛ.models i := by
  rcases index_split ex.ok x with rfl|⟨j,jw,rfl⟩
  · rw [net.clk.2.1,(net.initial (.inr rfl)).1]
    exact (ex.system.birth ex.run a).1.symm
  exact net.at_odd ex jw a

theorem Network.retained (nw : M.mem n M.omega) (a : Aₛ.At U n) (jn : M.mem j (M.succ n)) :
    M.app L (M.succ (M.app Clock j)) = M.app Aₛ.models j := by
  have jw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ jn
  obtain ⟨B,b,_⟩ := (ex.system.valid ex.ok ex.run _ jw).snapshot
  exact (net.original ex jw b).trans (ex.system.retains ex.ok ex.run nw jn b a).1.symm
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

