import IU13BMountNearDuoSheetReaderNetwork
import IU13BMountNearDuoSheetReaderRoutingOrder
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

include net
theorem Network.initial (iz : i = M.empty ∨ i = M.succ M.empty) :
    M.app L i = M.app V μ ∧ M.app O i = M.empty ∧ Ident M (M.app V μ) (M.app J i) := by
  obtain ⟨f,id⟩ := ident M (M.app V μ)
  have iw : M.mem i M.omega :=
    iz.elim (fun e => e.symm ▸ M.laws.infinity.1.1)
      (fun e => e.symm ▸ M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨x,y,z⟩ := net.read iw (.inl ⟨iz,rfl,rfl,id⟩)
  rw [z]
  exact ⟨x,y,id⟩

theorem Network.even (iw : M.mem i M.omega) (a : Aₛ.At U i)
    (edge : (i = M.empty ∧ f = Aₛ.f) ∨
      ∃ n π, M.mem n M.omega ∧ i = M.succ n ∧ M.app G n = M.ordered f π) :
    M.app L (M.app Clock (M.succ i)) = Aₛ.X ∧
      M.app O (M.app Clock (M.succ i)) = M.app Clock i ∧ M.app J (M.app Clock (M.succ i)) = f :=
  net.read (net.clk.1.2 _ (M.laws.infinity.1.2 _ iw)).1
    (.inr ⟨i,iw,.inl ⟨rfl,Aₛ,a,rfl,rfl,edge⟩⟩)

theorem Network.odd (iw : M.mem i M.omega) (a : Aₛ.At U i) (b : Bₛ.At U (M.succ i))
    (edge : (Aₛ.turn.k = M.empty ∧ m = M.app Clock (M.succ i) ∧ Ident M (M.app Bₛ.models (M.succ i)) f) ∨
      (Aₛ.turn.k ≠ M.empty ∧ m = M.succ (M.app Clock Aₛ.turn.l) ∧ ∃ g, M.app G i = M.ordered g f)) :
    M.app L (M.succ (M.app Clock (M.succ i))) = M.app Bₛ.models (M.succ i) ∧
      M.app O (M.succ (M.app Clock (M.succ i))) = m ∧ M.app J (M.succ (M.app Clock (M.succ i))) = f :=
  net.read (M.laws.infinity.1.2 _ (net.clk.1.2 _ (M.laws.infinity.1.2 _ iw)).1)
    (.inr ⟨i,iw,.inr ⟨rfl,Aₛ,Bₛ,a,b,rfl,edge⟩⟩)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

