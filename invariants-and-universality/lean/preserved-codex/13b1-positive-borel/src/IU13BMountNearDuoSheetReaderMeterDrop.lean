import IU13BMountNearDuoSheetReaderMeter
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

variable (mt : Meter p₀ U B)
variable (odd : MarkOdd M Clock I)

include ex it mt
theorem Meter.at_even (iw : M.mem i M.omega) :
    M.mem (M.app B (M.app Clock i)) (M.app L (M.app Clock i)) ∧ M.Ordinal (M.app B (M.app Clock i)) := by
  rcases index_split ex.ok iw with rfl|⟨n,nw,rfl⟩
  · rw [it.net.clk.2.1,it.base,mt.initial_cost it.net.clk]
    exact ex.root_score
  obtain ⟨A,a,_⟩ := (ex.system.valid ex.ok ex.run _ nw).snapshot
  rw [mt.after nw a,it.net.at_even ex nw a]
  exact ex.score nw a

theorem Meter.immediate (nw : M.mem n M.omega) :
    M.app O (M.app Clock (M.succ n)) = M.app Clock n ∧
    M.mem (M.app B (M.app Clock (M.succ n)))
      (M.app (M.app J (M.app Clock (M.succ n))) (M.app B (M.app Clock n))) := by
  rcases index_split ex.ok nw with rfl|⟨j,jw,rfl⟩
  · obtain ⟨A,a,_⟩ := (ex.system.valid ex.ok ex.run _ nw).snapshot
    obtain ⟨_,_,_,_,_,_,_,_,_,f⟩ := ex.system.birth ex.run a
    obtain ⟨_,par,h⟩ := it.net.even (f := A.f) nw a (.inl ⟨rfl,rfl⟩)
    refine ⟨par,?_⟩
    rw [mt.after nw a,h,it.net.clk.2.1,mt.initial_cost it.net.clk]
    exact f.growth.step.prior.below
  obtain ⟨A,C,P,F,H,g,v,ξ,π,c⟩ := ex.select jw
  obtain ⟨_,par,h⟩ := it.net.even (f := g) nw c.2.1 (.inr ⟨j,π,jw,rfl,c.2.2.1⟩)
  refine ⟨par,?_⟩
  rw [mt.after nw c.2.1,h,mt.after jw c.1]
  exact (Selected.even ex c jw).2.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

