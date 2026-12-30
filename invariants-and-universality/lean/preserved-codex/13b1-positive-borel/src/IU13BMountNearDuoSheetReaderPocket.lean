import IU13BMountNearDuoSheetReaderMemory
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

variable {l : M.obj}

structure RowAt (p₀ : Policy e₁ Clock νH) (A : Snapshot M) (j l k t w x s P H F : M.obj) : Prop where
  model : M.app A.models j = P
  label : M.app A.labels j = H
  chart : M.app A.charts j = F
  tape : Memory p₀ j l k t w x s A

include sys o in
theorem RunSystem.preserve (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (nw : M.mem n M.omega) (jn : M.mem j (M.succ n)) (atA : Aₛ.At U j) (atB : Bₛ.At U n)
    (row : RowAt p₀ Aₛ j l k t w x s P H F) : RowAt p₀ Bₛ j l k t w x s P H F := by
  obtain ⟨m,a,c⟩ := sys.retains ok run nw jn atA atB
  exact ⟨m.trans row.model,a.trans row.label,c.trans row.chart,
    sys.remembers o ok run nw jn atA atB row.tape⟩

include o in
theorem RowAt.table (row : RowAt p₀ Aₛ j l k t w x s P H F)
    (fit : Aₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ n)
    (tab : Tabled e₁ Aₛ.f (M.app (M.app Aₛ.f p₀.book.Tape) Aₛ.h)
      (M.app (M.app Aₛ.f W) Aₛ.i) j r₃) :
    ∃ u, r₃ = ⟨j,l,k,t,u,w,x,s⟩ := by
  obtain ⟨u,saved⟩ := row.tape
  exact ⟨u,unique_slot (fit.chart.1.live o).turn.valid.toSitting tab.saved saved⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

