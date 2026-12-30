import IU13BMountNearDuoSheetReaderCircuit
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

include o
theorem Circuit.passage
    (c : Circuit p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want)
    (next : Bₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ (M.succ n)) :
    Passage p₀ I₀ E₀ d u R (M.app V μ) Aₛ.X Bₛ.X Aₛ.f Bₛ.f g Aₛ.h Aₛ.turn Aₛ.i := by
  obtain ⟨before,_,⟨comp,_,_,_,_,_,_,_,_,_,_,mounted⟩,_,stage,_⟩ := c.joint
  have now := (before.1.live o).turn
  have later := (next.chart.1.live o).turn
  obtain ⟨_,_,root,room⟩ := o.seed.anchor
  obtain ⟨issuer,full⟩ := (moving_stage_iff root room).mp stage
  obtain ⟨_,land⟩ := mounted.identify issuer full now.room
  obtain ⟨_,rank⟩ := o.ranks
  exact ⟨now.valid.toSitting,later.valid.stage,land.arrow,comp,
    fun _ low => sitting_fixed rank now.valid.toSitting land.arrow land.trans land.fixed low⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

