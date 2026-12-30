import IU13BMountNearDuoSheetReaderNetCarriers
import IU13BMountNearDuoSheetReaderSelfMap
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
theorem Network.straight_edge (iw : M.mem i M.omega)
    (st : Straight M Clock U G i X m f) : Elementary M (M.app L m) X f ∧ M.isTrans X := by
  obtain ⟨A,a,rfl,rfl,c⟩ := st
  have fit := ex.fit iw a
  have stage := fit.chart.1.1.1
  refine ⟨?_,stage.2.1⟩
  rcases c with ⟨rfl,rfl⟩|⟨j,π,jw,rfl,eq⟩
  · rw [net.clk.2.1,(net.initial (.inl rfl)).1]
    exact stage.1
  obtain ⟨B,C,_,_,_,_,_,_,_,prior⟩ := ex.select jw
  obtain rfl := Snapshot.same a prior.2.1
  obtain ⟨rfl,_⟩ := ordered_inj (M := M) (eq.symm.trans prior.2.2.1)
  rw [net.at_even ex jw prior.1]
  exact (Selected.even ex prior jw).1.step

theorem Network.fork_edge (iw : M.mem i M.omega)
    (fork : Fork M Clock U G i X m f) : Elementary M (M.app L m) X f ∧ M.isTrans X := by
  obtain ⟨A,B,a,b,rfl,h⟩ := fork
  obtain ⟨C,D,P,F,H,g,v,ξ,π,sel⟩ := ex.select iw
  obtain rfl := Snapshot.same sel.1 a
  obtain rfl := Snapshot.same sel.2.1 b
  obtain ⟨_,_,c⟩ := sel.2.2.2.1
  have row := c.row (ex.fit iw a)
  have stage := c.joint.2.2.2.2.1
  rw [row.model]
  refine ⟨?_,stage.2.1⟩
  rcases h with ⟨zero,rfl,id⟩|⟨pos,rfl,g',eq⟩
  · rw [row.model] at id
    have root := sel.2.2.2.2.resolve_right (fun t => t.1 zero)
    rw [net.at_even ex iw a,←root.2.2.1]
    exact id.elementary
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) (eq.symm.trans sel.2.2.1)
  rw [net.retained ex iw a (Selected.pointer ex sel iw pos)]
  exact (Selected.arrow ex sel iw pos).1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

