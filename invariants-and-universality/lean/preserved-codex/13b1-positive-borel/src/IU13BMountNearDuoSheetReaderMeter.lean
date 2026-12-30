import IU13BMountNearDuoSheetReaderParity
import IU13BMountNearDuoSheetReaderScale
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

def Meter (p₀ : Policy e₁ Clock νH) (U B : M.obj) :=
  (∃ D, M.Map B M.omega D) ∧ ∀ i, M.mem i M.omega → Cost p₀ U i (M.app B (M.app Clock i))

include ex in
theorem Execution.meter : ∃ B, Meter p₀ U B := by
  have ex_ok := ex.ok
  let Q := fun n a => ∀ i, M.mem i M.omega → n = M.app Clock i → Cost p₀ U i a
  have code : CodeWith M (fun q => Q (q 1) (q 0)) := by
    unfold Q
    apply CodeWith.every
    iterate 2
      apply CodeWith.imp
      · playcode ex_ok
    exact code_cost ex.ok p₀ U 0 1
  have total (n) (nw : M.mem n M.omega) : ∃ a, Q n a := by
    obtain ⟨i,iw,eq|eq⟩ := ex.system.clk.2.2.2.2 _ nw
    · obtain ⟨a,h⟩ := ex.cost iw
      refine ⟨a,fun j jw e => ?_⟩
      rw [clock_at ex.system.clk iw jw (e.symm.trans eq)]
      exact h
    exact ⟨M.empty,fun j jw e => (clock_separate ex.system.clk iw jw (e.symm.trans eq)).elim⟩
  obtain ⟨D,B,m,r⟩ := choose_internal (P := Q) M.omega code total
  exact ⟨B,⟨D,m⟩,fun i iw => r _ (ex.system.clk.1.2 _ iw).1 i iw rfl⟩

variable (mt : Meter p₀ U B)
include mt

theorem Meter.after (nw : M.mem n M.omega) (atA : Aₛ.At U n) :
    M.app B (M.app Clock (M.succ n)) = scoreAt p₀ Aₛ := by
  obtain ⟨j,jw,eq,C,c,h⟩ := (mt.2 _ (M.laws.infinity.1.2 _ nw)).resolve_left
    (fun a => no_start M n a.1)
  obtain rfl := same_date nw jw eq
  rw [Snapshot.same atA c,h]

theorem Meter.initial_cost (clk : HistoryMark.GStarBinaryClock M Clock) :
    M.app B M.empty = scoreRoot p₀ := by
  have init := mt.2 _ M.laws.infinity.1.1
  rw [clk.2.1] at init
  exact (init.resolve_right (fun ⟨j,_,e,_⟩ => no_start M j e.symm)).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
