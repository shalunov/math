import IU13BMountNearDuoSheetReaderEvent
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

def MatchesAt (A B : Snapshot M) (j : M.obj) :=
  M.app B.models j = M.app A.models j ∧ M.app B.labels j = M.app A.labels j ∧
    M.app B.charts j = M.app A.charts j

theorem code_matches (ok : DefaultEmpty M) (U : M.obj) (A : Snapshot M) (j : M.obj) :
    CodeWith M (fun s => Event U (s 0) (fun B => MatchesAt A B j)) := by
  apply code_event
  simp only [probe,Loom.packet,MatchesAt]
  playcode ok

include sys in
theorem RunSystem.retains (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (nw : M.mem n M.omega) (jn : M.mem j (M.succ n))
    (atA : Aₛ.At U j) (atB : Bₛ.At U n) : MatchesAt Aₛ Bₛ j := by
  have start : Event U j (fun B => MatchesAt Aₛ B j) := ⟨Aₛ,atA,rfl,rfl,rfl⟩
  refine Event.get (propagate ok _ (code_matches ok U Aₛ j) start ?_ n nw jn) atB
  intro m mw jm ev
  obtain ⟨A,here,eq⟩ := ev
  obtain ⟨B,there,_⟩ := (sys.valid ok run _ (M.laws.infinity.1.2 _ mw)).snapshot
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := sys.circuit ok run mw here there
  obtain ⟨_,_,_,_,_,_,_,_,_,_,models,labels,charts⟩ := c.joint
  have date := (sys.at_stage ok run mw here).date
  rw [←date] at jm
  exact ⟨B,there,(models.1 _ jm).trans eq.1,(labels.1 _ jm).trans eq.2.1,
    (charts.1 _ jm).trans eq.2.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

