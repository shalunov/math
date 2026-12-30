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

def Snapshot.inputs (p₀ : Policy e₁ Clock νH) (A : Snapshot M) :=
  M.app (M.app A.f p₀.book.Inputs) A.h

theorem code_contains (ok : DefaultEmpty M) (U : M.obj) (p₀ : Policy e₁ Clock νH)
    (j x : M.obj) :
    CodeWith M (fun s => Event U (s 0) (fun A => M.atPair (A.inputs p₀) j x)) := by
  apply code_event
  simp only [probe,Loom.packet,Snapshot.inputs]
  playcode ok

include sys
theorem RunSystem.contains (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (bits : Bits M U p) (nw : M.mem n M.omega) (atA : Aₛ.At U n) (jn : M.mem j (M.succ n)) :
    M.atPair (Aₛ.inputs p₀) j (M.app p j) := by
  have jw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ jn
  obtain ⟨A,atJ,fit⟩ := (sys.valid ok run _ jw).snapshot
  have hist := fit.chart.1.1.2.1.legal.2.2.2.2.2.2.1
  have digit := (hist.2 j (by rw [fit.date]; exact at_top _ _)).2
  rw [fit.digit,← bits.entry jw atJ] at digit
  refine Event.get (propagate ok _ (code_contains ok U p₀ j (M.app p j)) ⟨A,atJ,digit⟩ ?_ n nw jn) atA
  intro m mw _ ev
  obtain ⟨B,here,sub⟩ := ev
  obtain ⟨C,there,_⟩ := (sys.valid ok run _ (M.laws.infinity.1.2 _ mw)).snapshot
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := sys.circuit ok run mw here there
  exact ⟨_,there,c.turn.prefixBits _ sub⟩

theorem RunSystem.segment (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (bits : Bits M U p) (nw : M.mem n M.omega) (atA : Aₛ.At U n) :
    M.sub Aₛ.turn.s p := by
  have fit := sys.at_stage ok run nw atA
  obtain ⟨_,_,_,_,_,_,hist,seg,front,_⟩ := fit.chart.1.1.2.1.legal
  intro a ha
  obtain ⟨j,jk,rfl⟩ := seg.1 _ ha
  obtain ⟨jn,eq⟩ := front _ jk
  rw [eq,map_at hist (sys.contains ok run bits nw atA (fit.date ▸ jn))]
  exact (bits.1.2 _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ (fit.date ▸ jn))).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

