import IU13BMountNearDuoSheetReaderIteration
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

def MarkOdd (M : ZFCModel.{0}) (Clock I : M.obj) :=
  ∀ i, M.mem i I ↔ ∃ j, M.mem j M.omega ∧ i = M.succ (M.app Clock j)

theorem odd_indices (ok : DefaultEmpty M) (clk : HistoryMark.GStarBinaryClock M Clock) :
    ∃ I, MarkOdd M Clock I := by
  have code : CodeWith M (fun q => ∃ j, M.mem j M.omega ∧ q 0 = M.succ (M.app Clock j)) := by
    playcode ok
  obtain ⟨I,h⟩ := code.cut (M.env M.empty) M.omega
  refine ⟨I,fun i => ⟨fun hi => ((h _).mp hi).2,?_⟩⟩
  rintro ⟨j,jw,rfl⟩
  exact (h _).mpr ⟨M.laws.infinity.1.2 _ (clk.1.2 _ jw).1,j,jw,rfl⟩

theorem MarkOdd.even (m : MarkOdd M Clock I) (clk : HistoryMark.GStarBinaryClock M Clock)
    (iw : M.mem i M.omega) : ¬M.mem (M.app Clock i) I := by
  intro h
  obtain ⟨j,jw,e⟩ := (m _).mp h
  exact clock_separate clk jw iw e

theorem MarkOdd.zero (m : MarkOdd M Clock I) : ¬M.mem M.empty I := by
  intro h
  obtain ⟨_,_,e⟩ := (m _).mp h
  exact no_start M _ e.symm

theorem MarkOdd.classify (m : MarkOdd M Clock I) (clk : HistoryMark.GStarBinaryClock M Clock)
    (iw : M.mem i M.omega) (ev : ¬M.mem i I) : ∃ j, M.mem j M.omega ∧ i = M.app Clock j := by
  obtain ⟨j,jw,h⟩ := clk.2.2.2.2 _ iw
  exact ⟨j,jw,h.resolve_right (fun e => ev ((m i).mpr ⟨_,jw,e⟩))⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

