import IU13BMountNearDuoSheetReaderOddFull
import IU13BMountNearDuoSheetReaderHullOdd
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

variable {A₀ F₀ R₀ : M.obj}

theorem MarkOdd.unique (a : MarkOdd M Clock I) (b : MarkOdd M Clock Y) : I = Y :=
  M.laws.ext _ _ (fun _ => (a _).trans (b _).symm)

structure Reduction (M : ZFCModel.{0}) (δ Clock Tree p U L T A F Y R I X A₀ B f π W' R₀ : M.obj) :
    Prop extends Reduced M L T A F Y R I X A₀ B f π where
  source : M.Map L M.omega Y
  dates : MarkOdd M Clock I
  cells : OddBook M Clock U I W' R₀
  entered : M.mem Tree A₀
  recorded : M.mem p A₀
  exactTree : M.app π (M.app f Tree) = Tree
  exactTape : M.app π (M.app f p) = p
  shifts : ShiftedEdges M δ L T A A₀ f
  original : Current.OddRows M L T A I W' R₀ Tree p
  carried : Current.OddRows M (M.app f L) T (M.app f A) I (M.app f W') (M.app f R₀)
    (M.app f Tree) (M.app f p)

include ex it
theorem Execution.reduce (start : Current.At M Tree M.empty M.empty M.empty)
    (params : List M.obj) :
    ∃ Y R' I X A₀ B f π W' R₀,
      Reduction M δ Clock Tree p U L T A F Y R' I X A₀ B f π W' R₀ ∧
      Meter p₀ U R' ∧ ∀ x ∈ params, M.mem x A₀ := by
  obtain ⟨I,i⟩ := odd_indices ex.ok it.net.clk
  obtain ⟨W',R₀,b⟩ := ex.cells i
  obtain ⟨Y,I',R',X,A₀,B,f,π,lm,i',mt,cp,ta,pa,ia,tr,pr,shift,h⟩ :=
    Execution.condense ex it (W' :: R₀ :: params)
  obtain rfl := i.unique i'
  simp only [List.forall_mem_cons] at h
  have old := Execution.odd_rows ex it b i start
  have carried := cp.frame.odd_rows it.full.tree old (i.located it.net.clk) lm cp.target
    cp.models cp.arrows h.1 h.2.1 ia ta pa
  exact ⟨_,_,_,_,_,_,_,_,_,_,⟨cp,lm,i,b,ta,pa,tr,pr,shift,old,carried⟩,mt,h.2.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

