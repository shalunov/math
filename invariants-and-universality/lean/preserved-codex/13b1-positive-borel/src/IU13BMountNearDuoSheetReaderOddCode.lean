import IU13BMountNearDuoSheetReaderCrown
import IU13BMountNearDuoSheetReaderHullInput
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

def OddCell (M : ZFCModel.{0}) (U i y : M.obj) :=
  (i = M.empty ∧ y = M.ordered (M.ordered M.empty M.empty) M.empty) ∨
  ∃ n, M.mem n M.omega ∧ i = M.succ n ∧
    ∃ S B : Snapshot M, S.At U n ∧ B.At U i ∧
      y = M.ordered (M.ordered S.turn.s S.turn.t) (M.app B.labels i)

theorem code_odd_target (ok : DefaultEmpty M) (i y s t l : Nat) :
    CodeWith M (fun v => v y = M.ordered (M.ordered (v s) (v t)) (M.app (v l) (v i))) := by
  playcode ok

theorem code_odd_pair (ok : DefaultEmpty M) (U : M.obj) :
    CodeWith M (fun q => ∃ S B : Snapshot M, S.At U (q 0) ∧ B.At U (q 1) ∧
      q 2 = M.ordered (M.ordered S.turn.s S.turn.t) (M.app B.labels (q 1))) := by
  apply coded_two
  iterate 32 apply CodeWith.some
  iterate 2
    apply CodeWith.both
    · simp only [Snapshot.At, Snapshot.key, probe, Loom.packet]
      playcode ok
  exact code_odd_target ok 33 34 16 20 9

theorem code_odd_cell (ok : DefaultEmpty M) (U : M.obj) :
    CodeWith M (fun v => OddCell M U (v 0) (v 1)) := by
  unfold OddCell
  apply CodeWith.either
  · playcode ok
  apply CodeWith.some
  iterate 2
    apply CodeWith.both
    · playcode ok
  exact code_odd_pair ok U

def OddBook (M : ZFCModel.{0}) (Clock U I W G : M.obj) :=
  M.Map W I G ∧ ∀ i, M.mem i M.omega → OddCell M U i (M.app W (M.succ (M.app Clock i)))

include ex in
theorem Execution.cells (odd : MarkOdd M Clock I) : ∃ W G, OddBook M Clock U I W G := by
  have ok := ex.ok
  have clk := ex.system.clk
  let Q := fun k y => ∃ i, M.mem i M.omega ∧ k = M.succ (M.app Clock i) ∧ OddCell M U i y
  have cd : CodeWith M (fun q => Q (q 1) (q 0)) := by
    unfold Q
    apply CodeWith.some
    iterate 2
      apply CodeWith.both
      · playcode ok
    exact code_odd_cell ok U
  have all : ∀ k, M.mem k I → ∃ y, Q k y := by
    intro k ki
    obtain ⟨i,iw,rfl⟩ := (odd k).mp ki
    rcases index_split ok iw with rfl|⟨n,nw,rfl⟩
    · exact ⟨_,_,iw,rfl,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨S,B,_,_,_,_,_,_,_,s⟩ := ex.select nw
    exact ⟨_,_,iw,rfl,.inr ⟨n,nw,rfl,S,B,s.1,s.2.1,rfl⟩⟩
  obtain ⟨Y,W,m,h⟩ := choose_internal I cd all
  refine ⟨W,Y,m,?_⟩
  intro i iw
  obtain ⟨j,jw,e,r⟩ := h _ ((odd _).mpr ⟨i,iw,rfl⟩)
  obtain rfl := clock_at clk jw iw (same_date (clk.1.2 _ iw).1 (clk.1.2 _ jw).1 e)
  exact r
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
