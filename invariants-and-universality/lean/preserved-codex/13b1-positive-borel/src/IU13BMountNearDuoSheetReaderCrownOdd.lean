import IU13BMountNearDuoSheetReaderCrownEven
import IU13BMountNearDuoSheetReaderHullApplied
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

include ex it
omit it in
theorem Execution.previous_chart (nw : M.mem n M.omega) (a : Aₛ.At U n)
    (ih : ∀ j, M.mem j n → Crown M Clock U A j)
    (before : M.mem l (M.succ n)) (nz : l ≠ M.empty) :
    StageArrow M A M.empty (M.succ (M.app Clock l)) (M.app Aₛ.charts l) := by
  have lw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ before
  obtain ⟨j,jw,rfl⟩ := (index_split ex.ok lw).resolve_left nz
  have jn : M.mem j n := by
    rcases (M.mem_succ _ _).mp before with h|e
    · exact (ord_mem M.omega_ord nw).1 _ h _ (at_top _ _)
    rw [←e]
    exact at_top _ _
  obtain ⟨S,B,_,_,_,_,_,_,_,prev⟩ := ex.select jw
  have keep := ex.system.retains ex.ok ex.run nw before prev.2.1 a
  rw [keep.2.2]
  exact ((ih _ jn).at_key prev.1 prev.2.1).2

theorem Execution.crown : ∀ n, M.mem n M.omega → Crown M Clock U A n := by
  refine strong_dates (P := Crown M Clock U A) (code_crown ex.ok Clock U A) ?_
  intro n nw ih
  obtain ⟨S,B,P,F₀,H,g,v,ξ,π,s⟩ := ex.select nw
  have even := Execution.even_chart ex it nw s.1 ih
  refine ⟨S,B,s.1,s.2.1,even,?_⟩
  obtain ⟨_,_,c⟩ := s.2.2.2.1
  have row := c.row (ex.fit nw s.1)
  rw [row.chart]
  have iw := M.laws.infinity.1.2 _ (it.net.clk.1.2 _ (M.laws.infinity.1.2 _ nw)).1
  have room := (Selected.node ex s nw).2.2.2.2.2
  have m : M.Map F₀ (M.app V μ) (M.app L (M.succ (M.app Clock (M.succ n)))) := by
    rw [it.net.at_odd ex nw s.2.1,row.model]
    exact room.1
  by_cases pos : S.turn.k = M.empty
  · obtain ⟨_,_,_,e⟩ := s.2.2.2.2.resolve_right (fun z => z.1 pos)
    obtain ⟨id,h⟩ := ident M (M.app B.models (M.succ n))
    obtain ⟨_,par,edge⟩ := it.net.odd (f := id) nw s.1 s.2.1 (.inl ⟨pos,rfl,h⟩)
    refine it.lift_root iw (no_start M _) par edge even m ?_
    intro x xx
    rw [it.net.at_odd ex nw s.2.1] at m
    rw [←e,h.2 _ (m.2 _ xx).1]
  obtain ⟨_,par,edge⟩ := it.net.odd (f := π) nw s.1 s.2.1 (.inr ⟨pos,rfl,g,s.2.2.1⟩)
  rcases (Selected.arrow ex s nw pos).2.2 with ⟨zero,e⟩|⟨nz,eq⟩
  · rw [zero,it.net.clk.2.1] at par
    refine it.lift_root iw (no_start M _) par edge it.one_chart.1 m ?_
    intro x xx
    rw [it.one_chart.2.2 _ xx,e]
  exact it.lift_root iw (no_start M _) par edge
    (Execution.previous_chart ex nw s.1 ih (Selected.pointer ex s nw pos) nz) m eq
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
