import IU13BMountNearDuoSheetReaderDrawAdvance
import IU13BMountNearDuoSheetReaderMachine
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

variable (book : UniformBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ D K)

include book
theorem UniformBook.play (ok : DefaultEmpty M) (ad : M.mem a D)
    (start : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ M.empty a) (z : M.obj) :
    ∃ U, PlayLog M Clock K D z a U ∧
      ∀ n, M.mem n M.omega → StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n) := by
  obtain ⟨T,mt,r⟩ := machine ok book.trans book.table ad Clock z
  obtain ⟨U,mu,h⟩ := M.iterate mt ad
  have base := map_at mu h.1
  have step (n) (nw : M.mem n M.omega)
      (s : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n)) :
      Draw M Clock K z (M.app U n) (M.app U (M.succ n)) ∧
      StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (M.succ n) (M.app U (M.succ n)) := by
    have current := (mu.2 _ nw).1
    obtain ⟨y,draw,next⟩ := book.advance s current z
    have picked := r _ current ⟨y,draw⟩
    rw [M.run_eval mt mu h _ nw,picked.unique draw]
    exact ⟨draw,next⟩
  have all := state_induction (U := U) ok (base.symm ▸ start) (fun n nw s => (step n nw s).2)
  exact ⟨U,⟨mu,base,fun n nw => (step n nw (all n nw)).1⟩,all⟩

theorem UniformBook.valid (ok : DefaultEmpty M)
    (start : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ M.empty a) (run : PlayLog M Clock K D z a U) :
    ∀ n, M.mem n M.omega → StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n) := by
  refine state_induction ok (run.2.1.symm ▸ start) ?_
  intro n nw cur
  obtain ⟨_,draw,next⟩ := book.advance cur (run.1.2 _ nw).1 z
  rw [(run.2.2 _ nw).unique draw]
  exact next
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

