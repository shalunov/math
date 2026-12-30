import IU13BMountNearDuoSheetReaderDraw
import IU13BMountNearDuoSheetReaderValidState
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

include book in
theorem UniformBook.advance (cur : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n q)
    (qd : M.mem q D) (z : M.obj) :
    ∃ y, Draw M Clock K z q y ∧ StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (M.succ n) y := by
  obtain ⟨a,X,f,h₀,i,ms,ls,cs,r,rfl,_,date,_,chart⟩ := cur
  obtain ⟨_,inp⟩ := feed M Clock z r.n
  obtain ⟨_,_,_,N,_,h,_,_,ms',ls',cs',key,_,⟨_,_,x,y,k,r',rfl,_,_,move,next⟩,read⟩ :=
    book.read chart qd inp
  exact ⟨_,read,x,N,h,y,k,ms',ls',cs',r',rfl,move.bit,
    move.date.trans (congrArg M.succ date),by rw [←date]; exact move.digit,next⟩

theorem state_induction
    (ok : DefaultEmpty M)
    (first : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ M.empty (M.app U M.empty))
    (step : ∀ n, M.mem n M.omega → StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n) →
      StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (M.succ n) (M.app U (M.succ n))) :
    ∀ n, M.mem n M.omega → StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n) := by
  have test : CodeWith M (fun s => ∃ q, q = M.app U (s 0) ∧ StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (s 0) q) := by
    apply CodeWith.some
    apply CodeWith.both
    · playcode ok
    exact code_state ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ 1 0
  have code : CodeWith M (fun s => StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (s 0) (M.app U (s 0))) :=
    test.congr fun _ => ⟨fun ⟨_,rfl,u⟩ => u,fun u => ⟨_,rfl,u⟩⟩
  exact code.induct (M.env M.empty) first step
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

