import IU13BMountNearDuoSheetReaderMountedPredecessor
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

def ChartAt (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ Catalog d Z P H f k s t w : M.obj) :=
  MovingStage M δ W d Z P f ∧ M.Map H k (M.app f Γ) ∧
    M.mem (M.ordered (M.ordered s t) H) (M.app f Tree) ∧
    ∃ i x y τ, M.mem d τ ∧ Returned e₁ f Catalog k s t H i x y τ w

def ChartHistory (p₀ : Policy e₁ Clock νH)
    (Γ Catalog d Z f h₀ n i models labels charts : M.obj) :=
  RecordGraph M charts n ∧
    ∀ j, M.mem j n → j ≠ M.empty → ∃ r : Loom.GStarRound M,
      Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
      ∃ P H F, P = M.app models j ∧ H = M.app labels j ∧ F = M.app charts j ∧
        ChartAt e₁ Γ Catalog d Z P H F r.k r.s r.t r.w

theorem code_chart (ok : DefaultEmpty M) (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ Catalog d Z : M.obj) (P H f k s t w : Nat) :
    CodeWith M (fun q => ChartAt e₁ Γ Catalog d Z (q P) (q H) (q f) (q k) (q s) (q t) (q w)) := by
  unfold ChartAt
  basecode ok

variable {charts : M.obj}
theorem first_chart (len : r₁.n = M.one) (init : RecordGraph M charts M.one) :
    ChartHistory p₀ Γ Catalog d Z f h₀ r₁.n i models labels charts := by
  refine ⟨len.symm ▸ init,?_⟩
  intro j jn nz
  rw [len] at jn
  exact ((M.mem_succ _ _).mp jn).elim (fun h => (M.laws.empty_spec j h).elim) (fun e => (nz e).elim)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

