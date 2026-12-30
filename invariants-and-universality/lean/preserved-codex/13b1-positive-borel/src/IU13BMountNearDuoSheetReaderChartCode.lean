import IU13BMountNearDuoSheetReaderChartHistory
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

theorem code_history (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (Γ Catalog d Z : M.obj) (f h n i models labels charts : Nat) :
    CodeWith M (fun q => ChartHistory p₀ Γ Catalog d Z (q f) (q h)
      (q n) (q i) (q models) (q labels) (q charts)) := by
  unfold ChartHistory
  apply CodeWith.both
  · unfold RecordGraph
    playcode ok
  have test : CodeWith M (fun q => ∀ j, M.mem j (q n) → j ≠ M.empty → ∃ a l k t u w x s,
      Tabled e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h)) (M.app (M.app (q f) W) (q i))
        j ⟨a,l,k,t,u,w,x,s⟩ ∧
      ∃ P H F, P = M.app (q models) j ∧ H = M.app (q labels) j ∧ F = M.app (q charts) j ∧
        ChartAt e₁ Γ Catalog d Z P H F k s t w) := by
    repeat' first
    | apply code_tabled ok p₀
    | apply code_chart ok e₁
    | apply CodeWith.every
    | apply CodeWith.neg
    | apply CodeWith.imp
    | apply CodeWith.some
    | apply CodeWith.both
    | apply TermWith.eq
    | apply TermWith.mem
    | apply TermWith.app ok
    | apply param_var
    | apply param_fixed
  apply test.congr
  intro q
  constructor
  · intro rs j jn nz
    obtain ⟨a,l,k,t,u,w,x,s,slot,rest⟩ := rs j jn nz
    exact ⟨⟨a,l,k,t,u,w,x,s⟩,slot,rest⟩
  intro rs j jn nz
  obtain ⟨r,slot,rest⟩ := rs j jn nz
  exact ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,slot,rest⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

