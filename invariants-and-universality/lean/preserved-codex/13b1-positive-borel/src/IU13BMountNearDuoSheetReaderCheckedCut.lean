import IU13BMountNearDuoSheetReaderRankRead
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
def CheckedCut (M : ZFCModel.{0}) (δ i P X τ β C B : M.obj) :=
  M.isTrans P ∧ M.isTrans X ∧ M.mem δ P ∧ M.mem δ X ∧
    CommonCut M δ i P X τ β C B

theorem code_cut (M : ZFCModel.{0}) {δ : M.obj} (od : M.Ordinal δ) (i P X τ β C B : Nat) :
    CodeWith M (fun q => CheckedCut M δ (q i) (q P) (q X) (q τ) (q β) (q C) (q B)) := by
  have atom (i j) := (param_var M i).mem (param_var M j)
  have parts := ((param_fixed M δ).mem (param_var M P)).both
    (((param_fixed M δ).mem (param_var M X)).both ((atom τ β).both ((atom β i).both
      (((param_var M β).mem (param_fixed M δ)).both ((code_regular_read M P β).both
      ((code_regular_read M X β).both ((code_rank_read M P β C).both ((code_rank_read M X β C).both
      ((code_rank_read M P τ B).both (code_rank_read M X τ B))))))))))
  apply parts.congr
  intro q
  constructor
  · rintro ⟨dp,dx,tb,bi,bd,⟨tp,_,left⟩,⟨tx,_,right⟩,⟨_,_,cp,wc⟩,⟨_,_,cx,wc'⟩,⟨_,_,bp,wb⟩,_,_,bx,wb'⟩
    exact ⟨tp,tx,dp,dx,tb,bi,bd,left,right,cp,cx,wc,wc',bp,bx,wb,wb'⟩
  rintro ⟨tp,tx,dp,dx,a⟩
  have bp := tp _ dp _ a.bound
  have bx := tx _ dx _ a.bound
  have td := od.1 _ a.bound _ a.between
  exact ⟨dp,dx,a.between,a.upper,a.bound,⟨tp,bp,a.left⟩,⟨tx,bx,a.right⟩,⟨tp,bp,a.cp,a.wc⟩,
    ⟨tx,bx,a.cx,a.wc'⟩,⟨tp,tp _ dp _ td,a.bp,a.wb⟩,tx,tx _ dx _ td,a.bx,a.wb'⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

