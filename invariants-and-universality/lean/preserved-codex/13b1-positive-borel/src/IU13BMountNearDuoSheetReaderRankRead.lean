import IU13BMountNearDuoSheetReaderMovingStage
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
theorem code_class_sat (M : ZFCModel.{0}) (φ : Formula) (k : Nat) (ι : Nat → Nat) :
    M.D (fun s => Loom.sharpClassSat M.mem (fun x => M.mem x (s k)) (s ∘ ι) φ) := by
  induction φ generalizing k ι with
  | eq i j => exact D.equal M (ι i) (ι j)
  | mem i j => exact D.atom M (ι i) (ι j)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp _ _ hp hq => exact (hp k ι).imp (hq k ι)
  | all φ ih =>
    apply D.every (R := fun s x => M.mem x (s k) →
      Loom.sharpClassSat M.mem (fun z => M.mem z (s k)) (push x (s ∘ ι)) φ)
    apply D.imp (D.atom M 0 (k+1))
    apply (ih (k+1) (push 0 (fun i => ι i + 1))).congr
    intro s
    have eq : s ∘ push 0 (fun i => ι i + 1) = push (s 0) (fun i => s (ι i + 1)) := by
      funext j
      cases j <;> rfl
    rw [eq]
    exact Iff.rfl

theorem code_rank_read (M : ZFCModel.{0}) (X t A : Nat) :
    CodeWith M (fun s => M.isTrans (s X) ∧ M.mem (s t) (s X) ∧ M.mem (s A) (s X) ∧
      WideRank M (s X) (s t) (s A)) := by
  obtain ⟨φ,read⟩ := wide_code 0 1
  have val := from_formula (code_class_sat M φ X (push t (fun _ => A)))
  have mem := ((param_var M X).trans).both
    (((param_var M t).mem (param_var M X)).both (((param_var M A).mem (param_var M X)).both val))
  apply mem.congr
  intro s
  apply and_congr_right
  intro tr
  apply and_congr_right
  intro tx
  apply and_congr_right
  intro ax
  exact read M _ tr _ (by rintro (_|i); exact tx; exact ax)

theorem code_regular_read (M : ZFCModel.{0}) (X t : Nat) :
    CodeWith M (fun s => M.isTrans (s X) ∧ M.mem (s t) (s X) ∧
      RankInaccessibleAt M (s X) (s t)) := by
  obtain ⟨φ,read⟩ := native_rank_inaccessible_code 0
  have val := from_formula (code_class_sat M φ X (fun _ => t))
  have mem := ((param_var M X).trans).both (((param_var M t).mem (param_var M X)).both val)
  apply mem.congr
  intro s
  apply and_congr_right
  intro tr
  apply and_congr_right
  intro tx
  exact read M _ tr _ (fun _ => tx)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

