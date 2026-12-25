import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Order.CompleteBooleanAlgebra

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function Order Ordinal OrderHom
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The complete Boolean, immediate-child derivative. Its greatest
fixed point is the Boolean support of still live branch candidates. -/
def treeDerivative (live : List ℕ→B) : (List ℕ→B) →o (List ℕ→B) where
  toFun a t := live t ⊓ ⨆ i : ℕ,a (t++[i])
  monotone' := fun _ _ h t => inf_le_inf_left _ (iSup_mono fun i => h (t++[i]))

noncomputable def treeStage (live : List ℕ→B) (α : Ordinal.{u}) : List ℕ→B :=
  OrdinalApprox.gfpApprox (treeDerivative live) ⊤ α

noncomputable def treeSurvivor (live : List ℕ→B) : List ℕ→B :=
  (treeDerivative live).gfp

theorem treeStage_succ (live : List ℕ→B) (α : Ordinal.{u}) (t : List ℕ) :
    treeStage live (α+1) t = live t ⊓ ⨆ i : ℕ,treeStage live α (t++[i]) := by
  rw [treeStage,OrdinalApprox.gfpApprox_add_one _ le_top]
  rfl

private theorem treeStage_read_iInf (live : List ℕ→B) (α : Ordinal.{u}) (t : List ℕ) :
    treeStage live α t = ⨅ β, ⨅ (_ : β<α), treeDerivative live (treeStage live β) t := by
  unfold treeStage
  rw [OrdinalApprox.gfpApprox]
  simp only [top_inf_eq, _root_.iInf_apply]

theorem treeStage_anti (live : List ℕ→B) : Antitone (treeStage live) :=
  OrdinalApprox.gfpApprox_anti_right _

noncomputable def rankBoundary (B : Type u) : Ordinal.{u} :=
  (Order.succ (Cardinal.mk (List ℕ→B))).ord

theorem treeStage_boundary (live : List ℕ→B) :
    treeStage live (rankBoundary B) = treeSurvivor live :=
  OrdinalApprox.gfpApprox_ord_eq_gfp _

theorem treeSurvivor_eq (live : List ℕ→B) (t : List ℕ) :
    treeSurvivor live t = live t ⊓ ⨆ i : ℕ,treeSurvivor live (t++[i]) :=
  congrFun (OrderHom.map_gfp (treeDerivative live)).symm t

noncomputable def treeRankLoss (live : List ℕ→B) (t : List ℕ) (α : Ordinal.{u}) : B :=
  treeStage live α t ⊓ (treeStage live (α+1) t)ᶜ

private theorem disjoint_loss_of_le_compl (live : List ℕ→B) (t : List ℕ) (α : Ordinal.{u})
    {p : B} (hp : p ≤ (treeRankLoss live t α)ᶜ) (prev : p ≤ treeStage live α t) :
    p ≤ treeStage live (α+1) t := by
  have h := disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp hp)
  change p ⊓ (treeStage live α t ⊓ (treeStage live (α+1) t)ᶜ) ≤ ⊥ at h
  rw [← inf_assoc,inf_eq_left.mpr prev] at h
  exact disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr h)

/-- A node either survives the closed Boolean derivative or loses its
support at a genuine successor rank. The complement cannot first
appear at a limit; this is an exact supremum, not a chosen ranking. -/
theorem treeRankLoss_iSup (live : List ℕ→B) (t : List ℕ) (α : Ordinal.{u}) :
    (⨆ β : Iio α,treeRankLoss live t β.val) = (treeStage live α t)ᶜ := by
  let H := ⨆ β : Iio α,treeRankLoss live t β.val
  have leH : H ≤ (treeStage live α t)ᶜ := by
    refine iSup_le fun β => inf_le_right.trans (compl_le_compl ?_)
    have next : β.val+1 ≤ α := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt β.property
    exact (treeStage_anti live next) t
  have cut (γ : Ordinal.{u}) : γ ≤ α → Hᶜ ≤ treeStage live γ t := by
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγ
      rw [treeStage_read_iInf]
      refine le_iInf fun β => le_iInf fun hb => ?_
      have h := ih β hb (hb.le.trans hγ)
      have loss : treeRankLoss live t β ≤ H :=
        le_iSup (fun δ : Iio α => treeRankLoss live t δ.val) ⟨β,hb.trans_le hγ⟩
      have next := disjoint_loss_of_le_compl live t β (compl_le_compl loss) h
      rw [treeStage_succ] at next
      exact next
  have right : (treeStage live α t)ᶜ ≤ H := by
    simpa only [compl_compl] using compl_le_compl (cut α le_rfl)
  exact le_antisymm leH right

/-- Every live successor that has a rank has strictly smaller rank
than its live parent, below simultaneous membership in both Boolean
loss events. Explicit inequality used by one countable read. -/
theorem treeRankLoss_child_incompatible (live : List ℕ→B) (t : List ℕ) (i : ℕ)
    (α β : Ordinal.{u}) (notLt : α ≤ β) :
    live t ⊓ treeRankLoss live (t++[i]) β ⊓ treeRankLoss live t α = ⊥ := by
  have promote : live t ⊓ treeRankLoss live (t++[i]) β ≤ treeStage live (α+1) t := by
    rw [treeStage_succ]
    refine inf_le_inf_left _ (inf_le_left.trans ?_)
    exact ((treeStage_anti live notLt) _).trans (le_iSup (fun j=>treeStage live α (t++[j])) i)
  refine bot_unique ?_
  calc
    _ ≤ treeStage live (α+1) t ⊓ (treeStage live (α+1) t)ᶜ :=
      inf_le_inf promote inf_le_right
    _ = ⊥ := inf_compl_eq_bot

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.treeStage_boundary
#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.treeRankLoss_iSup
#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.treeRankLoss_child_incompatible
