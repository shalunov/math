module
public import SKColdCurrentCyclicMesh
public import SKColdCurrentBoundaryDeletion

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace SKCold.Current

def fullRingMatrixJ {r : ℕ} (g : ℝ) (J : Fin r → Fin r → ℝ) : CyclicEdge r → ℝ :=
  Sum.elim (fun _ => g) (fun p => J p.1 p.2)

def droppedWrapMatrixJ {n : ℕ} (g : ℝ) (J : Fin (n+1) → Fin (n+1) → ℝ) :
    CyclicEdge (n+1) → ℝ :=
  Sum.elim (fun i => if (i:ℕ)<n then g else 0) (fun p => J p.1 p.2)

def openMatrixJ {n : ℕ} (g : ℝ) (J : Fin (n+1) → Fin (n+1) → ℝ) : MeshEdge n → ℝ :=
  Sum.elim (fun _ => g) (fun p => J p.1 p.2)

private theorem cyclicNext_castSucc (n : ℕ) (h : 0<n+1) (i : Fin n) :
    cyclicNext h i.castSucc=i.succ := by
  unfold cyclicNext
  rw [dif_pos (show i.castSucc.val+1<n+1 from Nat.succ_lt_succ i.isLt)]
  rfl

/-- Exact preservation of the finite original action after deleting the
one free wrap bond: the remaining free edges form the original open chain
on the same r vertex labels. Retarded labels may be arbitrary ordered
matrix weights, such as cell integrals, and are not renamed. -/
theorem droppedWrap_action_eq_open {n : ℕ} (g : ℝ)
    (J : Fin (n+1) → Fin (n+1) → ℝ) (σ : Fin (n+1) → Parity) (h : 0<n+1) :
    bondAction cyclicSrc (cyclicDst h) (droppedWrapMatrixJ g J) σ =
      bondAction (meshSrc n) (meshDst n) (openMatrixJ g J) σ := by
  unfold bondAction CyclicEdge MeshEdge
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [cyclicSrc,cyclicDst,meshSrc,meshDst,droppedWrapMatrixJ,openMatrixJ,
    Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,lt_self_iff_false,if_false,zero_mul,add_zero,
    cyclicNext_castSucc,Fin.isLt,if_true]

/-- Original finite physical cold crop on a common cyclic/open vertex set.
The cropped retarded matrix is bounded entrywise by the full cyclic one;
after deleting only the closing free bond, all other free bonds and all
marks are the same. No endpoint pin or outside-site factoring is assumed. -/
theorem original_sameVertex_cycle_crop {n : ℕ} {g : ℝ} (hg : 0≤g)
    {J L : Fin (n+1) → Fin (n+1) → ℝ}
    (hL : ∀ a b,0≤L a b) (hLJ : ∀ a b,L a b≤J a b)
    (h : 0<n+1) (a b : Fin (n+1)) :
    spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ g L)) (endpointParity a b) ≤
      spinExpect (bondAction cyclicSrc (cyclicDst h) (fullRingMatrixJ g J)) (endpointParity a b) := by
  have hL₀ (e : CyclicEdge (n+1)) : 0≤droppedWrapMatrixJ g L e := by
    cases e with
    | inl i => exact ite_nonneg hg le_rfl
    | inr ij => exact hL ij.1 ij.2
  have hL₁ (e : CyclicEdge (n+1)) : droppedWrapMatrixJ g L e≤fullRingMatrixJ g J e := by
    cases e with
    | inl i =>
      change (if (i:ℕ)<n then g else 0)≤g
      split
      · exact le_rfl
      · exact hg
    | inr ij => exact hLJ ij.1 ij.2
  have hCmp := originalSpin_expect_boundary_delete cyclicSrc (cyclicDst h) hL₀ hL₁
    (endpointParity a b)
  have hEq := funext (fun σ => droppedWrap_action_eq_open g L σ h)
  rwa [hEq] at hCmp

end SKCold.Current
end
#print axioms SKCold.Current.droppedWrap_action_eq_open
#print axioms SKCold.Current.original_sameVertex_cycle_crop
