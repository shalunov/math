module

public import SKR102PhysicalMarkedRateTrace
public import SKSlabOriginal

@[expose] public section


noncomputable section
open Micro SK.Next17 SK.PhysicalRenewal.Mehl
open scoped lp InnerProductSpace
namespace SK.Slab18

variable {n m : ℕ}

/-- The actual fixed spin/bath field remains unchanged when two original
full spectral frames differ only in the labeled transverse rate. -/
theorem r102_exact_physical_rate_tilt (d a b : Frame17 n m) (D A B : Index n m→ℝ)
    {Γ β θ C : ℝ} (hg : 0≤Γ) (hb : 0<β) (lo : ∀ i,-C≤A i)
    (hA : ∀ x y, graph a A x y ↔ graph d D x (y + insert n m Γ x))
    (hB : ∀ x y, graph b B x y ↔ graph d D x (y + insert n m (Γ*Real.cosh θ) x))
    (ta : Summable (fun i=>Real.exp (-β*A i))) (tb : Summable (fun i=>Real.exp (-β*B i))) :
    (∑' i,Real.exp (-β*B i)) ≤ Real.exp (β*Γ*n*(Real.cosh θ-1))*
      (∑' i,Real.exp (-β*A i)) := by
  have sym : (insert n m Γ).IsSymmetric :=
    (r102_original_transverse_insertion_selfAdjoint (n:=n) (J:=Mode n m) Γ).isSymmetric
  have eq_of_graph (X : Frame17 n m) (E : Index n m→ℝ) (w : ℝ)
      (h : ∀ x y, graph X E x y ↔ graph d D x (y+insert n m w x)) :
      ∀ i,equation d D (insert n m w) (X i) (E i) := by
    intro i j
    have h' := ((h _ _).mp (on_basis X E i)) j
    simp only [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h'
    rw [sub_mul]
    linarith only [h']
  have q := relative_heat_trace d a b D A B _ _ sym
    (eq_of_graph a A Γ hA) (eq_of_graph b B (Γ*Real.cosh θ) hB) lo hb ta tb
  have he : insert n m (Γ*Real.cosh θ) - insert n m Γ = insert n m (Γ*(Real.cosh θ-1)) := by
    unfold insert r102OriginalTransverseInsertion
    ext u p
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hp : 0≤Γ*(Real.cosh θ-1) := mul_nonneg hg (sub_nonneg.mpr (Real.one_le_cosh θ))
  have bnd : ‖insert n m (Γ*Real.cosh θ) - insert n m Γ‖ ≤ n*(Γ*(Real.cosh θ-1)) := by
    rw [he]
    exact r102_original_transverse_insertion_norm_nonneg hp
  refine q.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (tsum_nonneg fun _=>(Real.exp_pos _).le))
  calc
    _ ≤ β*(n*(Γ*(Real.cosh θ-1))) := mul_le_mul_of_nonneg_left bnd hb.le
    _ = _ := by ring

end SK.Slab18
#print axioms SK.Slab18.r102_exact_physical_rate_tilt
