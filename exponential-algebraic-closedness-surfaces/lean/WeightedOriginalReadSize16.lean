module
public import WeightedPhysicalOrders16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra Metric
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {n b:ℕ}{V:Set (Point n)}
theorem size_of_rows (w:WeightedContact V)(H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)
    (v:Vec 2)(inside:v∈w.O):
    ∃C>0,∀ᶠp:ℂ×Vec 2 in 𝓝 (0,v),p.1≠0→‖p.1‖≤1→∀i,‖addMap H (restored w p.1 p.2) i‖≤C*(‖p.1‖^L)⁻¹:=by
  let M:=H*w.H
  let U:ℝ:=‖w.s (0,v)‖+1
  have up:0<U:=by dsimp [U];positivity
  let K(i:Fin b):ℝ:=∑j,‖(M i j:ℂ)‖
  have kp(i):0≤K i:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  let C:=1+(∑i,K i)*U
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  have ne:∀ᶠp in 𝓝 ((0:ℂ),v),‖w.s p‖<U:=(w.hol v inside).continuousAt.norm.eventually_lt_const (by dsimp [U];linarith)
  filter_upwards [ne] with p bd tn ts i
  have ht:0<‖p.1‖^L:=pow_pos (norm_pos_iff.mpr tn) _
  rw [←div_eq_mul_inv,le_div_iff₀ ht]
  unfold restored;rw [←add_comp]
  change ‖∑j,(M i j:ℂ)*(w.s p j/p.1^scaleWeights w j)‖*‖p.1‖^L≤C
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) ht.le).trans
  rw [Finset.sum_mul]
  calc _≤∑j,‖(M i j:ℂ)‖*U:=by
          apply Finset.sum_le_sum;intro j _
          by_cases a:M i j=0
          · simp [a]
          · rw [norm_mul,norm_div,norm_pow]
            have q:=pow_le_pow_of_le_one (norm_nonneg p.1) ts (ord i j a)
            have hp:0<‖p.1‖^scaleWeights w j:=pow_pos (norm_pos_iff.mpr tn) _
            calc _≤(‖(M i j:ℂ)‖*(‖w.s p j‖/‖p.1‖^scaleWeights w j))*‖p.1‖^scaleWeights w j:=by gcongr
                 _=‖(M i j:ℂ)‖*‖w.s p j‖:=by field_simp
                 _≤_:=by gcongr;exact (norm_le_pi_norm (w.s p) j).trans bd.le
       _≤C:=by rw [←Finset.sum_mul];change K i*U≤1+(∑j,K j)*U;linarith [mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=K) (fun j _=>kp j) (Finset.mem_univ i)) up.le]
end EACJensen16.Raw16
end
