module
public import StrictInitialRays14

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictInitial
variable {n : ℕ} {V : Set (Point n)}

theorem weight_smul (a t : ℂ) (z : Vec n) : weight a (t • z) = t * weight a z := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem weight_cont (a : ℂ) : Continuous (weight (n := n) a) := by
  unfold weight
  fun_prop

/-- Any unbounded affine slice of the given linear functional gives a
nonzero point in its kernel in the literal ordinary special fibre. -/
theorem escaping_slice (a b : ℂ)
    (large : ∀ R : ℝ, ∃ p ∈ V, R < ‖p.1‖ ∧ weight a p.1 = b) :
    ∃ z ∈ infinity V, z ≠ 0 ∧ weight a z = 0 := by
  classical
  choose p hp hR hb using fun j : ℕ => large ((j : ℝ)+1)
  let t (j : ℕ) : ℂ := ((‖(p j).1‖⁻¹ : ℝ) : ℂ)
  let u (j : ℕ) := t j • (p j).1
  have hpos (j : ℕ) : 0 < ‖(p j).1‖ := lt_trans (by positivity) (hR j)
  have hne (j : ℕ) : t j ≠ 0 := by
    unfold t
    exact_mod_cast inv_ne_zero (hpos j).ne'
  have hu (j : ℕ) : u j ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u,t,norm_smul,Complex.norm_real,
      inv_mul_cancel₀ (hpos j).ne']
  obtain ⟨z,hz,φ,hmono,hlim⟩ := (isCompact_sphere (0 : Vec n) 1).tendsto_subseq hu
  have hz0 : z ≠ 0 := by
    intro e
    simp [e] at hz
  have ht : Tendsto t atTop (𝓝 0) := by
    apply Filter.tendsto_ofReal_iff.mpr
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun j : ℕ => (show (j : ℝ) ≤ ‖(p j).1‖ by linarith [hR j]))
      tendsto_natCast_atTop_atTop
  have htu := ht.comp hmono.tendsto_atTop
  have all : Tendsto (fun j => deform (t (φ j)) (u (φ j))) atTop (𝓝 (deform 0 z)) := by
    apply tendsto_pi_nhds.mpr
    rintro (_|i)
    · exact htu
    · exact (tendsto_pi_nhds.mp hlim i)
  refine ⟨z,?_,hz0,?_⟩
  · intro f hf he
    obtain ⟨P,hP⟩ := as_polynomial hf
    have hcon : Continuous f := (funext hP).symm ▸ eval_cont P
    exact tendsto_nhds_unique (hcon.continuousAt.tendsto.comp all)
      (tendsto_const_nhds.congr (fun j => (he (t (φ j)) (hne _) (p (φ j)) (hp _)).symm))
  · have hc := ((weight_cont a).continuousAt.tendsto.comp hlim)
    have hd := htu.mul (tendsto_const_nhds (x := b))
    apply tendsto_nhds_unique hc
    simpa only [zero_mul,Function.comp_def,u,weight_smul,hb] using hd

theorem initial_of_unbounded_slices (s : Surface V)
    (esc : ∀ a : ℕ, ∃ b : ℂ, ∀ R : ℝ,
      ∃ p ∈ V, R < ‖p.1‖ ∧ weight (a : ℂ) p.1 = b) :
    ∃ X, InitialComponent V X := by
  apply initial_of_fiber_lower s
  by_contra hn
  obtain ⟨a,ha⟩ := separating_row hn
  obtain ⟨b,hb⟩ := esc a
  obtain ⟨z,hz,hz0,hw⟩ := escaping_slice (a : ℂ) b hb
  exact hz0 (ha z hz hw)

end EAC.ResultI.StrictInitial
end
