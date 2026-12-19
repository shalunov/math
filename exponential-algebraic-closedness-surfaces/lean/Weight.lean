module
public import Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n : ℕ} {p : Point n} {K : Set (Point n)} {P : Point n → ℂ}

/-- Although the positive weight can vanish, at any point where it
is positive it is locally the modulus of a holomorphic scalar. -/
theorem local_power (t : ℝ) (hP : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ P q) (hp : P p ≠ 0) :
    ∃ w : Point n → ℂ, (∀ᶠ q in 𝓝 p, DifferentiableAt ℂ w q) ∧
      w p ≠ 0 ∧ ∀ q, ‖w q‖ = ‖P q‖^t := by
  let w := fun q => (P q / P p) ^ (t:ℂ) * ((‖P p‖^t : ℝ):ℂ)
  have he (q) : ‖w q‖ = ‖P q‖^t := by
    unfold w
    rw [norm_mul,Complex.norm_cpow_real,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _).ne']
  refine ⟨w,?_,norm_pos_iff.mp (by rw [he]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _),he⟩
  have hc : ContinuousAt (fun q => P q / P p) p := hP.self_of_nhds.continuousAt.div_const _
  have hs := hc.eventually (Complex.isOpen_slitPlane.eventually_mem
    (by rw [div_self hp]; exact Complex.one_mem_slitPlane : P p / P p ∈ Complex.slitPlane))
  filter_upwards [hP,hs] with q hq hq'
  have hdiv : DifferentiableAt ℂ (fun q => P q / P p) q := by
    simp only [div_eq_mul_inv]
    exact hq.mul_const _
  exact (hdiv.cpow_const (c := (t:ℂ)) hq').mul_const ((‖P p‖^t : ℝ):ℂ)

theorem power_bounds (hk : IsCompact K) (hp : p ∈ K) (hc : ContinuousOn P K)
    (hn : P p ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ 1/2 < ‖P p‖^t ∧ ∀ q ∈ K, ‖P q‖^t < 2 := by
  obtain ⟨u,_,h⟩ := hk.exists_isMaxOn ⟨p,hp⟩ hc.norm
  have hx : 0 < ‖P u‖ := (norm_pos_iff.mpr hn).trans_le (h hp)
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun t : ℝ => a^t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using!
      ((Real.continuousAt_const_rpow (a := a) (b := 0) ha.ne').tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
  obtain ⟨t,ht₀,hl,hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((ht _ (norm_pos_iff.mpr hn)).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).and
      ((ht _ hx).eventually_lt_const (by norm_num : (1:ℝ) < 2)))).exists
  change 0 < t at ht₀
  exact ⟨t,ht₀,hl,fun q hq => (Real.rpow_le_rpow (norm_nonneg _) (h hq) ht₀.le).trans_lt hb⟩

theorem continuous_energy {ι : Type} [Fintype ι] :
    Continuous (energy (ι := ι)) := by unfold energy; fun_prop

theorem embed_bounds (hk : IsCompact K) :
    ∃ B : ℂ, B ≠ 0 ∧ ∀ q ∈ K, ‖B‖^2 ≤ energy (embed B q) ∧
      energy (embed B q) ≤ 2 * ‖B‖^2 := by
  have hc : Continuous (fun q : Point n => energy (coords q)) :=
    continuous_energy.comp (continuous_pi coord_cont)
  obtain ⟨C,hC⟩ := hk.bddAbove_image hc.continuousOn
  let B : ℂ := (max 1 C : ℝ)
  have hb : max 1 C = ‖B‖ := by
    simp [B,abs_of_nonneg (show 0 ≤ max 1 C from le_trans zero_le_one (le_max_left _ _))]
  have hlo := (le_max_left 1 C).trans hb.le
  refine ⟨B,norm_pos_iff.mp (zero_lt_one.trans_le hlo),?_⟩
  intro q hq
  have h : energy (coords q) ≤ ‖B‖^2 :=
    (hC (mem_image_of_mem _ hq)).trans ((le_max_right _ _).trans
      (hb.le.trans (le_self_pow₀ hlo (by decide : (2:ℕ) ≠ 0))))
  rw [embed_energy]
  constructor
  · exact le_add_of_nonneg_right (energy_nonneg _)
  · linarith
end EAC.ResultI
end
