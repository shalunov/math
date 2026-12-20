module

public import SKFockBareTime
public import SKFockActualStatic
public import SKFockCutoffRemoval

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal ENNReal

noncomputable def selfBathAxis (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ w, bareKernel x w ∂μ

theorem selfBathAxis_nonneg (μ : Measure ℝ) (hpos : ∀ᵐ w ∂μ, 0 < w)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ selfBathAxis μ x :=
  integral_nonneg_of_ae (hpos.mono fun w hw => bareKernel_pos x w hx hw)

theorem selfBathAxis_zero (μ : Measure ℝ) (hpos : ∀ᵐ w ∂μ, 0 < w) :
    selfBathAxis μ 0 = ∫ w, 2/w ∂μ :=
  integral_congr_ae (hpos.mono fun w hw => bareKernel_zero w hw)

theorem selfBathAxis_at_zero (μ : Measure ℝ) (hpos : ∀ᵐ w ∂μ, 0 < w)
    (hχ : Integrable (fun w => 2/w) μ) :
    Tendsto (fun n => selfBathAxis μ (zeroClock n)) atTop (𝓝 (selfBathAxis μ 0)) := by
  apply tendsto_integral_of_dominated_convergence (fun w => 2/w)
    (fun n => (show Measurable (bareKernel (zeroClock n)) by unfold bareKernel; fun_prop).aestronglyMeasurable) hχ
  · intro n
    filter_upwards [hpos] with w hw
    simpa only [Real.norm_of_nonneg (bareKernel_pos _ _ (zeroClock_pos n).le hw)] using
      (bareKernel_le _ _ (zeroClock_pos n).le hw)
  · filter_upwards [hpos] with w hw
    have hd := (tendsto_const_nhds (x := w^2)).add zeroClock_tendsto
    have hden : w^2 + 0 ≠ 0 := (show 0 < w^2+0 by positivity).ne'
    exact (tendsto_const_nhds (x := 2*w)).div hd hden

theorem selfBathAxis_at_infty (μ : Measure ℝ) (hpos : ∀ᵐ w ∂μ, 0 < w)
    (hχ : Integrable (fun w => 2/w) μ) : Tendsto (selfBathAxis μ) atTop (𝓝 0) := by
  suffices h : Tendsto (fun x => ∫ w, bareKernel x w ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by
    simp only [integral_zero] at h
    exact h
  refine tendsto_integral_filter_of_dominated_convergence (fun w : ℝ => 2/w) ?_ ?_ hχ ?_
  · exact Eventually.of_forall fun x =>
      (show Measurable (bareKernel x) by unfold bareKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    filter_upwards [hpos] with w hw
    simpa only [Real.norm_of_nonneg (bareKernel_pos _ _ hx hw)] using (bareKernel_le x w hx hw)
  · filter_upwards with w
    have ht : Tendsto (fun x : ℝ => w^2+x) atTop atTop :=
      tendsto_atTop.mpr (fun y => (eventually_ge_atTop (y-w^2)).mono fun x hx => by linarith)
    have h := (tendsto_const_nhds (x := 2*w)).mul (tendsto_inv_atTop_zero.comp ht)
    simpa only [mul_zero, bareKernel, div_eq_mul_inv, Function.comp_def] using h

theorem original_cutoff_static_mass (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hpos : ∀ᵐ w ∂σ, 0 < w) (S K : ℝ) (hS : 0 ≤ S) (hK : 0 < K)
    (hEq : S / (1+S*K) = ∫ w, w^2/(w^2+0) ∂σ) : σ.real univ ≤ 1/K := by
  have he : (∫ w, w^2/(w^2+0) ∂σ) = σ.real univ := by
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂σ := by
        apply integral_congr_ae
        filter_upwards [hpos] with w hw
        rw [add_zero, div_self (by positivity : w^2 ≠ 0)]
      _ = _ := by simp
  rw [← he, ← hEq]
  apply (div_le_div_iff₀ _ hK).mpr
  · linarith
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hS hK.le)

abbrev CutoffModes (n : ℕ) := Fin ((n+1)^2)

noncomputable def oscillatorCoupling (μ : Measure ℝ) (n : ℕ) (j : CutoffModes n) : ℝ :=
  Real.sqrt (cutoffWeight μ n j)

noncomputable def oscillatorLoading (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j : CutoffModes n, 2 * cutoffGrid n j * (oscillatorCoupling μ n j)^2 / ((cutoffGrid n j)^2+x)

/-- The actual ground frame of the exact finite oscillator cutoff. There is
no prior passivity, Schur, Stieltjes, scalar or moment assumption in the packet. -/
structure CutoffGround (μ : Measure ℝ) (Γ : ℝ) (n : ℕ) where
  I : Type
  basis : HilbertBasis I ℝ (Fock (CutoffModes n))
  energy : I → ℝ
  vec : I → bathDomain (cutoffGrid n)
  vec_exact : ∀ i, (vec i : Fock (CutoffModes n)) = basis i
  eigen : ∀ i, coupled (cutoffGrid n) (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) (vec i) = energy i • basis i
  i₀ : I
  minimizing : ∀ i, energy i₀ ≤ energy i

noncomputable def CutoffGround.axis {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : ℝ → ℝ :=
  axisCross (fun i => b.energy i-b.energy b.i₀)
    (fun i => fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none b.i₀ i)
    (fun i => fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none b.i₀ i)

theorem CutoffGround.axis_nonneg {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ b.axis x := by
  apply tsum_nonneg
  intro i
  have hw := sub_nonneg.mpr (b.minimizing i)
  rw [mul_assoc (2 * (b.energy i - b.energy b.i₀)), ← pow_two]
  positivity

/-- Complete analytic half of the paper's exact canonical infinite oscillator
removal. Sole model-matching input: the actual finite quantum spin axis
converges to the canonical spectral line at every strictly positive x.
Neither static cutoff spin convergence nor a uniform coupled susceptibility
bound is assumed. The existing ground theorem supplies the genuine frames. -/
theorem original_canonical_removal_of_positive_axis_match (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) (hχ : Integrable (fun w => 2/w) μ)
    (hχpos : 0 < ∫ w, 2/w ∂μ) (Γ : ℝ) (b : ∀ n, CutoffGround μ Γ n)
    (hMatch : ∀ x : ℝ, 0 < x →
      Tendsto (fun n => (b n).axis x) atTop (𝓝 (selfBathAxis μ x))) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      Transfer.Removal (fun _ : Unit => Passive.line μ) (Passive.line μ) (fun _ => σ) := by
  classical
  let K := oscillatorLoading μ
  let S := selfBathAxis μ
  let F (x : ℝ) := S x / (1+S x*S x)
  have hK (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n => K n x) atTop (𝓝 (S x)) :=
    (original_bare_cutoff_axis μ hpos hχ x hx).1
  have hS0 : 0 < S 0 := by dsimp [S]; rw [selfBathAxis_zero μ hpos]; exact hχpos
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hK 0 le_rfl).eventually
    (lt_mem_nhds (show S 0/2 < S 0 by linarith)))
  have existsSigma (n : ℕ) := actual_original_ground_stieltjes_static (cutoffGrid n)
    (cutoffGrid_pos n) Γ (oscillatorCoupling μ n) (b n).basis (b n).energy (b n).vec
    (b n).vec_exact (b n).eigen (b n).i₀ (b n).minimizing
  choose σ hσ hσpos hσrep using existsSigma
  let ρ (n : ℕ) : FiniteMeasure ℝ := ⟨σ (n+N), hσ (n+N)⟩
  let B : ℝ≥0 := Real.toNNReal (2 / S 0)
  have hMass (n : ℕ) : (ρ n).mass ≤ B := by
    have hKl : S 0/2 < K (n+N) 0 := hN _ (by omega)
    have hKp : 0 < K (n+N) 0 := (show 0 < S 0/2 by positivity).trans hKl
    have := hσ (n+N)
    have hl := original_cutoff_static_mass (σ (n+N)) (hσpos (n+N))
      ((b (n+N)).axis 0) (K (n+N) 0) ((b (n+N)).axis_nonneg 0 le_rfl)
      hKp (hσrep (n+N) 0 le_rfl)
    have hbound : 1/(K (n+N) 0) ≤ 2/S 0 := by
      rw [show 2 / S 0 = 1 / (S 0/2) by ring]
      exact one_div_le_one_div_of_le (by positivity) hKl.le
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    have he := congrArg ENNReal.toReal (FiniteMeasure.ennreal_mass (μ := ρ n))
    rw [ENNReal.coe_toReal] at he
    exact he.trans_le (hl.trans hbound)
  have hF (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => ∫ w, w^2/(w^2+x) ∂(ρ n : Measure ℝ)) atTop (𝓝 (F x)) := by
    have hD : 1+S x*S x ≠ 0 := (show 0 < 1+S x*S x by nlinarith [sq_nonneg (S x)]).ne'
    have hl := (hMatch x hx).div (tendsto_const_nhds.add ((hMatch x hx).mul (hK x hx.le))) hD
    refine (hl.comp (tendsto_add_atTop_nat N)).congr ?_
    intro n
    exact hσrep (n+N) x hx.le
  have hFinfty : Tendsto F atTop (𝓝 0) := by
    have h₀ := selfBathAxis_at_infty μ hpos hχ
    have hl := h₀.div (tendsto_const_nhds.add (h₀.mul h₀)) (by norm_num : (1 : ℝ)+0*0 ≠ 0)
    change Tendsto (fun x => S x / (1+S x*S x)) atTop (𝓝 (0/(1+(0:ℝ)*0))) at hl
    simpa only [mul_zero,add_zero,zero_div] using hl
  have hF₀ : Tendsto (fun n => F (zeroClock n)) atTop (𝓝 (F 0)) := by
    have ht := selfBathAxis_at_zero μ hpos hχ
    exact ht.div (tendsto_const_nhds.add (ht.mul ht))
      (show 1+S 0*S 0 ≠ 0 by nlinarith [sq_nonneg (S 0)])
  apply cutoff_removal_given_physical_limits ρ B hMass F hF hFinfty hF₀
  intro s
  have hi := bareLine_integrable μ hpos hχ
  have hAxis : Transfer.mc (Transfer.dm (Passive.line μ)) s = S (s^2) := by
    have hμ : μ ≠ 0 := by
      intro h
      simp [h] at hχpos
    rw [Transfer.mc, Transfer.dm_int (Passive.continuous_line ⟨hpos,hμ⟩).measurable (Passive.line_nn μ)]
    exact (Transfer.spectral_integral hpos hi).2.2 s
  rw [hAxis]

end SKFock

#print axioms SKFock.original_cutoff_static_mass
#print axioms SKFock.original_canonical_removal_of_positive_axis_match
