module

public import FrozenFeatureRateTail
public import Paper3.Narrow

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal Classical Topology

namespace Paper3.FrozenUpper

theorem signed_vertex_tail {n p : ℕ} (hn : 0<n) (y : Spin n) {A e : ℝ} (hA : 0<A)
    (he : e^2=1) :
    (disorder n p).real {g | n*A ≤ e*U g y} ≤ Real.exp (-(n*A^2)) := by
  let f (g : Couplings n p) := Real.exp ((2*A*e)*U g y)
  have hmgf : (∫ g, f g ∂disorder n p) = Real.exp (n*A^2) := by
    unfold f
    rw [potentialLaplace hn]
    congr 1
    rw [mul_pow,he]
    ring
  have hfi : Integrable f (disorder n p) :=
    Integrable.of_integral_ne_zero (hmgf.trans_ne (Real.exp_pos _).ne')
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hfi
    (Real.exp (2*n*A^2))
  have hm : (disorder n p).real {g | n*A ≤ e*U g y} ≤
      (disorder n p).real {g | Real.exp (2*n*A^2) ≤ f g} := by
    apply measureReal_mono
    · intro g hg
      rw [mem_setOf_eq] at hg ⊢
      unfold f
      rw [Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hg (show 0≤2*A by positivity)]
    · have : IsProbabilityMeasure (disorder n p) := by unfold disorder; infer_instance
      exact measure_ne_top _ _
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*n*A^2))
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
       _ ≤ _ := hh
       _ = _ := by rw [hmgf,← Real.exp_add]; congr 1; ring

theorem absolute_vertex_tail {n p : ℕ} (hn : 0<n) {A : ℝ} (hA : 0<A) :
    (disorder n p).real {g | ¬∀ y, |U g y|≤n*A} ≤
      2*Real.exp (n*(Real.log 2-A^2)) := by
  let E (y : Spin n) : Set (Couplings n p) := {g | n*A ≤ U g y} ∪ {g | n*A ≤ -U g y}
  have hE : {g : Couplings n p | ¬∀ y, |U g y|≤n*A} ⊆ ⋃ y, E y := by
    intro g hg
    push_neg at hg
    obtain ⟨y,hy⟩ := hg
    apply Set.mem_iUnion.2
    refine ⟨y,?_⟩
    by_cases h : 0≤ U g y
    · rw [abs_of_nonneg h] at hy
      exact Or.inl hy.le
    · rw [abs_of_nonpos (le_of_not_ge h)] at hy
      exact Or.inr hy.le
  have hbound (y : Spin n) : (disorder n p).real (E y) ≤ 2*Real.exp (-(n*A^2)) := by
    have hp := signed_vertex_tail (p:=p) hn y hA (e:=1) (by norm_num)
    have hm := signed_vertex_tail (p:=p) hn y hA (e:=(-1)) (by norm_num)
    simp only [one_mul, neg_one_mul] at hp hm
    exact (measureReal_union_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))
  have := (measureReal_mono (μ:=disorder n p) hE).trans
    ((measureReal_iUnion_fintype_le (μ:=disorder n p) E).trans (sum_le_sum fun y _ => hbound y))
  refine this.trans_eq ?_
  rw [sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ)^n = Real.exp (n*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  calc _ = 2*(Real.exp (n*Real.log 2)*Real.exp (-(n*A^2))) := by ring
       _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem absolute_energy_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (g : (n : ℕ) → Ω → Couplings n p)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) {A : ℝ} (hA : a<A) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ y, |U (g n ω) y| ≤ n*A := by
  have hA0 : 0<A := a_pos.trans hA
  have hc : 0<A^2-Real.log 2 := by rw [← a_sq]; nlinarith [a_pos]
  let c := (A^2-Real.log 2)/2
  have hc' : 0<c := half_pos hc
  let E (n : ℕ) := {g : Couplings n p | ¬∀ y : Spin n, |U g y|≤n*A}
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    have he : {g : Couplings n p | ∀ y : Spin n, |U g y|≤n*A} =
        ⋂ y : Spin n, {g | |U g y|≤n*A} := by ext; simp
    have h : MeasurableSet {g : Couplings n p | ∀ y : Spin n, |U g y|≤n*A} := by
      rw [he]
      exact MeasurableSet.iInter fun y => measurableSet_le
        ((continuous_apply y).comp continuous_U).measurable.norm measurable_const
    exact h.compl
  have he : ∀ᶠ n : ℕ in atTop, μ.real (g n ⁻¹' E n) ≤ Real.exp (n*(-c)) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*c) atTop atTop :=
      by simpa only [mul_comm] using
        (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc'
    filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (Real.log 2))] with n hn hn'
    have hm : μ.real (g n ⁻¹' E n) = (disorder n p).real (E n) := by
      rw [measureReal_def,measureReal_def,← (hg n).map_eq,Measure.map_apply (hg n).measurable (hEm n)]
    rw [hm]
    apply (absolute_vertex_tail hn hA0).trans
    have heq : 2*Real.exp (n*(Real.log 2-A^2)) =
        Real.exp (Real.log 2+n*(Real.log 2-A^2)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [heq,Real.exp_le_exp]
    dsimp [c] at *
    linarith
  have h := Cut.bc (fun n => g n ⁻¹' E n) (neg_lt_zero.mpr hc') he
  filter_upwards [h] with ω hω
  exact hω.mono (fun n hn => by simpa [E] using hn)

theorem sampled_defective_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p k : ℕ} (hk : 0<k) (g : (n : ℕ) → Ω → Couplings n p)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p))
    {L Γ A s u θ d eps : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hA : a<A) (hs : 0≤s)
    (hu : 0≤u) (hθ : 0<θ) (hθ' : θ≤1) (heps : 0<eps)
    (R : ℕ → ℕ) (hR : ∀ᶠ n : ℕ in atTop, 2*R n≤n)
    (hd : Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop (𝓝 d)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      Cut.piece L Γ (g n ω) (defective p L (R n) s) <
        Real.exp (n*(defectRate L Γ s A u d θ k+eps)) := by
  let E (n : ℕ) := {g0 : Couplings n p | (∀ y, |U g0 y|≤n*A) ∧
    Real.exp (n*(defectRate L Γ s A u ((R n:ℝ)/n) θ k+eps/2)) ≤
      Cut.piece L Γ g0 (defective p L (R n) s)}
  have hemeas (n : ℕ) : MeasurableSet (E n) := by
    have hv : MeasurableSet {g0 : Couplings n p | ∀ y : Spin n, |U g0 y|≤n*A} := by
      have he : {g0 : Couplings n p | ∀ y : Spin n, |U g0 y|≤n*A} =
          ⋂ y : Spin n, {g0 | |U g0 y|≤n*A} := by ext; simp
      rw [he]
      exact MeasurableSet.iInter fun y => measurableSet_le
        ((continuous_apply y).comp continuous_U).measurable.norm measurable_const
    have hf : Measurable (fun g0 : Couplings n p => Cut.piece L Γ g0 (defective p L (R n) s)) := by
      unfold Cut.piece
      have hbfin : IsFiniteMeasure (bareN n L Γ) :=
        ⟨by rw [bareN_mass n hL.le hΓ]; exact ENNReal.ofReal_lt_top⟩
      exact (joint_exp n p L).stronglyMeasurable.integral_prod_left'.measurable
    exact hv.inter (measurableSet_le measurable_const hf)
  have hrate : ∀ᶠ n : ℕ in atTop, μ.real (g n ⁻¹' E n) ≤ Real.exp (n*(-(θ*(eps/2)))) := by
    filter_upwards [eventually_gt_atTop 0,hR] with n hn hr
    have hm : μ.real (g n ⁻¹' E n) = (disorder n p).real (E n) := by
      rw [measureReal_def,measureReal_def,← (hg n).map_eq,Measure.map_apply (hg n).measurable (hemeas n)]
    rw [hm, show (n:ℝ)*(-(θ*(eps/2))) = -((n:ℝ)*θ*(eps/2)) by ring]
    exact defective_rate_tail hn hk hL hΓ (a_pos.trans hA) hs hu hθ hθ' _ hr _
  have hf : Continuous (fun d => defectRate L Γ s A u d θ k) := by
    unfold defectRate
    exact ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const |>.add
      ((continuous_const.mul Cut.entropy_cont).div_const _)).add continuous_const
  have ht := ((hf.tendsto d).comp hd).eventually_lt_const
    (show defectRate L Γ s A u d θ k < defectRate L Γ s A u d θ k+eps/2 by linarith)
  have hev := Cut.bc (fun n => g n ⁻¹' E n) (neg_lt_zero.mpr (mul_pos hθ (half_pos heps))) hrate
  filter_upwards [hev, absolute_energy_ae g hg hA] with ω hω hωA
  filter_upwards [hω,hωA,ht] with n hn hna ht
  have hp : Cut.piece L Γ (g n ω) (defective p L (R n) s) <
      Real.exp (n*(defectRate L Γ s A u ((R n:ℝ)/n) θ k+eps/2)) := by
    apply lt_of_not_ge
    exact fun h => hn ⟨hna,h⟩
  apply hp.trans_le (Real.exp_le_exp.mpr _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp only [Function.comp_apply] at ht
  linarith

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.sampled_defective_ae
#print axioms Paper3.FrozenUpper.absolute_vertex_tail
#print axioms Paper3.FrozenUpper.absolute_energy_ae
