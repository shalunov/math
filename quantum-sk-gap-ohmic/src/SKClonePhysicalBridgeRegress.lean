module
public import SKClonePhysicalBridgeWeightedScore
public import SKClonePhysicalBridgeGridMass
public import SKCloneBridgeEuclideanEnvelope
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset WithLp
open scoped ENNReal NNReal Classical BigOperators
namespace SK

theorem clone_bridge_prefix_coefficients_sum (n : ℕ) (a : ℕ→ℝ) :
    (∑ j : Fin (n+1),cloneBridgePrefixCoefficient n a j)=
      ((n:ℝ)+1)*(1-a n)+∑ i∈range n,(a (i+1)-a i)*((i:ℝ)+1) := by
  unfold cloneBridgePrefixCoefficient
  rw [Finset.sum_comm]
  have aux (i : Fin (n+1)) : (∑ j : Fin (n+1),
      (if j.val ≤ i.val then cloneBridgeNodeWeight n a i else 0)) =
       cloneBridgeNodeWeight n a i*((i.val:ℝ)+1) := by
    rw [← Finset.sum_filter]
    have h : (Finset.univ.filter fun j : Fin (n+1)=>j.val ≤ i.val)=Finset.Iic i := by ext; simp
    rw [h,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  simp_rw [aux]
  rw [Fin.sum_univ_castSucc]
  simp only [cloneBridgeNodeWeight,Fin.val_castSucc,Fin.is_lt,if_true,Fin.val_last,lt_self_iff_false,if_false]
  rw [Fin.sum_univ_eq_sum_range (fun i=>(a (i+1)-a i)*((i:ℝ)+1))]
  ring

theorem clone_bridge_grid_slope_eq_prefix_average (α : Measure ↥Band) (s q : ℝ)
    (k : ℕ) :
    let a := clockIndex k s
    let n := clockIndex k q-a-1
    let A := fun i=>slabMass α k (a+i)
    clonePhysicalBridgeGridSlope α s q k=
      (∑ j : Fin (n+1),cloneBridgePrefixCoefficient n A j)/((n:ℝ)+1) := by
  dsimp only
  rw [clone_bridge_prefix_coefficients_sum,add_div,Finset.sum_div]
  unfold clonePhysicalBridgeGridSlope
  rw [mul_div_cancel_left₀ _ (by positivity : (↑(clockIndex k q-clockIndex k s-1):ℝ)+1≠0)]

def cloneBridgeRegressionSlope (n : ℕ) (a : ℕ→ℝ) : ℝ :=
  (∑ j : Fin (n+1),cloneBridgePrefixCoefficient n a j)/((n:ℝ)+1)

private theorem clone_br_weight_translate
    {n : ℕ} (W : (Fin (n+1)→ℝ)→ℝ≥0∞) (hW : Measurable W)
    (A : EuclideanSpace ℝ (Fin (n+1))→ℝ) (hA : Measurable A) :
    ((cloneBridgeWhite (n+1)).withDensity W).map (A ∘ toLp 2) =
     ((stdGaussian (EuclideanSpace ℝ (Fin (n+1)))).withDensity (W ∘ ofLp)).map A := by
  have ht : Measurable (toLp 2 : (Fin (n+1)→ℝ)→EuclideanSpace ℝ (Fin (n+1))) :=
    (MeasurableEquiv.toLp 2 _).measurable
  have hf : Measurable (ofLp : EuclideanSpace ℝ (Fin (n+1))→(Fin (n+1)→ℝ)) :=
    (MeasurableEquiv.toLp 2 _).symm.measurable
  ext U hU
  rw [Measure.map_apply (hA.comp ht) hU,Measure.map_apply hA hU,withDensity_apply _ ((hA.comp ht) hU),
    withDensity_apply _ (hA hU),← map_pi_eq_stdGaussian]
  rw [← lintegral_indicator (hA hU),lintegral_map ((hW.comp hf).indicator (hA hU)) ht,
    ← lintegral_indicator ((hA.comp ht) hU)]
  apply lintegral_congr
  intro p
  by_cases hp : A (toLp 2 p)∈U
  · simp [Set.indicator_of_mem, hp]
  · simp [Set.indicator_of_notMem,hp]

set_option maxHeartbeats 2000000 in
/-- Exact white tape endpoint Gaussian and a uniform, decaying
density envelope from the original mesh's Stieltjes weights. -/
theorem clone_bridge_weighted_tape_endpoint_envelope (n : ℕ) (a : ℕ→ℝ)
    (ha : Monotone a) (ha₀ : 0≤a 0) (ha₁ : a n≤1)
    (r x C B δ : ℝ) (hC : 0≤C) (hδ : 0≤δ)
    (hSlope : δ≤cloneBridgeRegressionSlope n a) (hB : ((n:ℝ)+1)*r^2≤B)
    (W : (Fin (n+1)→ℝ)→ℝ≥0∞) (hW : Measurable W)
    (hEnvelope : ∀ p,W p≤ENNReal.ofReal (C*Real.exp (-|cloneBridgeWeightedPosition n a r x p|))) :
    ((cloneBridgeWhite (n+1)).withDensity W).map (fun p=>cloneBridgePosition r x p (n+1))≤
      (gaussianReal x (Real.toNNReal (((n:ℝ)+1)*r^2))).withDensity
        (fun z=>ENNReal.ofReal (C*Real.exp (-δ*|z|))*
          ENNReal.ofReal (2*Real.exp (|x|+B/2))) := by
  let E := EuclideanSpace ℝ (Fin (n+1))
  let v : E := toLp 2 (fun _=>r)
  let c : E := toLp 2 (fun i=>r*cloneBridgePrefixCoefficient n a i)
  let l := cloneBridgeRegressionSlope n a
  let d := (1-a 0)*x
  have hA : a 0≤1 := (ha (Nat.zero_le n)).trans ha₁
  have hpoint (i : Fin (n+1)) : cloneBridgePrefixCoefficient n a i∈Icc (0:ℝ) 1 :=
    ⟨(clone_bridge_prefix_coefficient_bounds ha ha₀ ha₁ i).1,
      (clone_bridge_prefix_coefficient_bounds ha ha₀ ha₁ i).2.trans (sub_le_self _ ha₀)⟩
  have hl0 : 0≤l := hδ.trans hSlope
  have hl1 : l≤1 := (div_le_one (by positivity)).mpr (by
    calc
      _ ≤ ∑ _ : Fin (n+1), (1:ℝ) := Finset.sum_le_sum (fun i _=>(hpoint i).2)
      _ = _ := by simp)
  have hv : ‖v‖^2=((n:ℝ)+1)*r^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v]
  have hdot : inner ℝ v c=l*‖v‖^2 := by
    rw [hv,PiLp.inner_apply]
    simp only [v,c,Real.inner_apply]
    dsimp [l,cloneBridgeRegressionSlope]
    have hcst : (↑n:ℝ)+1≠0 := by positivity
    field_simp
    rw [Finset.mul_sum]
  have hZ (p : Fin (n+1)→ℝ) : x+inner ℝ v (toLp 2 p)=cloneBridgePosition r x p (n+1) := by
    unfold cloneBridgePosition
    congr 1
    rw [PiLp.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ r (p i) = r*(if i.val < n+1 then p i else 0)
    rw [if_pos i.isLt,Real.inner_apply,mul_comm]
  have hS (p : E) : d+inner ℝ c p=cloneBridgeWeightedPosition n a r x (ofLp p) := by
    rw [clone_bridge_weighted_position_linear_coordinates,PiLp.inner_apply]
    change (1-a 0)*x+_=(1-a 0)*x+_
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (r*cloneBridgePrefixCoefficient n a i) (p i)=
      r*(cloneBridgePrefixCoefficient n a i*p i)
    rw [Real.inner_apply]
    ring
  have hRes : ‖c-l • v‖^2≤B := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin (n+1),r^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := hpoint i
        have e : |cloneBridgePrefixCoefficient n a i-l|≤1 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
        change (r*cloneBridgePrefixCoefficient n a i-l*r)^2≤r^2
        rw [show r*cloneBridgePrefixCoefficient n a i-l*r=r*(cloneBridgePrefixCoefficient n a i-l) by ring,mul_pow]
        apply mul_le_of_le_one_right (sq_nonneg _)
        have e' := (sq_le_sq₀ (abs_nonneg (cloneBridgePrefixCoefficient n a i-l))
          (show 0≤(1:ℝ) by norm_num)).mpr e
        simpa only [sq_abs,one_pow] using e' 
      _ = ((n:ℝ)+1)*r^2 := by simp
      _ ≤ B := hB
  have hOffset : |d-l*x|≤|x| := by
    rw [show d-l*x=(1-a 0-l)*x by dsimp [d]; ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hAff : Measurable (fun p : E=>x+inner ℝ v p) := by fun_prop
  simp_rw [← hZ]
  rw [show (fun p : Fin (n+1)→ℝ=>x+inner ℝ v (toLp 2 p))=
       (fun p : E=>x+inner ℝ v p)∘toLp 2 from rfl,
      clone_br_weight_translate W hW (fun p : E=>x+inner ℝ v p) hAff]
  have hf : Measurable (ofLp : E→(Fin (n+1)→ℝ)) := (MeasurableEquiv.toLp 2 _).symm.measurable
  refine (clone_std_gaussian_weighted_endpoint_envelope v c l x d C hl0 hC hdot
    (W∘ofLp) (hW.comp hf) (fun p=>by dsimp; rw [hS]; exact hEnvelope _)).trans ?_
  rw [hv]
  apply withDensity_mono
  apply ae_of_all
  intro z
  apply mul_le_mul'
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    linarith only [mul_le_mul_of_nonneg_right hSlope (abs_nonneg z)]
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    linarith only [hRes,hOffset]

end SK
end
end
#print axioms SK.clone_bridge_prefix_coefficients_sum
#print axioms SK.clone_bridge_grid_slope_eq_prefix_average
#print axioms SK.clone_bridge_weighted_tape_endpoint_envelope
