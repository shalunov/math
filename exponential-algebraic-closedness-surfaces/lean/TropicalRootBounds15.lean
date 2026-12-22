module
public import TropicalAnalyticRoots15
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15
def radius (z:ℂ):ℝ:=max 1 ‖z‖
def Growth (f:ℂ→ℂ):Prop:=∃D:ℕ,∃C:ℝ,0≤C ∧ ∀z,‖f z‖≤ C*radius z^D
theorem radius_one (z:ℂ):1≤radius z:=le_max_left ..
theorem poly_growth (P:Polynomial ℂ):Growth (fun z=>P.eval z):=by
  let S:=Finset.range (P.natDegree+1)
  refine ⟨P.natDegree,∑i∈S,‖P.coeff i‖,Finset.sum_nonneg (fun i _=>norm_nonneg _),?_⟩
  intro z;change ‖P.eval z‖≤_;rw [eval_eq_sum_range,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro i hi
  rw [norm_mul,norm_pow]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖z‖) _).trans (pow_le_pow_right₀ (radius_one _) (by simpa [S] using hi))

theorem growth_finite {ι:Type} [Fintype ι] (f:ι→ℂ→ℂ) (h:∀i,Growth (f i)):
    ∃D:ℕ,∃C:ℝ,0≤C ∧ ∀i z,‖f i z‖≤C*radius z^D:=by
  classical
  choose d c nn cap using h
  let D:=Finset.univ.sup d
  let C:=∑i,c i
  refine ⟨D,C,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro i z;apply (cap i z).trans
  apply mul_le_mul ?_ ?_ (pow_nonneg (zero_le_one.trans (radius_one _)) _) (Finset.sum_nonneg (fun i _=>nn i))
  · exact Finset.single_le_sum (fun j _=>nn j) (Finset.mem_univ i)
  · exact pow_le_pow_right₀ (radius_one _) (Finset.le_sup (Finset.mem_univ i))

theorem root_growth (P:PlaneEq) (mon:P.Monic):
    ∃D:ℕ,∃C:ℝ,1≤C ∧ ∀z y,(slice P z).eval y=0 → ‖y‖≤ C*radius z^D:=by
  obtain ⟨D,C,nn,cap⟩:=growth_finite (fun i:Fin P.natDegree=>fun z=>(P.coeff i.val).eval z)
    (fun i=>poly_growth _)
  refine ⟨D,C+1,by linarith,?_⟩
  intro z y hy
  let Q:=slice P z
  have qm:Q.Monic:=mon.map _
  have h:‖y‖₊<Q.cauchyBound:=IsRoot.norm_lt_cauchyBound qm.ne_zero hy
  have deg:Q.natDegree=P.natDegree:=mon.natDegree_map _
  let v:=C*radius z^D
  have vn:0≤v:=mul_nonneg nn (pow_nonneg (zero_le_one.trans (radius_one _)) _)
  have sup: (Finset.range Q.natDegree).sup (fun i=>‖Q.coeff i‖₊)≤ v.toNNReal:=by
    apply Finset.sup_le;intro i hi
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ vn];change ‖(slice P z).coeff i‖≤v
    rw [slice,coeff_map];exact cap ⟨i,by simpa [deg] using hi⟩ z
  rw [cauchyBound,qm.leadingCoeff,nnnorm_one,div_one] at h
  have up:‖y‖₊ ≤ v.toNNReal+1:=h.le.trans (add_le_add sup le_rfl)
  have rr:=NNReal.coe_le_coe.mpr up
  change ‖y‖≤(v.toNNReal:ℝ)+1 at rr
  rw [Real.coe_toNNReal _ vn] at rr
  simpa only [add_mul,one_mul] using rr.trans (add_le_add le_rfl (one_le_pow₀ (radius_one z) (n:=D)))

theorem product_coeff_bound {ι:Type} (I:Finset ι) (g:ι→ℂ) {M:ℝ} (nn:0≤M)
    (cap:∀i∈I,‖g i‖≤M) (j:ℕ):
    ‖(∏i∈I,(X-C (g i))).coeff j‖≤(1+M)^I.card:=by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => by_cases h:j=0 <;> simp [h,coeff_one]
  | @insert i I ni ih =>
    let P:Polynomial ℂ:=∏i∈I,(X-C (g i))
    have hP (j):‖P.coeff j‖≤(1+M)^I.card:=ih (fun a ha=>cap a (Finset.mem_insert_of_mem ha)) j
    have hi:=cap i (Finset.mem_insert_self i I)
    rw [Finset.prod_insert ni,Finset.card_insert_of_notMem ni,pow_succ]
    cases j with
    | zero =>
      change ‖((X-C (g i))*P).coeff 0‖≤_
      simp only [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg,norm_mul]
      calc ‖g i‖*‖P.coeff 0‖ ≤ M*(1+M)^I.card:=mul_le_mul hi (hP _) (norm_nonneg _) nn
           _≤(1+M)^I.card*(1+M):=by rw [mul_add,mul_one,mul_comm M];simp only [le_add_iff_nonneg_left];positivity
    | succ j =>
      change ‖((X-C (g i))*P).coeff (j+1)‖≤_
      rw [coeff_X_sub_C_mul]
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      calc ‖P.coeff j‖ + ‖g i‖*‖P.coeff (j+1)‖≤(1+M)^I.card+M*(1+M)^I.card:=add_le_add (hP _) (mul_le_mul hi (hP _) (norm_nonneg _) nn)
           _=(1+M)^I.card*(1+M):=by ring

end EAC.ResultI.StrictCone.Curve15
end
