module
public import WeightedExponentialMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {e:ℕ}

theorem collapsed_generic_global (A:Finset (Fin e)) (q:MvPolynomial (Fin e) ℂ) (nq:q≠0):
    ∀ᵐ x:Vec e,eval (thin A 0 x) q≠0:=by
  have h (N:ℕ):∀ᵐ x:Vec e,x∈stripBox A N N 1→eval (thin A 0 x) q≠0:=
    (ae_restrict_iff' (stripBox_meas ..)).mp (collapsed_generic A N N q nq)
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨N,b⟩:=exists_nat_ge ‖x‖
  apply hx N
  intro i _
  have r:=abs_le.mp ((Complex.abs_re_le_norm (x i)).trans ((norm_le_pi_norm x i).trans b))
  have s:=abs_le.mp ((Complex.abs_im_le_norm (x i)).trans ((norm_le_pi_norm x i).trans b))
  simp [stripRect,r,s]

theorem laplace_scale {ε:ℝ} (ep:0<ε) (t:ℝ):laplace ε (ε*t)=ε⁻¹*laplace 1 t:=by
  unfold laplace;rw [abs_mul,abs_of_pos ep];field_simp [ep.ne']

theorem kernel_thin (R:ℝ) (A:Finset (Fin e)) {ε:ℝ} (ep:0<ε) (u:Vec e):
    kernel R A (fun _=>ε) (thin A ε u)=ε⁻¹^A.card*kernel R A (fun _=>1) u:=by
  have fac (i:Fin e):kernelSlot R ε (decide (i∈A)) (thin A ε u i)=
      (if i∈A then ε⁻¹ else 1)*kernelSlot R 1 (decide (i∈A)) (u i):=by
    by_cases hi:i∈A
    · simp [kernelSlot,slot,thin,thinCoord,hi,laplace_scale ep,mul_left_comm]
    · simp [kernelSlot,slot,thin,thinCoord,hi]
  simp only [kernel,fac,Finset.prod_mul_distrib]
  simp

def kernelN (R:ℝ) (A:Finset (Fin e)) (ε:ℝ) (u:Vec e):ℝ≥0∞:=ENNReal.ofReal (kernel R A (fun _=>ε) u)

theorem kernelN_pull (R:ℝ) (A:Finset (Fin e)) {ε:ℝ} (ep:0<ε) (h:Vec e→ℝ≥0∞) (mh:Measurable h):
    (∫⁻y,kernelN R A ε y*h y)=(∫⁻x,kernelN R A 1 x*h (thin A ε x)):=by
  let c:ℝ≥0∞:=(ENNReal.ofReal ε⁻¹)^A.card
  have cn:c≠0:=pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ep))
  have ct:c≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have mk:Measurable (kernelN R A ε):=ENNReal.measurable_ofReal.comp (kernel_meas ..)
  have tc:Measurable (thin A ε):=((continuous_thin A).comp (continuous_const.prodMk continuous_id)).measurable
  have val (x:Vec e):kernelN R A ε (thin A ε x)=c*kernelN R A 1 x:=by
    simp only [kernelN,kernel_thin R A ep,ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ep.le) _),ENNReal.ofReal_pow (inv_nonneg.mpr ep.le),c]
  have eq:=lintegral_map (μ:=(volume:Measure (Vec e))) (mk.mul mh) tc
  change (∫⁻y,kernelN R A ε y*h y ∂(volume.map (thin A ε)))=∫⁻x,kernelN R A ε (thin A ε x)*h (thin A ε x) at eq
  rw [thin_measure A ep,lintegral_smul_measure] at eq
  simp only [val,mul_assoc] at eq
  rw [lintegral_const_mul' c _ ct] at eq
  change c*_=c*_ at eq
  have cancel:=congrArg (fun v:ℝ≥0∞=>c⁻¹*v) eq
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel cn ct,one_mul] using cancel

/-- Shrinking exponential wall kernels charge no proper algebraic target
in the joint limit with an independently shrinking exceptional tube. -/
theorem kernel_sublevel (R:ℝ) (rp:0≤R) (A:Finset (Fin e)) (q:MvPolynomial (Fin e) ℂ) (nq:q≠0)
    (ε δ:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)) (dl:Tendsto δ atTop (𝓝 0)):
    Tendsto (fun m=>∫⁻u,kernelN R A (ε m) u*({w:Vec e|‖eval w q‖≤δ m}.indicator (fun _=>1) u)) atTop (𝓝 0):=by
  let h:=fun m=>( {w:Vec e|‖eval w q‖≤δ m}).indicator (fun _=> (1:ℝ≥0∞))
  have mh m:Measurable (h m):=measurable_const.indicator (isClosed_le q.continuous_eval.norm continuous_const).measurableSet
  let F:=fun m (x:Vec e)=>kernelN R A 1 x*h m (thin A (ε m) x)
  have mk:Measurable (kernelN R A 1):=ENNReal.measurable_ofReal.comp (kernel_meas ..)
  have mf m:Measurable (F m):=mk.mul ((mh m).comp (((continuous_thin A).comp (continuous_const.prodMk continuous_id)).measurable))
  have bd m:F m≤ᵐ[volume] kernelN R A 1:=ae_of_all _ fun x=>by by_cases inb:‖eval (thin A (ε m) x) q‖≤δ m <;>simp [F,h,inb]
  have finite:(∫⁻u,kernelN R A 1 u)≠⊤:=by
    obtain ⟨ig,eq⟩:=kernel_mass R rp A (fun _=>1) (fun _=>zero_lt_one)
    rw [show (∫⁻u,kernelN R A 1 u)=_ from (ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ (kernel_nonneg R A _ (fun _=>zero_lt_one)))).symm]
    exact ENNReal.ofReal_ne_top
  have point:∀ᵐ x:Vec e,Tendsto (fun m=>F m x) atTop (𝓝 0):=by
    filter_upwards [collapsed_generic_global A q nq] with x hx
    have t:Tendsto (fun m=>thin A (ε m) x) atTop (𝓝 (thin A 0 x)):=((continuous_thin A).continuousAt.tendsto.comp (el.prodMk_nhds tendsto_const_nhds))
    have lt:=dl.eventually_lt ((q.continuous_eval.continuousAt.tendsto.comp t).norm) (norm_pos_iff.mpr hx)
    apply tendsto_const_nhds.congr';filter_upwards [lt] with m hm
    change δ m<‖eval (thin A (ε m) x) q‖ at hm
    simp [F,h,not_le.mpr hm]
  have fin:=tendsto_lintegral_of_dominated_convergence (kernelN R A 1) mf bd finite point
  change Tendsto (fun m=>∫⁻u,kernelN R A (ε m) u*h m u) _ _
  simpa only [fun m=>kernelN_pull R A (ep m) (h m) (mh m),lintegral_zero,F] using fin
end EAC.ResultI.Weighted15.Fan
end
