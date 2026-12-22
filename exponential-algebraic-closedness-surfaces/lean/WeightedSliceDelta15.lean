module
public import WeightedRealTime15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15

def lineMean (J:ℂ→ℂ) (y:ℝ):ℂ:=∫x:ℝ,J ⟨x,y⟩

theorem lineMean_cont {J:ℂ→ℂ} (jc:Continuous J) (jh:HasCompactSupport J):Continuous (lineMean J):=by
  let K:=Complex.re '' tsupport J
  have kc:IsCompact K:=jh.image Complex.continuous_re
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=K) kc
  · change ContinuousOn (fun p:ℝ×ℝ=>J ⟨p.2,p.1⟩) _;apply Continuous.continuousOn
    exact jc.comp (Complex.equivRealProdCLM.symm.continuous.comp continuous_swap)
  intro y x _ xn;exact image_eq_zero_of_notMem_tsupport (fun mem=>xn ⟨_,mem,rfl⟩)

theorem lineMean_compact {J:ℂ→ℂ} (jh:HasCompactSupport J):HasCompactSupport (lineMean J):=by
  let K:=Complex.im '' tsupport J
  apply HasCompactSupport.of_support_subset_isCompact (jh.image Complex.continuous_im);intro y hy
  by_contra out;apply hy
  apply integral_eq_zero_of_ae;apply ae_of_all;intro x
  exact image_eq_zero_of_notMem_tsupport (fun mem=>out ⟨⟨x,y⟩,mem,rfl⟩)

theorem disintegrate_time (J:ℂ→ℂ) (jc:Continuous J) (jh:HasCompactSupport J) (k:ℝ→ℝ) (kc:Continuous k):
    (∫t:ℂ,k t.im • J t)=∫y:ℝ,k y • lineMean J y:=by
  let F:=fun t:ℂ=>k t.im • J t
  have fh:HasCompactSupport F:=by
    apply HasCompactSupport.of_support_subset_isCompact jh;intro x hx;by_contra no;apply hx;change _ • J x=0;rw [image_eq_zero_of_notMem_tsupport no,smul_zero]
  have fc:Continuous F:=(kc.comp Complex.continuous_im).smul jc
  have int:Integrable F volume:=fc.integrable_of_hasCompactSupport fh
  let E:=Complex.measurableEquivRealProd
  have mp:=Complex.volume_preserving_equiv_real_prod.symm
  have ig:Integrable (fun p:ℝ×ℝ=>F (E.symm p)) (volume.prod volume):=mp.integrable_comp_of_integrable int
  calc _=∫p:ℝ×ℝ,F (E.symm p):=(mp.integral_comp' F).symm
       _=∫y:ℝ,∫x:ℝ,k y • J ⟨x,y⟩:=integral_prod_symm _ ig
       _=_:=by simp only [integral_smul,lineMean]

def thinKernel (φ:ℝ→ℝ) (ε y:ℝ):ℝ:=ε⁻¹*φ (y/ε)

theorem thin_limit (φ:ℝ→ℝ) (cont:Continuous φ) (int:Integrable φ volume) (unit:(∫v,φ v)=1)
    (J:ℂ→ℂ) (jc:Continuous J) (jh:HasCompactSupport J)
    (ε:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun m=>∫t:ℂ,thinKernel φ (ε m) t.im • J t) atTop (𝓝 (∫u:ℝ,J (u:ℂ))):=by
  let G:=lineMean J
  have gc:Continuous G:=lineMean_cont jc jh
  have gh:HasCompactSupport G:=lineMean_compact jh
  obtain ⟨M,bd⟩:=gh.exists_bound_of_continuousOn gc.continuousOn
  have bound (y):‖G y‖≤max 0 M:=by
    by_cases m:y∈tsupport G
    · exact (bd _ m).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport m,norm_zero];exact le_max_left ..
  let F:=fun (m:ℕ) (u:ℝ)=>φ u • G (ε m*u)
  have me (m):AEStronglyMeasurable (F m) volume:=(cont.smul (gc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have dlim:=tendsto_integral_of_dominated_convergence (fun u=>‖φ u‖*max 0 M) me (int.norm.mul_const _) (fun m=>ae_of_all _ (fun u=>by
      change ‖φ u • G (ε m*u)‖≤_;rw [norm_smul];exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)))
    (ae_of_all _ fun u=>show Tendsto (fun m=>F m u) atTop (𝓝 (φ u • G 0)) from (gc.continuousAt.tendsto.comp (by simpa using el.mul_const u)).const_smul _)
  have mass:(∫u:ℝ,φ u • G 0)=G 0:=by rw [integral_smul_const,unit,one_smul]
  rw [mass] at dlim
  apply dlim.congr;intro m
  rw [disintegrate_time J jc jh (thinKernel φ (ε m)) (continuous_const.mul (cont.comp (continuous_id.div_const _)))]
  let a:=ε m
  have an:a≠0:=(ep _).ne'
  calc _=a⁻¹ • (a • ∫u:ℝ,F m u):=by rw [inv_smul_smul₀ an]
       _=a⁻¹ • (∫y:ℝ,F m (y/a)):=by rw [Measure.integral_comp_div,abs_of_pos (ep m)]
       _= _:=by
         rw [←integral_smul];apply integral_congr_ae;apply ae_of_all;intro y
         change a⁻¹ • (φ (y/a) • G (a*(y/a)))=(_*_) • G y
         rw [show a*(y/a)=y from by field_simp,smul_smul]
end EAC.ResultI.Weighted15
end
