module
public import StrictFullCutoffIntegral15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
variable {d m:ℕ}
theorem relative_radial_bound :
    ∃A:ℝ,0≤A ∧ ∀e:ℝ,0<e→∀z v:ℂ,z≠0→
      ‖fderiv ℝ (cRad e) z v‖ ≤ A*(‖v‖/‖z‖):=by
  obtain ⟨A,pos,b⟩:=radialCut_uniform
  refine ⟨2*A,by positivity,?_⟩
  intro e ep z v nz
  rw [cRad_fderiv,Complex.norm_real]
  by_cases hr:z∈cutoffRing e
  · apply (b e ep z v).trans
    rw [←mul_div_assoc,div_le_div_iff₀ ep (norm_pos_iff.mpr nz)]
    calc
      A*‖v‖*‖z‖ ≤ A*‖v‖*(2*e):=by gcongr;exact hr.2
      _= _:=by ring
  · rw [radialCut_fderiv_outside ep z hr];simp;positivity

theorem scalar_pullback_bound :
    ∃A:ℝ,0≤A ∧ ∀e:ℝ,0<e→∀(g:Vec d→ℂ) t v,DifferentiableAt ℂ g t→g t≠0→
      ‖dZ (cRad e ∘ g) t v‖≤A*‖fderiv ℂ g t v/g t‖:=by
  obtain ⟨A,pos,b⟩:=relative_radial_bound
  refine ⟨A,pos,?_⟩
  intro e ep g t v dg nz
  let L:=fderiv ℂ g t
  have h: fderiv ℝ (cRad e ∘ g) t=(fderiv ℝ (cRad e) (g t)).comp (L.restrictScalars ℝ):=
    (((cRad_c1 e).differentiable (by simp) _).hasFDerivAt.comp t (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [dZ,h,norm_div,norm_div]
  change ‖fderiv ℝ (cRad e) (g t) (L v)-Complex.I*fderiv ℝ (cRad e) (g t) (L (Complex.I •v))‖ / ‖(2:ℂ)‖ ≤ _
  rw [map_smul,smul_eq_mul,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  have h1:=b e ep (g t) (L v) nz
  have h2:=b e ep (g t) (Complex.I*L v) nz
  rw [norm_mul,Complex.norm_I,one_mul] at h2
  linarith

theorem finite_pullback_bound :
    ∃A:ℝ,0≤A ∧ ∀e:ℝ,0<e→∀(g:Fin m→Vec d→ℂ) t v,(∀i,DifferentiableAt ℂ (g i) t)→
      (∀i,g i t≠0)→‖dZ (fun x=>wholeCut e (fun i=>g i x)) t v‖≤∑i,A*‖fderiv ℂ (g i) t v/g i t‖:=by
  classical
  obtain ⟨A,pos,b⟩:=scalar_pullback_bound (d:=d)
  refine ⟨A,pos,?_⟩
  intro e ep g t v dg nz
  have bd (s:Finset (Fin m)):‖dZ (fun x=>∏i∈s,cRad e (g i x)) t v‖≤∑i∈s,A*‖fderiv ℂ (g i) t v/g i t‖:=by
    induction s using Finset.induction_on with
    | empty=>simp [dZ]
    | insert i s no ih=>
      simp only [Finset.prod_insert no,Finset.sum_insert no]
      have diff (k:Fin m):DifferentiableAt ℝ (fun x=>cRad e (g k x)) t:=
        ((cRad_c1 e).differentiable (by simp) _).comp t ((dg k).restrictScalars ℝ)
      have one (k:Fin m):‖cRad e (g k t)‖≤1:=by
        simpa [cRad,abs_of_nonneg (radialCut_bounds e _).1] using (radialCut_bounds e (g k t)).2
      have dp : DifferentiableAt ℝ (fun x=>∏k∈s,cRad e (g k x)) t := by fun_prop (disch := exact diff _)
      rw [dZ_mul _ (diff i) dp]
      apply (norm_add_le ..).trans
      simp only [norm_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (by
        rw [norm_prod];exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun k _=>one k))).trans (b e ep _ t v (dg i) (nz i)))
        ((mul_le_of_le_one_left (norm_nonneg _) (one i)).trans ih)
  exact bd Finset.univ

/-- Every meromorphic mark, including the base discriminant and all reciprocal
marks used to cut off infinity, is allowed arbitrary signed monomial orders. -/
theorem normal_cut_bound (D:Rows m d) (a:Fin m→Vec d→ℂ) (an:∀i,AnalyticAt ℂ (a i) 0)
    (nz:∀i,a i 0≠0) (j:Fin d):∃K:ℝ,0≤K ∧ ∀ᶠ t in 𝓝 (0:Vec d), Torus t→∀e:ℝ,0<e→
      ‖t j‖ * ‖dZ (fun x=>wholeCut e (fun i=>chartMonomial D a i x)) t (axis j)‖ ≤ K:=by
  obtain ⟨A,nn,b⟩:=finite_pullback_bound (m:=m) (d:=d)
  let f (t:Vec d):=∑i,A*‖cornerJac D a t i j‖
  have c0 (i:Fin m):ContinuousAt (fun t=>cornerJac D a t i j) 0:=continuousAt_pi.mp (continuousAt_pi.mp (cornerJac_continuousAt D a an nz) i) j
  have c:ContinuousAt f 0:=by unfold f; fun_prop (disch := exact c0 _)
  refine ⟨max 0 (f 0+1),le_max_left ..,?_⟩
  filter_upwards [c.eventually_lt continuousAt_const (show f 0<f 0+1 by linarith),
    eventually_all.mpr (fun i=>(an i).eventually_analyticAt),
    eventually_all.mpr (fun i=>(an i).continuousAt.tendsto.eventually_ne (nz i))] with t small an' nz'
  intro ht e ep
  let g:=chartMonomial D a
  have dg (i:Fin m):DifferentiableAt ℂ (g i) t:=(chartMonomial_analytic D a t ht an' i).differentiableAt
  have nzg (i:Fin m):g i t ≠0:=mul_ne_zero (nz' i) (mon_torus D ht i)
  have eq (i:Fin m):t j*(fderiv ℂ (g i) t (axis j)/g i t)=cornerJac D a t i j:=by
    rw [←mul_div_assoc,←smul_eq_mul,←map_smul,t_axis]
    have h:=(dg i).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_toricLine t (axis j)) (toricLine_zero _ _).symm
    rw [←h.deriv]
    exact (cornerJac_actual D a t ht nz' (fun k=>(an' k).differentiableAt) i j).symm
  apply (mul_le_mul_of_nonneg_left (b e ep g t (axis j) dg nzg) (norm_nonneg _)).trans
  apply le_trans _ (small.le.trans (le_max_right ..))
  rw [Finset.mul_sum];unfold f
  apply Finset.sum_le_sum
  intro i _
  rw [←eq,norm_mul];apply le_of_eq;ring
end EAC.ResultI.StrictCone.Trace16
end
