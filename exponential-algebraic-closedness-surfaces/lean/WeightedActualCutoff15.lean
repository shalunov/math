module
public import WeightedDerivativeRow15
public import WeightedSupportedMixed15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure Matrix Module MvPolynomial
open scoped ComplexConjugate Classical ENNReal
namespace EAC.ResultI.Weighted15
open StrictCone (dZ axis cRad cRad_c1 cutoffRing)
variable {n r:ℕ}

theorem projected_cons (f:MvPolynomial (Fin n) ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) {d:ℕ} (g:Vec d→Vec n):
    projected (Fin.cons f p) g=rowHead (fun v=>eval (g v) f) (projected p g):=by
  funext x i;induction i using Fin.cases <;>simp [projected,rowHead]

def errDensity (ψ:Vec n→ℂ) (f:MvPolynomial (Fin n) ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (q:Fin (r+1)→MvPolynomial (Fin n) ℂ) (ε:ℝ) (g:Vec (r+1)→Vec n) (v:Vec (r+1)):ℂ:=
  ψ (g v)*graphBdry (fun x=>cRad ε (eval x f)) p q g v

theorem err_factor (ψ:Vec n→ℂ) (f:MvPolynomial (Fin n) ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (q:Fin (r+1)→MvPolynomial (Fin n) ℂ) (ε:ℝ) (g:Vec (r+1)→Vec n) (v:Vec (r+1)) (ag:AnalyticAt ℂ g v):
    errDensity ψ f p q ε g v=ψ (g v)*scalarDz (fderiv ℝ (cRad ε) (eval (g v) f))*
      (fderiv ℂ (projected (Fin.cons f p) g) v).det*conj (fderiv ℂ (projected q g) v).det:=by
  let h:Vec (r+1)→ℂ:=fun x=>eval (g x) f
  have dh:DifferentiableAt ℂ h v:=((evalAt_analytic f _).comp ag).differentiableAt
  change ψ (g v)*mixedBdry (cRad ε∘h) (projected p g) (projected q g) axis v=_
  rw [scalar_mixed _ _ _ _ _ _ ((cRad_c1 ε).differentiable one_ne_zero _) dh (projected_analytic p ag).differentiableAt,
    ←projected_cons,hVolume_axis,hVolume_axis]
  ring

theorem err_norm (ψ:Vec n→ℂ) (sm:Continuous ψ) (hs:HasCompactSupport ψ) (f:MvPolynomial (Fin n) ℂ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ):
    ∃C:ℝ,0≤C ∧ ∀(ε:ℝ),0<ε→∀(g:Vec (r+1)→Vec n) (v:Vec (r+1)),AnalyticAt ℂ g v→
      ‖errDensity ψ f p q ε g v‖ₑ≤ENNReal.ofReal (C/ε)*
        mask (tsupport ψ∩{x|‖eval x f‖≤2*ε}) (fun g v=>bankJac (Fin.cons f p) g v*bankJac q g v) g v:=by
  obtain ⟨A,an,bd⟩:=radial_scalar_bound
  obtain ⟨B,bb⟩:=hs.exists_bound_of_continuousOn sm.continuousOn
  let b:=max 0 B
  have bn:0≤b:=le_max_left _ _
  refine ⟨b*A,mul_nonneg bn an,fun ε ep g v ag=>?_⟩
  rw [err_factor _ _ _ _ _ _ _ ag]
  by_cases h:g v∈tsupport ψ∩{x|‖eval x f‖≤2*ε}
  · rw [mask,if_pos h]
    rw [←ofReal_norm]
    change _≤ENNReal.ofReal (b*A/ε)*(ENNReal.ofReal ‖(fderiv ℂ (projected (Fin.cons f p) g) v).det‖*ENNReal.ofReal ‖(fderiv ℂ (projected q g) v).det‖)
    rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (div_nonneg (mul_nonneg bn an) ep.le)]
    apply ENNReal.ofReal_le_ofReal;simp only [norm_mul,Complex.norm_conj]
    calc _≤b*(A/ε)*‖(fderiv ℂ (projected (Fin.cons f p) g) v).det‖*‖(fderiv ℂ (projected q g) v).det‖:=by
            gcongr
            · exact (bb _ h.1).trans (le_max_right _ _)
            · exact (bd ε ep _).1
         _=_:=by ring
  · rw [mask,if_neg h,mul_zero]
    by_cases hψ:g v∈tsupport ψ
    · have off:eval (g v) f∉cutoffRing ε:=fun z=>h ⟨hψ,z.2⟩
      simp [(bd ε ep _).2 off]
    · simp [image_eq_zero_of_notMem_tsupport hψ]

theorem trace_enorm_le {e:ℕ} (S:Set (Vec n)) (π:Vec n→Vec e)
    (L:(Vec e→Vec n)→Vec e→ℂ) (N:(Vec e→Vec n)→Vec e→ℝ≥0∞) (c:ℝ≥0∞)
    (h:∀g v,AnalyticAt ℂ g v→‖L g v‖ₑ≤c*N g v) (u:Vec e):
    ‖frameTrace S π L u‖ₑ≤c*frameTrace S π N u:=by
  unfold frameTrace;split
  · rename_i ha
    let F:=Classical.choice ha
    rw [Finset.mul_sum]
    exact (enorm_sum_le ..).trans (Finset.sum_le_sum (fun i _=>h _ _ (F.good.self_of_nhds.1 i)))
  · simp

theorem err_lintegral_lim (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1)) (π:Vec n→Vec (r+1))
    (ψ:Vec n→ℂ) (sm:Continuous ψ) (hs:HasCompactSupport ψ) (f:MvPolynomial (Fin n) ℂ) (nf:∃x∈S,eval x f≠0)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (ε:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun m=>∫⁻u,‖frameTrace S π (errDensity ψ f p q (ε m)) u‖ₑ) atTop (𝓝 0):=by
  let t:=fun m=>2*ε m
  have tp m:0<t m:=mul_pos (by norm_num) (ep m)
  have tl:Tendsto t atTop (𝓝 0):=by simpa [t] using el.const_mul 2
  let L:=fun g v=>bankJac (Fin.cons f p) g v*bankJac q g v
  let N:=fun m=>mask (tsupport ψ∩{x|‖eval x f‖≤t m}) L
  have z:Tendsto (fun m=>(ENNReal.ofReal (t m))⁻¹*(∫⁻u,frameTrace S π (N m) u)) atTop (𝓝 0):=
    traced_cutoff_error S pr up π (Fin.cons f p) q 0 nf (tsupport ψ) hs t tp tl
  obtain ⟨C,cn,bd⟩:=err_norm ψ sm hs f p q
  have lim:=ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (2*C)) z (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds (by simpa using lim) (fun _=>bot_le)
  intro m
  have eq:ENNReal.ofReal (C/ε m)=ENNReal.ofReal (2*C)*(ENNReal.ofReal (t m))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (tp m),←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2*C)]
    congr 1;dsimp [t];field_simp
  calc _≤∫⁻u,ENNReal.ofReal (C/ε m)*frameTrace S π (N m) u:=lintegral_mono (trace_enorm_le S π _ _ _ (bd _ (ep m)))
       _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,eq,mul_assoc];simp
end EAC.ResultI.Weighted15
end
