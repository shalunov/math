module
public import WeightedDiffuseCluster15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e r n:ℕ}

def polyDet (p:Fin e→MvPolynomial (Fin n) ℂ) (g:Vec e→Vec n) (v:Vec e):ℂ:=(fderiv ℂ (projected p g) v).det

theorem polyDet_local (p:Fin e→MvPolynomial (Fin n) ℂ) (v:Vec e) (f g:Vec e→Vec n) (h:f=ᶠ[𝓝 v]g):polyDet p f v=polyDet p g v:=by
  have eq:projected p f=ᶠ[𝓝 v]projected p g:=h.mono fun u hu=>congrArg (fun y j=>eval y (p j)) hu
  simp only [polyDet,eq.fderiv_eq]

def coeffForm (ψ:Vec n→ℂ) (p q:Fin e→MvPolynomial (Fin n) ℂ) (g:Vec e→Vec n) (v:Vec e):ℂ:=ψ (g v)*polyDet p g v*conj (polyDet q g v)

def cycleCoeff (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ):ℂ:=
  ∫u,frameTrace S π (coeffForm ψ p q) u

theorem coeffForm_integrable (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (p q:Fin e→MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) (cont:Continuous ψ) (hs:HasCompactSupport ψ):
    Integrable (frameTrace S π (coeffForm ψ p q)) volume:=by
  let K:=tsupport ψ
  obtain ⟨M,b⟩:=hs.exists_bound_of_continuousOn cont.continuousOn
  let N:=mask K (fun g v=>bankJac p g v*bankJac q g v)
  let c:=ENNReal.ofReal (max 0 M)
  have me:AEMeasurable (frameTrace S π (coeffForm ψ p q)) volume:=by
    apply frameTrace_meas
    · intro v f g h;simp only [coeffForm,h.self_of_nhds,polyDet_local p v f g h,polyDet_local q v f g h]
    intro B i j
    let a:B.Index:=⟨i,j⟩
    have jac (p:Fin e→MvPolynomial (Fin n) ℂ):ContinuousOn (polyDet p (B.g i j)) (B.Ω i):=
      ContinuousLinearMap.continuous_det.comp_continuousOn ((contDiffOn_pi.mpr (fun k=>holomorphic_projection_smooth (B.graphs.1 a) (p k))).continuousOn_fderiv_of_isOpen (B.opn i) le_rfl)
    exact (((cont.comp_continuousOn (B.graphs.1 a).continuousOn).mul (jac p)).mul (Complex.continuous_conj.comp_continuousOn (jac q)) |>.mono (B.sub i)).aemeasurable (B.measurable i)
  have bd (g:Vec e→Vec n) (v:Vec e):‖coeffForm ψ p q g v‖ₑ≤c*N g v:=by
    by_cases h:g v∈K
    · change _≤c*(if g v∈K then bankJac p g v*bankJac q g v else 0)
      rw [if_pos h]
      change _≤ENNReal.ofReal (max 0 M)*(ENNReal.ofReal ‖polyDet p g v‖*ENNReal.ofReal ‖polyDet q g v‖)
      simp only [←ofReal_norm,coeffForm,norm_mul,Complex.norm_conj]
      rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (le_max_left ..)]
      apply ENNReal.ofReal_le_ofReal;rw [←mul_assoc];gcongr;exact (b _ h).trans (le_max_right ..)
    · simp [coeffForm,show ψ (g v)=0 from image_eq_zero_of_notMem_tsupport h]
  have dom (u:Vec e):‖frameTrace S π (coeffForm ψ p q) u‖ₑ≤c*frameTrace S π N u:=by
    simpa using trace_enorm_sum (I:=Unit) S π (coeffForm ψ p q) (fun _=>N) c (fun g v _=>by simpa using bd g v) u
  refine ⟨me.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine (lintegral_mono dom).trans_lt ?_
  rw [lintegral_const_mul' c _ (show c≠⊤ from ENNReal.ofReal_ne_top)]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (trace_pair_finite S pr up π K hs p q)).lt_top

theorem cycleCoeff_conj (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ):
    conj (cycleCoeff S π p q ψ)=cycleCoeff S π q p (fun y=>conj (ψ y)):=by
  unfold cycleCoeff;rw [←integral_conj];apply integral_congr_ae;apply ae_of_all;intro u
  by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h,map_sum];apply Finset.sum_congr rfl;intro j _
    simp only [coeffForm,map_mul,Complex.conj_conj];ring
  · simp [frameTrace,h]

end EAC.ResultI.Weighted15
end
