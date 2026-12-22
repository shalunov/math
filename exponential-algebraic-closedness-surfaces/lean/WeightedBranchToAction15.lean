module
public import WeightedFoldedTrace15
public import WeightedTimeGain15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Convert the moving-strip inequality into a literal lower bound on the
time-diagonal action of the singular cylinder, measured against the original
surface's regular-graph area measure. -/
theorem branch_to_action {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2) (bank:TraceBank S π)
    (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (B:J→Vec n→L[ℂ]ℂ) (L:Vec n→L[ℂ]ℂ) {q ε δ:ℝ} (qp:0<q) (ep:0<ε) (dp:0<δ)
    (f:Vec (n+1)→ℝ) (fc:Continuous f) (fk:HasCompactSupport f) (fn:∀x,0≤f x)
    (g:Vec n→ℝ) (gc:Continuous g) (gk:HasCompactSupport g) (gn:∀x,0≤g x) {D:ℝ} (dn:0≤D)
    (gain:∀x u v,D*g x*mixedVal (binary L) B q δ x u v≤∫t:ℂ,f (timePair t x)*tValue A a B 0 ε δ x u v t):
    D*(∫x,g x ∂bank.graphMeasure (chartMixed (binary L) B q δ))≤16*(leviAction (cylinder S) (cylProjection π)
      (fun _:Fin 1=>X 0) (fun _=>X 0) (fun x=>(f x:ℂ)) (wall (displace A a) ε) (wall (displace B 0) δ)).re:=by
  let μ:=bank.graphMeasure (chartMixed (binary L) B q δ)
  letI :IsFiniteMeasureOnCompacts μ:=⟨fun {K} kc=>by
    obtain ⟨M,mf,b⟩:=mixed_mass_finite S pr up (binary L) B K kc
    rw [show μ K=_ from bank.graphMeasure_apply _ K kc.measurableSet]
    exact (b π bank _ _ qp dp).trans_lt mf.lt_top⟩
  let F:=fun x=>(f x:ℂ)
  let H:=foldedTrace S π F A B a 0 ε δ
  let G:=fun u=>frameTrace S π (fun m z=>ENNReal.ofReal (g (m z))*chartMixed (binary L) B q δ m z) u
  obtain ⟨ii,ee⟩:=folded_trace pr up π A B a 0 ep dp F (Complex.continuous_ofReal.comp fc) (fk.comp_left (by simp : ((0:ℝ):ℂ)=0))
  let X:=fun x u v=>∫t:ℂ,f (timePair t x)*tValue A a B 0 ε δ x u v t
  have xn (x u v:Vec n):0≤X x u v:=integral_nonneg (fun t=>mul_nonneg (fn _) (mixed_nonneg _ _ ep dp ..))
  have cf (x u v:Vec n):(∫t:ℂ,F (timePair t x)*(tValue A a B 0 ε δ x u v t:ℂ))=(X x u v:ℂ):=by
    simp only [F,X,←Complex.ofReal_mul];exact integral_complex_ofReal
  have hn (v:Vec 2):0≤(H v).re:=by
    by_cases h:Nonempty (FiberFrame S π v)
    · simp only [H,foldedTrace,frameTrace,dif_pos h,cf,Complex.re_sum,Complex.ofReal_re];exact Finset.sum_nonneg fun _ _=>xn .. 
    · simp [H,foldedTrace,frameTrace,h]
  have low (v:Vec 2):ENNReal.ofReal D*G v≤ENNReal.ofReal (H v).re:=by
    by_cases h:Nonempty (FiberFrame S π v)
    · simp only [G,H,foldedTrace,frameTrace,dif_pos h,Finset.mul_sum,cf,Complex.re_sum,Complex.ofReal_re,
        ENNReal.ofReal_sum_of_nonneg (fun _ _=>xn ..)]
      apply Finset.sum_le_sum;intro j _
      rw [chartMixed,←ENNReal.ofReal_mul (gn _),←ENNReal.ofReal_mul dn]
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_assoc,mixedVal,X] using gain ((Classical.choice h).g j v) (fderiv ℂ ((Classical.choice h).g j) v (axis 0)) (fderiv ℂ ((Classical.choice h).g j) v (axis 1))
    · simp [G,H,foldedTrace,frameTrace,h]
  have eq:(∫⁻x,ENNReal.ofReal (g x) ∂μ)=∫⁻u,G u:=bank.graphMeasure_lintegral _ (chartMixed_local (binary L) B q δ) (chartMixed_bank_meas bank _ _ qp dp) _ (ENNReal.measurable_ofReal.comp gc.measurable)
  have le:ENNReal.ofReal (D*∫x,g x ∂μ)≤ENNReal.ofReal (∫u,(H u).re):=by
    rw [ENNReal.ofReal_mul dn,ofReal_integral_eq_lintegral_ofReal (gc.integrable_of_hasCompactSupport gk) (ae_of_all _ gn),eq,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ofReal_integral_eq_lintegral_ofReal (show Integrable (fun u=>(H u).re) volume from ii.re) (ae_of_all _ hn)]
    exact lintegral_mono low
  have z:=ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (mul_nonneg dn (integral_nonneg gn)),ENNReal.toReal_ofReal (integral_nonneg hn)] at z
  have Re: (∫u,(H u).re)=(∫u,H u).re:=integral_re ii
  rw [Re,←ee] at z
  simpa only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] using z

end EAC.ResultI.Weighted15.Fan
end
