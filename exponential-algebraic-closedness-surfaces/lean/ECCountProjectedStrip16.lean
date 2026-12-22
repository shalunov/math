module
public import ECCountUniformCurveArea16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Wronskian16
variable {p n b k:ℕ}{V:Set (Point n)}{w:WeightedContact V}
variable {ε:ℝ}{U:Set (ℂ×Vec 2)}{O:Set (Vec 3)}{H:Rows b n}{L:ℕ}{c a:Fin b→Fin p}
variable {F:Fin k→MvPolynomial (Vars p 3 n b) ℂ}{G:MvPolynomial (Vars p 3 n b) ℂ}{B:ℕ}
def centerRect (z:ℂ) (r s:ℝ):Set ℂ:=Complex.measurableEquivRealProd ⁻¹' (Icc (z.re-r) (z.re+r) ×ˢ Icc (z.im-s) (z.im+s))
theorem centerRect_meas (z:ℂ) (r s:ℝ):MeasurableSet (centerRect z r s):=Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
theorem centerRect_vol (z:ℂ) (r s:ℝ):volume (centerRect z r s)=ENNReal.ofReal (2*r)*ENNReal.ofReal (2*s):=by
  rw [centerRect,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume:Measure ℝ).prod volume) (_ ×ˢ _)=_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  congr 2 <;> ring

structure ScaleParts {I:Type}(t:ℂ) (y:Vec 2) (q:Vec p) (χ:I→ℂ→Vec 3) (Ω parts:I→Set ℂ):Prop where
  nz:t≠0
  small:‖t‖≤1
  atBase:(t,y)∈U
  param:∀i,q (c i)=addMap H (restored w t y) i
  charts:CurveParts (cutRoot (jointPhysical w) H c a q F) χ Ω parts
  guards:∀i,∀z∈parts i,χ i z∈O ∧ (χ i z) 0=t ∧ (t,Fin.tail (χ i z))∈U ∧ dist (Fin.tail (χ i z)) y≤ε*‖t‖^L

variable {I:Type}[Countable I]{t:ℂ}{y:Vec 2}{q:Vec p}{χ:I→ℂ→Vec 3}{Ω parts:I→Set ℂ}
theorem coord_area {j:Fin 3}(cap:LocalAreaBudget w ε U O H L c a F G (fun z _=>z j) B)
    (A:ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F) t y q χ Ω parts)
    (sm:∀i,ContDiffOn ℝ 1 (fun z=>χ i z j) (Ω i)) (z₀:ℂ) (r:ℝ)
    (inB:∀i,∀z∈parts i,‖χ i z j-z₀‖≤r):
    (∑'i,∫⁻v in parts i,ENNReal.ofReal |(fderiv ℝ (fun z=>χ i z j) v).det|)≤B*(ENNReal.ofReal (2*r))^2:=by
  have h:=cap t A.nz A.small y A.atBase q A.param χ Ω parts A.charts A.guards sm (centerRect z₀ r r) (centerRect_meas ..) (fun i z hz=>by
    have h:=inB i z hz
    have x:=abs_le.mp ((Complex.abs_re_le_norm (χ i z j-z₀)).trans h)
    have y:=abs_le.mp ((Complex.abs_im_le_norm (χ i z j-z₀)).trans h)
    change (z₀.re-r≤(χ i z j).re ∧ (χ i z j).re≤z₀.re+r) ∧ (z₀.im-r≤(χ i z j).im ∧ (χ i z j).im≤z₀.im+r)
    simp only [Complex.sub_re,Complex.sub_im] at x y
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
  simpa only [observeAt,Function.comp_def,centerRect_vol,pow_two] using h

theorem coord_arg_area {j:Fin 3}{A₀ K:ℂ}(cap:LocalAreaBudget w ε U O H L c a F G (anglePair j A₀ K) B)
    (A:ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F) t y q χ Ω parts)
    (obs : Vec 3→ℂ :=observeAt (jointPhysical w) H c a q G (anglePair j A₀ K))
    (eq:obs=observeAt (jointPhysical w) H c a q G (anglePair j A₀ K):=by rfl)
    (sm:∀i,ContDiffOn ℝ 1 (obs∘χ i) (Ω i)) (z₀ r:ℝ)
    (inB:∀i,∀z∈parts i,|(A₀*χ i z j).re-z₀|≤r):
    (∑'i,∫⁻v in parts i,ENNReal.ofReal |(fderiv ℝ (obs∘χ i) v).det|)≤B*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi)):=by
  subst obs
  apply (cap t A.nz A.small y A.atBase q A.param χ Ω parts A.charts A.guards sm (centerRect (z₀:ℂ) r Real.pi) (centerRect_meas ..) _).trans_eq
  · rw [centerRect_vol]
  · intro i z hz
    let d:=K*value (jointPhysical w) H c a q (χ i z) G
    have h:=abs_le.mp (inB i z hz)
    let l:ℝ:=(A₀*χ i z j).re
    have ee:((observeAt (jointPhysical w) H c a q G (anglePair j A₀ K)∘χ i) z)=⟨l,d.arg⟩:=by
      apply Complex.ext <;> simp [observeAt,anglePair,d,l,Function.comp_def]
    rw [ee]
    change (z₀-r≤l ∧ l≤z₀+r) ∧ (0-Real.pi≤d.arg ∧ d.arg≤0+Real.pi)
    simp only [zero_sub,zero_add];exact ⟨⟨by dsimp [l];linarith,by dsimp [l];linarith⟩,(Complex.neg_pi_lt_arg d).le,Complex.arg_le_pi d⟩
end EAC.ResultI.Weighted15
end
