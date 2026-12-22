module
public import WeightedContactTubeScores16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
open StrictCone StrictCone.Freeze15
variable {n:ℕ}{V:Set (Point n)}
def physicalMixed (w:WeightedContact V)(ε:ℝ)(x:Vec 2):ℝ:=
  letI : Nonempty (Fin w.P.m):=⟨w.i⟩
  letI : Nonempty (Fin w.Q.m):=⟨w.l⟩
  (mixedLevi (potential (imaginary (rotRows w.P.row)) ε) (potential (imaginary (rotRows w.Q.row)) ε) (sheet w x)
     (fderiv ℂ (sheet w) x (axis 0)) (fderiv ℂ (sheet w) x (axis 1))).re
theorem physical_positive (w:WeightedContact V){v:Fin 2→ℝ}(vb:v∈w.box){U:Set (Vec 2)}(nb:U∈𝓝 (imagCenter v))
    (χ:Vec 2→ℝ)(plateau:∀ᶠx in 𝓝 (imagCenter v),1≤χ x):
    ∃b:ℝ,0<b ∧∀ᶠε:ℝ in 𝓝[>] 0,ENNReal.ofReal b≤∫⁻x in U,ENNReal.ofReal (χ x*physicalMixed w ε x):=by
  letI : Nonempty (Fin w.P.m):=⟨w.i⟩
  letI : Nonempty (Fin w.Q.m):=⟨w.l⟩
  obtain ⟨r,rp,C,rect⟩:=scores_near w v vb (inter_mem nb (show {x|1≤χ x}∈𝓝 (imagCenter v) from plateau))
  let a:=(Real.exp (-C)/(Fintype.card (Fin w.P.m):ℝ))^2
  let d:=(Real.exp (-C)/(Fintype.card (Fin w.Q.m):ℝ))^2
  have ap:0<a:=by dsimp [a];positivity
  have dp:0<d:=by dsimp [d];positivity
  let c:=a*d/4
  have cp:0<c:=by dsimp [c];positivity
  refine ⟨16*r^2*c,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rp)] with ε ep er
  have e0:0<ε:=ep;have e1:ε≤r:=(show ε<r from er).le
  have lc(x)(xm:x∈contactRect v r ε):c/ε^2≤χ x*physicalMixed w ε x:=by
    obtain ⟨⟨⟨_,one⟩,inO⟩,h₁,h₂,h₃,h₄⟩:=rect ε e0 e1 x xm
    have p:=mixed_one_pair (rotRows w.P.row) (rotRows w.Q.row) e0 e0 (sheet w x)
      (fderiv ℂ (sheet w) x (axis 0)) (fderiv ℂ (sheet w) x (axis 1)) w.i w.j w.l w.r C C
      (by simpa only [rot_read] using h₁) (by simpa only [rot_read] using h₂) (by simpa only [rot_read] using h₃) (by simpa only [rot_read] using h₄)
    rw [physical_minor w inO] at p
    have low:c/ε^2≤physicalMixed w ε x:=by
      change (a/(2*ε))*(d/(2*ε))*‖(-1:ℂ)‖^2≤physicalMixed w ε x at p
      simp only [norm_neg,norm_one,one_pow,mul_one] at p
      refine le_trans (le_of_eq ?_) p
      dsimp [c];field_simp;ring
    exact low.trans (le_mul_of_one_le_left ((div_pos cp (sq_pos_of_pos e0)).le.trans low) one)
  have subset:contactRect v r ε ⊆U:=fun x hx=>(rect ε e0 e1 x hx).1.1.1
  have meas:MeasurableSet (contactRect v r ε):=MeasurableSet.pi (to_countable _) (fun j _=>Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc))
  have low:=setLIntegral_mono' (μ:=volume) meas (fun x h=>ENNReal.ofReal_le_ofReal (lc x h))
  rw [lintegral_const,Measure.restrict_apply_univ,rect_measure] at low
  apply le_trans _ (low.trans (lintegral_mono_set subset))
  rw [←ENNReal.ofReal_mul (by positivity:0≤2*ε),←ENNReal.ofReal_pow (by positivity:0≤2*ε*(2*r)),←ENNReal.ofReal_mul (by positivity:0≤c/ε^2)]
  apply ENNReal.ofReal_le_ofReal;apply le_of_eq;field_simp;ring
end EAC.ResultI.Weighted15.Fan
end
