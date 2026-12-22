module
public import ECCountSmoothTransfer16
public import StrictFastSmoothGain16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1120000
open Set Filter Topology Metric Real Function MeasureTheory
open scoped Classical ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open StrictCone StrictCone.Freeze15 Block16
variable {n b:ℕ}{V:Set (Point n)}
theorem tracked_newton {J:Type}[Fintype J][Nonempty J](w:WeightedContact V)(row:J→Row n)
    (e:Fin b↪Fin n)(wt:∀j,scaleWeights w (e j)=w.b)(S:Finset (Row b))(ne:S.Nonempty)
    (eq:Set.range row=extendRow e '' (↑S:Set (Row b))){T:Set Plane}(tc:IsCompact T)(toO:∀p∈T,pairVec p∈w.O):
    ∀δ>0,∀ᶠY:ℝ in atTop,∀p∈T,|sourceHeight w (selectRows e*w.U) S ne Y p-principalHeight w row p|≤δ:=by
  let Z:=pairVec '' T
  have cm:IsCompact Z:=tc.image (show Continuous pairVec from vecPair.continuous)
  have subs:Z⊆w.O:=by rintro _ ⟨p,pm,rfl⟩;exact toO p pm
  have cv:=original_height_uniform w e w.b wt S ne Z cm subs
  intro δ dp
  have near:=tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ) |>.eventually (Metric.tendstoUniformlyOn_iff.mp cv δ dp)
  filter_upwards [near] with Y hy p pm
  have hh:=(hy (pairVec p) (mem_image_of_mem _ pm)).le
  change |_-Finset.univ.sup' _ _|≤δ
  rw [←printed_max w row e S ne eq (pairVec p)]
  rw [Real.dist_eq,abs_sub_comm] at hh
  simpa only [sourceHeight,chartClock,inv_inv] using hh
theorem floor_tested {f g:ℂ→Vec 2→ℂ}(w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)
    {U:Set Plane}(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ)
    (mass:originalMassLimit w C S ne f g U B χ){a:ℝ}(ap:0<a)
    (floor:∀ᶠY:ℝ in atTop,a≤act (B Y) (sourceHeight w C S ne Y) χ/Y^w.a):
    ∃k>0,∀ᶠY:ℝ in atTop,ENNReal.ofReal (k*(Y^w.a*Y^w.b))≤
     fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x)):=by
  let Z(Y:ℝ):=fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x))
  let I(Y:ℝ):=act (B Y) (sourceHeight w C S ne Y) χ
  change Tendsto (fun Y:ℝ=>((2*Real.pi)*(Z Y).toReal/Y^w.b-I Y)/Y^w.a) atTop (𝓝 0) at mass
  refine ⟨a/(4*Real.pi),by positivity,?_⟩
  filter_upwards [mass.eventually (eventually_gt_nhds (show -(a/2)<0 by linarith)),floor,eventually_gt_atTop (0:ℝ)] with Y lo fl yp
  have posA:=pow_pos yp w.a;have posD:=pow_pos yp w.b
  have lim:-(a/2)*Y^w.a<(2*Real.pi)*(Z Y).toReal/Y^w.b-I Y:=(lt_div_iff₀ posA).mp lo
  have low:a*Y^w.a≤I Y:=(le_div_iff₀ posA).mp fl
  have left:(a/2)*Y^w.a*Y^w.b≤(2*Real.pi)*(Z Y).toReal:= (le_div_iff₀ posD).mp (by linarith)
  apply le_trans (b:=ENNReal.ofReal (Z Y).toReal) _ ENNReal.ofReal_toReal_le;apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<4*Real.pi)];nlinarith
theorem select_gain (h f:Plane→ℝ)(χ:Plane→ℝ)(c:ℂ){T:Set Plane}{l a:ℝ}(lp:0≤l)(ap:0<a)
    (gain:∀ᶠτ:ℝ in 𝓝[>]0,∃Q:Plane→ℝ,ContDiff ℝ ∞ Q∧(∀x∈T,|Q x-f x|≤τ*l)∧
     a≤∑j:Fin 4,∫x:Plane,h x*curveLevi (fun z=>Q z*coeff c χ z j) x (-(steps c j),1)):
    ∀δ>0,∃Q:Plane→ℝ,ContDiff ℝ ∞ Q∧(∀x∈T,|Q x-f x|≤δ)∧
      a/(2*Real.pi)≤∑j:Fin 4,limitAct h (steps c j) (fun z=>Q z*coeff c χ z j):=by
  intro δ dp
  have tp:0<δ/(l+1):=by positivity
  obtain ⟨τ,⟨Q,qs,near,lower⟩,small⟩:=(gain.and (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (f:=id) (s:=Ioi (0:ℝ)) (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin |>.mono_right nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds tp))).exists
  refine ⟨Q,qs,fun x xm=>(near x xm).trans ?_,?_⟩
  · have c':0<l+1:=by linarith
    have q:δ/(l+1)*(l+1)=δ:=div_mul_cancel₀ _ c'.ne'
    nlinarith [mul_le_mul_of_nonneg_right (show τ≤δ/(l+1) from small.le) lp,
      mul_le_mul_of_nonneg_left (show l≤l+1 by linarith) tp.le]
  · unfold limitAct;rw [←Finset.sum_div];exact div_le_div_of_nonneg_right lower (by positivity)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
