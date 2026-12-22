module
public import WeightedConeInterior15
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace EAC.ResultI.Weighted15

/-- The smoothed coefficient has uniformly positive mass in a true inverse
coordinate chart, including when the real sheet lies wholly on a proper
boundary face. The radius of the transverse tube is proportional to ε. -/
theorem detected_sheet {s d:ℕ} (σ:Set (Fin s→ℝ)) (ρ:(Fin s→ℝ)→(Fin d→ℝ)→ℝ≥0∞)
    (add:∀x∈σ,∀y∈σ,x+y∈σ) (scale:∀(a:ℝ),0<a→∀x∈σ,a • x∈σ)
    (inh:(interior σ).Nonempty) {R:ℝ} (rp:0<R) {m:ℝ≥0∞} (mp:0<m)
    (low:∀u n,‖u‖<R→‖n‖≤R→m≤ρ u n) (T:Vec d→(Fin s→ℝ))
    (sm:ContDiffAt ℝ 1 T 0) (contact:∀ᶠ w in 𝓝 (0:Vec d),T (thin Finset.univ 0 w)∈σ):
    ∃r>0,∃η>0,∃b:ℝ≥0∞,0<b ∧ ∀ε:ℝ,0<ε→ε≤1→
      b ≤ ∫⁻w in stripBox Finset.univ r η ε,coneCoefficient σ ρ ε (T w) (imPart w):=by
  obtain ⟨a,c,cp,ar,deep⟩:=cone_small_inner_ball σ scale inh rp
  obtain ⟨L,U,nh,lip⟩:=sm.exists_lipschitzOnWith
  let π:=thin (e:=d) Finset.univ 0
  have cπ:Continuous π:=(continuous_thin _).comp (continuous_const.prodMk continuous_id)
  have zπ:π 0=0:=by funext i;exact Complex.ext (by simp [π,thin,thinCoord]) (by simp [π,thin,thinCoord])
  have near:∀ᶠ w in 𝓝 (0:Vec d),w∈U ∧ π w∈U ∧ T (π w)∈σ:=by
    have tp:Tendsto π (𝓝 0) (𝓝 0):=by simpa only [zπ] using (cπ.continuousAt (x:=0)).tendsto
    exact (show ∀ᶠ x in 𝓝 (0:Vec d),x∈U from nh).and ((show ∀ᶠ x in 𝓝 (0:Vec d),π x∈U from tp nh).and contact)
  obtain ⟨h,hp,bU⟩:=Metric.mem_nhds_iff.mp near
  let r:=h/4
  let η:=min r (min R (c/((L:ℝ)+1)))
  have rr:0<r:=by dsimp [r];positivity
  have lpos:0<(L:ℝ)+1:=by positivity
  have eta:0<η:=lt_min rr (lt_min rp (div_pos cp lpos))
  have etar:η≤r:=min_le_left .. 
  have etaR:η≤R:=(min_le_right ..).trans (min_le_left ..)
  have ly:(L:ℝ)*η≤c:=by
    have le:η≤c/((L:ℝ)+1):=(min_le_right ..).trans (min_le_right ..)
    have e:=(le_div_iff₀ lpos).mp le
    nlinarith [eta.le]
  let k:=m*volume (ball (-a) c)
  let B:=stripBoxConst (e:=d) Finset.univ r η
  have kp:0<k:=pos_iff_ne_zero.mpr (mul_ne_zero mp.ne' (measure_ball_pos volume _ cp).ne')
  have bp:0<B:=by
    apply pos_iff_ne_zero.mpr;dsimp [B,stripBoxConst];apply Finset.prod_ne_zero_iff.mpr;intro i hi
    simp only [Finset.mem_univ,↓reduceIte];exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  refine ⟨r,rr,η,eta,k*B,pos_iff_ne_zero.mpr (mul_ne_zero kp.ne' bp.ne'),?_⟩
  intro ε ep e1
  let v (w:Vec d):=ε⁻¹ • (T w-T (π w))
  have coeff (w:Vec d) (hw:w∈stripBox Finset.univ r η ε):((ENNReal.ofReal ε)⁻¹)^d*k≤coneCoefficient σ ρ ε (T w) (imPart w):=by
    obtain ⟨ib,db⟩:=strip_im_bound r eta.le ep.le hw
    have bd:‖w‖≤r+η*ε:=by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
      have bounds:=hw i (mem_univ i)
      have hb:|(w i).re|≤r ∧ |(w i).im|≤η*ε:=by
        simp [stripRect] at bounds;simpa [abs_le] using And.intro (And.intro bounds.1.1 bounds.2.1) (And.intro bounds.1.2 bounds.2.2)
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hb.1 hb.2)
    have inside:w∈ball (0:Vec d) h:=by rw [mem_ball,dist_zero_right];dsimp [r] at *;nlinarith [mul_le_mul_of_nonneg_left e1 eta.le]
    obtain ⟨uW,uP,cone⟩:=bU inside
    have normlip:=lip.dist_le_mul w uW (π w) uP
    rw [dist_eq_norm,dist_eq_norm] at normlip
    have bv:‖v w‖≤c:=by
      change ‖ε⁻¹ • (T w-T (π w))‖≤c
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul,div_le_iff₀ ep]
      exact normlip.trans ((mul_le_mul_of_nonneg_left db L.coe_nonneg).trans (by nlinarith [mul_le_mul_of_nonneg_right ly ep.le]))
    have id:T (π w)+ε•v w=T w:=by simp [v,smul_smul,mul_inv_cancel₀ ep.ne']
    have h':=coneCoefficient_lower σ ρ add scale cp a ar deep low cone ep (v w) bv (imPart w)
      (ib.trans (mul_le_mul_of_nonneg_right etaR ep.le))
    rwa [id] at h'
  have est:=setLIntegral_mono' (μ:=volume) (stripBox_meas (e:=d) Finset.univ r η ε) coeff
  rw [lintegral_const,Measure.restrict_apply_univ,stripBox_volume _ _ eta.le] at est
  have id:((ENNReal.ofReal ε)⁻¹)^d*(ENNReal.ofReal ε)^d=1:=by rw [←mul_pow,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ep) ENNReal.ofReal_ne_top,one_pow]
  change _≤_ at est
  convert est using 1
  simp only [Finset.card_univ,Fintype.card_fin]
  change k*B=_
  calc
    k*B = (k*B)*(((ENNReal.ofReal ε)⁻¹)^d*(ENNReal.ofReal ε)^d):=by rw [id,mul_one]
    _ = _:=by ac_rfl
end EAC.ResultI.Weighted15
end
