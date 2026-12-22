module
public import StrictIntegerPhase16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ} {W:Set (Point n)}
theorem real_log_proper (hc:ClosedG W) (F:Space n→L[ℝ]Space d)
    (ker:∀w∈Trop W,F w=0→w=0):
    ∃C:ℝ,0<C ∧ ∀p∈W,‖logvec p.2‖≤C*(1+‖F (logvec p.2)‖):=by
  by_contra! bad
  choose p hp grow using (fun j:ℕ=>bad ((j:ℝ)+1) (show 0<(j:ℝ)+1 by positivity))
  let a:=fun j=>logvec (p j).2
  let b:=fun j=>‖a j‖⁻¹
  let v:=fun j=>b j • a j
  have ineq (j:ℕ):((j:ℝ)+1)*(1+‖F (a j)‖)<‖a j‖:=by
    exact grow j
  have g (j:ℕ):(j:ℝ)+1<‖a j‖:=by
    nlinarith [ineq j,mul_nonneg (show 0≤(j:ℝ)+1 by positivity) (norm_nonneg (F (a j)))]
  have ap (j):0<‖a j‖:=by linarith [g j,show 0≤(j:ℝ) by positivity]
  have onsphere (j):v j∈sphere 0 1:=by rw [mem_sphere_zero_iff_norm];simp [v,b,norm_smul,inv_mul_cancel₀ (ap j).ne']
  obtain ⟨w,ws,φ,mono,lim⟩:=(isCompact_sphere (0:WeightCone n) 1).tendsto_subseq onsphere
  have bz:Tendsto b atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j=>show (j:ℝ)≤‖a j‖ from by linarith [g j]) tendsto_natCast_atTop_atTop)
  have trop:=log_limit (p∘φ) (fun j=>hp _) (fun j=>hc.1 _ (hp _)) (b∘φ) (fun j=>inv_pos.mpr (ap _)) (bz.comp mono.tendsto_atTop) w lim
  have bd (j:ℕ):‖F (v j)‖≤1/((j:ℝ)+1):=by
    simp only [v,b,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    rw [←div_eq_inv_mul,div_le_div_iff₀ (ap j) (by positivity)]
    nlinarith [ineq j]
  have van:Tendsto (fun j=>F (v j)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) bd tendsto_one_div_add_atTop_nhds_zero_nat)
  have eq:=tendsto_nhds_unique (F.continuous.continuousAt.tendsto.comp lim) (van.comp mono.tendsto_atTop)
  have zw:=ker w trop eq
  simp [zw] at ws


theorem eventual_equi_proper (cl:ClosedG W) (F:Space n→L[ℝ]Space d) (ker:∀w∈Trop W,F w=0→w=0):
    ∃C:ℝ,0<C∧∀ᶠ G in 𝓝 F,∀p∈W,‖logvec p.2‖≤C*(1+‖G (logvec p.2)‖):=by
  obtain ⟨C,cp,bd⟩:=real_log_proper cl F ker
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds F (show 0<1/(2*C) by positivity)] with G hg p pw
  let u:=logvec p.2
  have e:‖(F-G) u‖≤(1/(2*C))*‖u‖:=((F-G).le_opNorm u).trans (mul_le_mul_of_nonneg_right (by rw [←dist_eq_norm'];exact (Metric.mem_ball.mp hg).le) (norm_nonneg _))
  have tri:‖F u‖≤‖G u‖+(1/(2*C))*‖u‖:=by
    have diff:‖F u-G u‖≤(1/(2*C))*‖u‖:=e
    calc _=‖G u+(F u-G u)‖:=by abel_nf
         _≤_:= (norm_add_le ..).trans (add_le_add_right diff _)
  have b:=bd p pw;change ‖u‖≤2*C*(1+‖G u‖)
  have q:=mul_le_mul_of_nonneg_left (add_le_add_left tri 1) cp.le
  have inv:C*(1/(2*C))=1/2:=by field_simp
  change ‖u‖≤C*(1+‖F u‖) at b
  nlinarith [show C*((1/(2*C))*‖u‖)=(1/2)*‖u‖ by rw [←mul_assoc,inv]]
end EAC.ResultI.Phase15
end
