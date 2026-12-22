module
public import OrdinaryTropicalFrame16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n d:ℕ} {W:Set (Point n)}
theorem log_mon (B:Rows d n){x:Vec n} (h:Torus x):logvec (monMap B x)=realRows B (logvec x):=by
  funext i
  exact (log_chi (B i) x h).trans (realRows_coord ..).symm

/-- Quantitative logarithmic properness of any character projection
whose kernel has no nonzero actual tropical limit. This controls both
escape to zero and to infinity, without assuming that the affine torus
projection is finite. -/
theorem log_proper (hc:ClosedG W) (B:Rows d n)
    (ker:∀w∈Trop W,realRows B w=0→w=0):
    ∃C:ℝ,0<C ∧ ∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖):=by
  by_contra! bad
  choose p hp grow using (fun j:ℕ=>bad ((j:ℝ)+1) (show 0<(j:ℝ)+1 by positivity))
  let a:=fun j=>logvec (p j).2
  let b:=fun j=>‖a j‖⁻¹
  let v:=fun j=>b j • a j
  have ineq (j:ℕ):((j:ℝ)+1)*(1+‖realRows B (a j)‖)<‖a j‖:=by
    simpa only [a,←log_mon B (hc.1 (p j) (hp j))] using grow j
  have g (j:ℕ):(j:ℝ)+1<‖a j‖:=by
    nlinarith [ineq j,mul_nonneg (show 0≤(j:ℝ)+1 by positivity) (norm_nonneg (realRows B (a j)))]
  have ap (j):0<‖a j‖:=by linarith [g j,show 0≤(j:ℝ) by positivity]
  have onsphere (j):v j∈sphere 0 1:=by rw [mem_sphere_zero_iff_norm];simp [v,b,norm_smul,inv_mul_cancel₀ (ap j).ne']
  obtain ⟨w,ws,φ,mono,lim⟩:=(isCompact_sphere (0:WeightCone n) 1).tendsto_subseq onsphere
  have bz:Tendsto b atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j=>show (j:ℝ)≤‖a j‖ from by linarith [g j]) tendsto_natCast_atTop_atTop)
  have trop:=log_limit (p∘φ) (fun j=>hp _) (fun j=>hc.1 _ (hp _)) (b∘φ) (fun j=>inv_pos.mpr (ap _)) (bz.comp mono.tendsto_atTop) w lim
  have bd (j:ℕ):‖realRows B (v j)‖≤1/((j:ℝ)+1):=by
    simp only [v,b,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    rw [←div_eq_inv_mul,div_le_div_iff₀ (ap j) (by positivity)]
    nlinarith [ineq j]
  have van:Tendsto (fun j=>realRows B (v j)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) bd tendsto_one_div_add_atTop_nhds_zero_nat)
  have eq:=tendsto_nhds_unique ((realRows B).continuous_of_finiteDimensional.continuousAt.tendsto.comp lim) (van.comp mono.tendsto_atTop)
  have zw:=ker w trop eq
  simp [zw] at ws

theorem proper_character_frame {W:Set (Point (d+2))} (hc:ClosedG W) (hd:¬AtLeast W Prod.snd (d+1)):
    ∃B:Rows d (d+2),∃C:ℝ,0<C ∧ ∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖):=by
  obtain ⟨B,h⟩:=trop_frame hd
  exact ⟨B,log_proper hc B h⟩
end EAC.ResultI.StrictCone.Ordinary16
end
