module
public import TropicalFiniteCone15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns
variable {n:ℕ} {W:Set (Point n)}

theorem eventual_ray_of_frequent {S:Set (WeightCone n)} (semi:semipoly S)
    (w:WeightCone n) (often:∃ᶠ t:ℝ in atTop,expRay w t∈S) :
    ∀ᶠ t:ℝ in atTop,expRay w t∈S := by
  classical
  obtain ⟨k,P,Q,d⟩:=semi
  have stable (i:Fin k):∃s,∀ᶠ t:ℝ in atTop,sgn3 (eval (expRay w t) (P i))=s:=by
    let J:=↥(P i).support
    let f (a:J):=supportRate a.val w
    obtain ⟨s,h,-⟩:=finite_exp_order_sign (fun a:J=>(P i).coeff a.val) f f (fun _ _=>Iff.rfl)
    refine ⟨s,h.mono fun t ht=>?_⟩
    rw [eval_ray,←Finset.sum_coe_sort (P i).support (fun a=>(P i).coeff a*Real.exp (t*supportRate a w))]
    exact ht
  choose s hs using stable
  have fix:=eventually_all.mpr hs
  obtain ⟨t,mem,eq⟩:=(often.and_eventually fix).exists
  have pass:Q s:=(funext eq) ▸ (d _).mp mem
  filter_upwards [fix] with t ht
  exact (d _).mpr ((funext ht).symm ▸ pass)

theorem box_iff (hc:ClosedG W) (w:WeightCone n) (ε t:ℝ) (tp:0<t) :
    expRay (Fin.cons ε w) t∈boxProfile W ↔
      ∃p∈W,∀i,|logvec p.2 i/t-w i|≤ε := by
  apply exists_congr;intro p;apply and_congr_right;intro pp
  apply forall_congr';intro i
  have nz:0<‖p.2 i‖:=norm_pos_iff.mpr (hc.1 p pp i)
  change (Real.exp (t*w i)^2≤Real.exp (t*ε)^2*‖p.2 i‖^2 ∧
    ‖p.2 i‖^2≤Real.exp (t*ε)^2*Real.exp (t*w i)^2) ↔ |Real.log ‖p.2 i‖/t-w i|≤ε
  rw [←mul_pow,←mul_pow,sq_le_sq₀ (Real.exp_pos _).le (mul_pos (Real.exp_pos _) nz).le,
      sq_le_sq₀ nz.le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      ←Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.exp_pos _) nz),
      ←Real.log_le_log_iff nz (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      Real.log_mul (Real.exp_pos _).ne' nz.ne',Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne']
  simp only [Real.log_exp,abs_le]
  constructor
  · rintro ⟨a,b⟩;constructor
    · apply (le_sub_iff_add_le).mpr;apply (le_div_iff₀ tp).mpr;linarith
    · apply (sub_le_iff_le_add).mpr;apply (div_le_iff₀ tp).mpr;linarith
  · rintro ⟨a,b⟩
    have lo:=(le_div_iff₀ tp).mp (le_sub_iff_add_le.mp a)
    have hi:=(div_le_iff₀ tp).mp (sub_le_iff_le_add.mp b)
    constructor <;> linarith

theorem boxLimits_subset_trop (hc:ClosedG W) : BoxLimits W ⊆ Trop W := by
  intro w bound
  have step (j:ℕ):∃t:ℝ,((j:ℝ)+1≤t) ∧ ∃p∈W,∀i,|logvec p.2 i/t-w i|≤1/((j:ℝ)+1):=by
    have rpos:0<(1/((j:ℝ)+1)):=by positivity
    have eps:∀ᶠ ε:ℝ in 𝓝[>] 0, ε < 1/((j:ℝ)+1):=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rpos)
    obtain ⟨ε,hε,ok⟩:=(eps.and bound).exists
    obtain ⟨t,b,ht⟩:=((eventually_ge_atTop ((j:ℝ)+1)).and ok).exists
    obtain ⟨p,pp,dist⟩:=(box_iff hc w ε t (lt_of_lt_of_le (by positivity) b)).mp ht
    exact ⟨t,b,p,pp,fun i=>(dist i).trans hε.le⟩
  choose t grow p mem dist using step
  have pos (j):0<t j:=lt_of_lt_of_le (by positivity) (grow j)
  let b (j:ℕ):=(t j)⁻¹
  have top:Tendsto t atTop atTop:=tendsto_atTop_mono (fun j=>show (j:ℝ)≤t j from by linarith [grow j]) tendsto_natCast_atTop_atTop
  apply log_limit p mem (fun j=>hc.1 _ (mem j)) b (fun j=>inv_pos.mpr (pos j)) (tendsto_inv_atTop_zero.comp top) w
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun j=>?_ ) tendsto_one_div_add_atTop_nhds_zero_nat
  apply (dist_pi_le_iff (by positivity)).mpr;intro i
  simpa [Real.dist_eq,b,smul_eq_mul,div_eq_inv_mul] using dist j i

end EAC.ResultI.StrictCone
end
