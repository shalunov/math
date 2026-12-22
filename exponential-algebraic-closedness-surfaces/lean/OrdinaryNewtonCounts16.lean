module
public import OrdinaryNewtonHeights16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {n:ℕ} {I:Type*}
def hinge (u:Fin n→ℝ) (s:ℝ):ℝ:=∑i,max s (u i)
theorem scaled_log_roots (y:Fin n→ℂ)(nz:∀i,y i≠0) (s b:ℝ) (bp:0<b):
    b*Real.log (∏i,max (Real.exp (s/b)) ‖y i‖)=hinge (fun i=>b*Real.log ‖y i‖) s:=by
  rw [Real.log_prod (fun i _=>(lt_of_lt_of_le (Real.exp_pos _) (le_max_left ..)).ne'),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  have e:b*Real.log (Real.exp (s/b))=s:=by rw [Real.log_exp];field_simp
  have p:=norm_pos_iff.mpr (nz i)
  rcases le_total (Real.exp (s/b)) ‖y i‖ with h|h
  · rw [max_eq_right h,max_eq_right (show s≤_ from e ▸ mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) h) bp.le)]
  rw [max_eq_left h,max_eq_left (show _≤s from e ▸ mul_le_mul_of_nonneg_left (Real.log_le_log p h) bp.le),e]

/-- Multiplicities are not discarded in the tropical limit: the scaled
coefficient maximum converges to the sum of the individual root hinges.
Uniform in all radii, with no separation or no-cancellation assumption. -/
theorem slope_transform {l:Filter I} (y:I→Fin n→ℂ) (nz:∀k i,y k i≠0) (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (u:Fin n→ℝ) (lim:∀i,Tendsto (fun k=>b k*Real.log ‖y k i‖) l (𝓝 (u i))) (s:ℝ):
    Tendsto (fun k=>b k*Real.log (height (bankPoly (y k)) (Real.exp (s/b k)))) l (𝓝 (hinge u s)):=by
  obtain ⟨K,k1,cmp⟩:=coeff_root_comparison n
  let R:=fun k=>Real.exp (s/b k)
  let H:=fun k=>height (bankPoly (y k)) (R k)
  let M:=fun k=>∏i,max (R k) ‖y k i‖
  have mp (k):0<M k:=Finset.prod_pos fun i _=>lt_of_lt_of_le (Real.exp_pos _) (le_max_left ..)
  have kp:0<K:=lt_of_lt_of_le zero_lt_one k1
  have hp (k):0<H k:=by
    obtain ⟨lo,_⟩:=cmp (y k) (R k) (Real.exp_pos _)
    exact pos_of_mul_pos_right ((mp k).trans_le lo) kp.le
  have wt:Tendsto (fun k=>b k*Real.log (M k)) l (𝓝 (hinge u s)):=by
    simp only [M,R,scaled_log_roots _ (nz _) _ _ (bp _),hinge]
    exact tendsto_finsetSum _ fun i _=>tendsto_const_nhds.max (lim i)
  have kt:Tendsto (fun k=>b k*Real.log K) l (𝓝 0):=by simpa using small.mul_const (Real.log K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using wt.sub kt) (by simpa using wt.add kt)
  · intro k
    have z:=Real.log_le_log (mp k) (cmp (y k) (R k) (Real.exp_pos _)).1
    rw [Real.log_mul kp.ne' (hp k).ne'] at z
    change b k*Real.log (M k)-b k*Real.log K≤b k*Real.log (H k)
    nlinarith [mul_le_mul_of_nonneg_left z (bp k).le]
  intro k
  have z:=Real.log_le_log (hp k) (cmp (y k) (R k) (Real.exp_pos _)).2
  rw [Real.log_mul kp.ne' (mp k).ne'] at z
  change b k*Real.log (H k)≤b k*Real.log (M k)+b k*Real.log K
  nlinarith [mul_le_mul_of_nonneg_left z (bp k).le]

theorem hinge_right (u:Fin n→ℝ) (s:ℝ):∀ᶠ h:ℝ in 𝓝[>] 0,
    hinge u (s+h)-hinge u s=((Finset.univ.filter (fun i=>u i≤s)).card:ℝ)*h:=by
  have one (i:Fin n):∀ᶠ h:ℝ in 𝓝[>] 0,max (s+h) (u i)-max s (u i)=(if u i≤s then h else 0):=by
    by_cases hi:u i≤s
    · filter_upwards [self_mem_nhdsWithin] with h (pos:0<h)
      rw [if_pos hi,max_eq_left hi,max_eq_left (show u i≤s+h by linarith)];ring
    have z:0<u i-s:=by linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds z)] with h (lt:h<u i-s)
    rw [if_neg hi,max_eq_right (le_of_not_ge hi),max_eq_right (show s+h≤u i by linarith),sub_self]
  filter_upwards [eventually_all.mpr one] with h e
  rw [hinge,hinge,←Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i _=>e i)]
  simp [←Finset.sum_filter]

theorem counted_roots {m:ℕ} (u:Fin n→ℝ)(v:Fin m→ℝ) (eq:hinge u=hinge v) (s:ℝ):
    (Finset.univ.filter (fun i=>u i≤s)).card=(Finset.univ.filter (fun i=>v i≤s)).card:=by
  obtain ⟨h,hu,hv,hp⟩:=((hinge_right u s).and ((hinge_right v s).and (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0))).exists
  rw [eq,hv] at hu
  symm;exact_mod_cast mul_right_cancel₀ (show h≠0 from hp.ne') hu
end EAC.ResultI.StrictCone.Newton16
end
