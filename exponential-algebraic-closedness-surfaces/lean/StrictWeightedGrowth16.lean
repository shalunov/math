module
public import StrictShellCanonical16
public import WeightedShellEntries16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15.Shell16
variable {n m:ℕ}
def selectedIm (i:Fin m→Fin n)(z:Vec n):Fin m→ℝ:=fun k=>(z (i k)).im
theorem selected_cont (i:Fin m→Fin n):Continuous (selectedIm i):=continuous_pi fun k=>Complex.continuous_im.comp (continuous_apply (i k))
theorem selected_scale (w:Fin n→ℕ)(i:Fin m→Fin n)(a:ℕ)(wi:∀k,w (i k)=a)(t:ℝ)(z:Vec n):
    selectedIm i (weightScale w (Real.exp t:ℂ) z)=Real.exp ((a:ℝ)*t) • selectedIm i z:=by
  funext k;change (((Real.exp t:ℂ)^w (i k))*z (i k)).im=Real.exp ((a:ℝ)*t)*(z (i k)).im
  rw [wi k,←Complex.ofReal_pow,←Real.exp_nat_mul];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
/-- A global equivariant size bound on the selected imaginary coordinates
gives a true normalization of all logarithmic contact scales. The selected
coordinates need not exhaust the ambient directions and may even vanish. -/
theorem weighted_growth_shift (w e:Fin n→ℕ)(a L:ℕ)(lp:0<L)(deg:∀j,w j*e j=L)
    (i:Fin m→Fin n)(wi:∀k,w (i k)=a)(c:ℝ)(p:ℂ){ε:ℝ}(ep:0<ε):
    ∃shift:ℝ,∀x∈goodCylinder n,|timeIm x|≤c*‖selectedIm i (tailVec x)‖→
    shellY (spatialRadius e p ε a L shift) (logLinear timeIm) x≤0:=by
  let S:=unitSection e
  let r:=flatRadius e p ε a L
  let G:=fun z:Vec n=>c*‖selectedIm i z‖
  have ex(k):0<e k:=by by_contra! h;have hz:e k=0:=Nat.eq_zero_of_le_zero h;have hg:=deg k;simp [hz] at hg;omega
  have sc:=section_compact e ex
  have gc:Continuous G:=continuous_const.mul (selected_cont i).norm
  have rc:ContinuousOn r S:=fun z hz=>(flat_radius_smooth e p ep a L (section_nonzero e ex hz)).continuousAt.continuousWithinAt
  obtain ⟨m₀,ml⟩:=sc.bddBelow_image rc
  obtain ⟨B,bu⟩:=sc.bddAbove_image gc.continuousOn
  let D:=max B 1
  have dp:0<D:=lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨Real.log D-m₀,?_⟩;intro x hx bound
  let z:=tailVec x
  obtain ⟨t,ts⟩:=normalize_section w e L lp deg hx.1
  let z':=weightScale w (Real.exp t:ℂ) z
  have br:=bu (Set.mem_image_of_mem G ts)
  have lr:=ml (Set.mem_image_of_mem r ts)
  have rg:r z'=(a:ℝ)*t+r z:=by
    simpa only [r,z',Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp] using
      flat_radius_scale w e L lp deg p (Real.exp t:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ep a hx.1
  have gg:G z'=Real.exp ((a:ℝ)*t)*G z:=by
    dsimp only [G,z'];rw [selected_scale w i a wi,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];ring
  change m₀≤r z' at lr;rw [rg] at lr
  change G z'≤B at br;rw [gg] at br
  have ub:Real.exp ((a:ℝ)*t)*|timeIm x|≤D:= (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans (br.trans (le_max_left ..))
  have h:=Real.log_le_log (mul_pos (Real.exp_pos _) (abs_pos.mpr hx.2)) ub
  rw [Real.log_mul (Real.exp_pos _).ne' (abs_pos.mpr hx.2).ne',Real.log_exp,Real.log_abs] at h
  change Real.log (timeIm x)-(r z+(Real.log D-m₀))≤0
  linarith
/-- Bounded physical time over each compact spatial tail, including sequences
whose time-imaginary part tends to zero. -/
theorem compact_selected_time (μ:Measure (Vec (n+1)))(i:Fin m→Fin n)(c:ℝ)
    (bd:∀ᵐx ∂μ,|timeIm x|≤c*‖selectedIm i (tailVec x)‖):
    ∀H:Set (Vec n),IsCompact H→∃T:ℝ,∀ᵐx ∂μ,tailVec x∈H→|timeIm x|≤T:=by
  intro H hc
  obtain ⟨B,up⟩:=hc.bddAbove_image (continuous_const.mul (selected_cont i).norm).continuousOn (f:=fun z=>c*‖selectedIm i z‖)
  exact ⟨B,bd.mono fun x hx xt=>hx.trans (up (Set.mem_image_of_mem _ xt))⟩
end EAC.ResultI.Weighted15.Shell16
end
