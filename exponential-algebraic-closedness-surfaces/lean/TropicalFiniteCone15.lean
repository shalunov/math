module
public import TropicalPolynomialCap15
public import TropicalCappedSet15
public import StrictTropLog14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n:ℕ} {J:Type} [Fintype J] {W:Set (Point n)}

private theorem exp_sq (x a:ℝ) (hx:0<x) : x^2≤(Real.exp a)^2 ↔ Real.log x≤a := by
  rw [sq_le_sq₀ hx.le (Real.exp_pos _).le,Real.log_le_iff_le_exp hx]

private theorem exp_mul_sq (x a:ℝ) (hx:0<x) :
    1≤(Real.exp a)^2*x^2 ↔ -a≤Real.log x := by
  rw [←mul_pow,←one_pow 2, sq_le_sq₀ zero_le_one (mul_nonneg (Real.exp_pos _).le hx.le)]
  rw [Real.le_log_iff_exp_le hx,Real.exp_neg]
  constructor
  · intro h;exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr h
  · intro h;exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mp h

private theorem small_sq (x a:ℝ) (hx:0<x) :
    (Real.exp a)^2*x^2≤1 ↔ Real.log x≤ -a := by
  rw [←mul_pow,←one_pow 2,sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le hx.le) zero_le_one]
  rw [Real.log_le_iff_le_exp hx,Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]

private theorem cap_iff (hc:ClosedG W) (a:J→Row n) (t u:ℝ) (un:0≤u) :
    ![Real.exp t,Real.exp u]∈capProfile W a ↔
    ∃p∈W,‖logvec p.2‖≤u ∧ ∀j,wt (a j) (logvec p.2)≤ -t := by
  change (∃p∈W,(∀i:Fin n,‖p.2 i‖^2 ≤ (Real.exp u)^2 ∧ 1≤(Real.exp u)^2*‖p.2 i‖^2) ∧ _)↔_
  apply exists_congr;intro p;apply and_congr_right;intro pp
  · rw [pi_norm_le_iff_of_nonneg un]
    apply and_congr
    · apply forall_congr';intro i
      rw [exp_sq _ _ (norm_pos_iff.mpr (hc.1 p pp i)),exp_mul_sq _ _ (norm_pos_iff.mpr (hc.1 p pp i))]
      change _ ↔ |Real.log ‖p.2 i‖|≤u
      rw [abs_le,and_comm]
    · apply forall_congr';intro j
      have nz:chi (a j) p.2 ≠ 0 :=mon_torus (fun _:Fin 1=>a j) (hc.1 p pp) 0
      exact (small_sq _ t (norm_pos_iff.mpr nz)).trans (by rw [log_chi _ _ (hc.1 p pp)])

/-- Finite strict open rational cones are detected by ordinary complex
points of the original W at arbitrarily small character moduli. -/
theorem finite_cone_realized (hc:ClosedG W) (a:J→Row n)
    (small:∀δ:ℝ,0<δ→∃p∈W,∀j,‖chi (a j) p.2‖<δ) :
    ∃w∈Trop W,∀j,wt (a j) w≤ -1 := by
  classical
  have cofinal (t M:ℝ):∃u≥M,![Real.exp t,Real.exp u]∈capProfile W a:=by
    obtain ⟨p,pp,ss⟩:=small _ (Real.exp_pos (-t))
    let u:=max M ‖logvec p.2‖
    refine ⟨u,le_max_left ..,(cap_iff hc a t u ((norm_nonneg _).trans (le_max_right ..))).mpr ⟨p,pp,le_max_right ..,?_⟩⟩
    intro j
    rw [← log_chi _ _ (hc.1 p pp),Real.log_le_iff_le_exp (show 0<‖chi (a j) p.2‖ from norm_pos_iff.mpr (mon_torus (fun _:Fin 1=>a j) (hc.1 p pp) 0))]
    exact (ss j).le
  obtain ⟨D,dd⟩:=polynomial_cap (capProfile_semipoly hc a) cofinal
  obtain ⟨t0,ht⟩:=eventually_atTop.mp dd
  let t (i:ℕ):ℝ:=(i:ℝ)+max t0 1
  have tp (i):0<t i:=by dsimp [t];have:=le_max_right t0 1;positivity
  have tg (i):t0≤t i:=by dsimp [t];linarith [le_max_left t0 1, Nat.cast_nonneg (α:=ℝ) i]
  choose p pp bound neg using fun i:ℕ=>(cap_iff hc a (t i) _ (mul_nonneg (Nat.cast_nonneg _) (tp i).le)).mp (ht _ (tg i))
  let b (i:ℕ):=(t i)⁻¹
  let v (i:ℕ):=b i • logvec (p i).2
  have vb (i): v i∈closedBall 0 (D:ℝ):=by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (tp i))]
    change (t i)⁻¹ * ‖logvec (p i).2‖≤D
    rw [←div_eq_inv_mul,div_le_iff₀ (tp i)];exact bound i
  obtain ⟨w,_,φ,hφ,lim⟩:=(isCompact_closedBall (0:Fin n→ℝ) (D:ℝ)).tendsto_subseq vb
  have grow:Tendsto t atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have zero:Tendsto b atTop (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  refine ⟨w,log_limit (p∘φ) (fun i=>pp _) (fun i=>hc.1 _ (pp _)) (b∘φ)
    (fun i=>inv_pos.mpr (tp _)) (zero.comp hφ.tendsto_atTop) w lim,?_⟩
  intro j
  have C:Continuous (wt (a j)):=by unfold wt;fun_prop
  apply le_of_tendsto (C.continuousAt.tendsto.comp lim)
  exact Eventually.of_forall fun i=>by
    change wt (a j) (b (φ i) • logvec (p (φ i)).2)≤ -1
    rw [wt_smul,show b (φ i)=(t (φ i))⁻¹ from rfl,←div_eq_inv_mul,div_le_iff₀ (tp _)]
    simpa using neg (φ i) j

end EAC.ResultI.StrictCone
end
