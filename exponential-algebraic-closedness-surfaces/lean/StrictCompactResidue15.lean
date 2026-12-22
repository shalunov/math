module
public import StrictPositiveTransport15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {d n:ℕ}

/-- Positive logarithmic volume at a regular point of a compact logarithmic
atlas forces an actual nonzero generic single-divisor residue in a specific
chart, arbitrarily close to its center. No mass identity, partition of unity,
choice of gauge, or transverse derivative determinant is a hypothesis. -/
theorem compact_nonzero_residue (e:M→Chart M d) (src:∀m,m∈(e m).source) (origin:∀m,e m m=0)
    (tr:∀i j x,x∈(e j).target→(e j).symm x∈(e i).source→ContDiffAt ℝ 1 ((e i) ∘ (e j).symm) x)
    (R:Set M) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (C:M→Rows n (d+1)) (u:M→Fin n→E d→ℂ)
    (rc:RegularCharts e R P (fun m=>chartMonomial (C m) (u m)))
    (an:∀m i,AnalyticAt ℂ (u m i) 0) (nz:∀m i,u m i 0≠0)
    (m a:M) (mr:m∈R) (ma:m∈(e a).source)
    (vol:∀ᶠ x in 𝓝 (e a m), invariantForm P (chartMonomial (C a) (u a)) x axis ≠ 0) :
    ∃ b:M, ∃j:Fin (d+1), ∃ᶠ z in 𝓝 (0:E d), z j=0 ∧ (∀k,k≠j→z k≠0) ∧ normedVolume P (C b) (u b) z ≠ 0 := by
  classical
  by_contra none
  let g := fun b:M=>chartMonomial (C b) (u b)
  have zero (b:M) : ∀ᶠ z in 𝓝 (0:E d), ∀ j,z j=0→(∀k,k≠j→z k≠0)→normedVolume P (C b) (u b) z=0 := by
    apply eventually_all.mpr
    intro j
    have hj : ¬ ∃ᶠ z in 𝓝 (0:E d), z j=0 ∧ (∀k,k≠j→z k≠0) ∧ normedVolume P (C b) (u b) z ≠ 0 :=
      fun h=>none ⟨b,j,h⟩
    filter_upwards [not_frequently.mp hj] with z hz
    intro hj hk;by_contra nv;exact hz ⟨hj,hk,nv⟩
  obtain ⟨s,ρ,T,co,tw,bd,su,sub,inte,tot⟩ := crossing_atlas e src origin tr R P C u rc an nz zero
  let F (i:s) (x:E d) := T.w i i x*(‖invariantForm P (g i) x axis‖^2:ℝ)
  have nn (i:s) (x:E d) : 0≤(T.w i i x).re := by
    rw [tw]
    by_cases hi:x∈(e i).target
    · simpa [weight,hi] using (bd i ((e i).symm x)).1
    simp [weight,hi]
  have nnF (i:s) : ∀ᵐ x ∂volume,0≤(F i x).re := Eventually.of_forall fun x=>by
    simpa [F,←Complex.ofReal_pow,Complex.mul_re] using mul_nonneg (nn i x) (sq_nonneg ‖invariantForm P (g i) x axis‖)
  have hj (i:s) : 0≤(∫x,F i x).re := by
    change 0≤RCLike.re (∫x,F i x)
    rw [←integral_re (inte i)]; exact integral_nonneg_of_ae (nnF i)
  have ex : ∃ i:s, 0<ρ i m := by
    by_contra! hyp
    have sm : ∑i,ρ i m ≤ 0 := Finset.sum_nonpos fun i _ => hyp i
    linarith [su m]
  obtain ⟨i,ip⟩ := ex
  have mi : m∈(e i).source := sub i (subset_tsupport _ (ne_of_gt ip))
  have mh := (e i).map_source mi
  have wt := (weight_at (e i) (fun m=>(ρ i m:ℂ)) mh)
  have cw : ContinuousAt (T.w i i) (e i m) := by
    rw [tw];exact (((Complex.continuous_ofReal.comp (co i)).continuousAt).comp ((e i).continuousAt_symm mh)).congr_of_eventuallyEq wt
  have ip' : 0<(T.w i i (e i m)).re := by
    rw [tw,wt.eq_of_nhds];simpa [(e i).left_inv mi] using ip
  have hi : 0<(∫x,F i x).re := by
    apply integral_real_pos_of_local (x:=e i m) (inte i) (nnF i)
    filter_upwards [(Complex.continuous_re.continuousAt.comp cw).eventually (Ioi_mem_nhds ip'),
      rc.transfer_eventually a i m mr ma mi vol] with x wx fx
    simpa [F,←Complex.ofReal_pow,Complex.mul_re] using mul_pos wx (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fx))
  have pos : 0<∑j,(∫x,F j x).re := lt_of_lt_of_le hi
    (Finset.single_le_sum (f:=fun j => (∫x,F j x).re) (fun j _=>hj j) (Finset.mem_univ i))
  exact pos.ne' (by simpa [F,g] using congrArg Complex.re tot)

end EAC.ResultI.StrictCone.Atlas15
end
