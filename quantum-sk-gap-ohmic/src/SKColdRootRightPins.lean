module
public import SKColdPhysicalCoverJoin

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- The zero insertion stays at literal zero at every mesh. The other
mark may move on the actual physical lattice, but from the right. -/
theorem physical_bounded_box_mesh_root_right_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    (g : Grid) (T : ℝ) {u : ℕ→ℝ} {t : ℝ}
    (hu : Tendsto u atTop (𝓝 t)) (hr : ∀ᶠ m in atTop,t≤u m)
    {K : ℝ→ℝ} {B : ℝ} (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    Tendsto (fun m => ratioP μ (freeMeshWeight g m T K)
      (fun y => signP y 0*signP y (u m))) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y 0*signP y t))) := by
  have wm (m : ℕ) : Measurable (freeMeshWeight g m T K) :=
    Real.measurable_exp.comp (freeMeshAction_meas g m T K)
  have hl (y : PathP) : Tendsto (fun m => freeMeshWeight g m T K y) atTop (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (boundedMeshAction_limit g T hC hB hK y)
  have hs (y : PathP) : Tendsto (fun m=>signP y (u m)) atTop (𝓝 (signP y t)) := by
    apply tendsto_const_nhds.congr'
    exact (bitRight y hu hr).mono (fun _ hm=>by simp only [signP,hm])
  have bd : ∀ᶠ m in atTop, ∀ y, |freeMeshWeight g m T K y|≤Real.exp (meshLocalCap T B) := by
    filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    intro y
    unfold freeMeshWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (boundedMeshAction_cap g T hB hK hm.le y))
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hC.measurable hK T).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B))
      (Eventually.of_forall fun m => ((wm m).mul ((signCoordP _).mul (signCoordP _))).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun y => (hl y).mul ((hs y).const_mul _))
    exact bd.mono fun m hm => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one]
      exact hm y
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B))
      (Eventually.of_forall fun m => (wm m).aestronglyMeasurable)
      (bd.mono fun m hm => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hm y)
      (integrable_const _) (Eventually.of_forall hl)

/-- The finite normalized reference uses actual coordinates, not a
cell representative for the zero pin. -/
def freeMeshPairAt (g : Grid) (m : ℕ) (T Γ : ℝ) (K : ℝ→ℝ) (j : SiteAt g m) : ℝ :=
  (∑ a : Spins (g.edges m),freeMeshPathWeight g m T Γ K a*
    (spin a (g.root m)*spin a j))/
  (∑ a : Spins (g.edges m),freeMeshPathWeight g m T Γ K a)

theorem freeMeshPairAt_exact {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ→ℝ) (j : SiteAt g m) :
    ratioP μ (freeMeshWeight g m T K)
      (fun y=>signP y 0*signP y (site g m j))=freeMeshPairAt g m T Γ K j := by
  have h := freeMesh_exact_prior prior g m T K
    (fun a=>spin a (g.root m)*spin a j)
  have hs (y : PathP) :
      spin (sampleP (site g m) y) (g.root m)=signP y 0 := by
    change signP y (site g m (g.root m))=_
    rw [siteRoot]
  simpa only [hs,freeMeshPairAt,show ∀ y : PathP,
      spin (sampleP (site g m) y) j=signP y (site g m j) from fun _=>rfl] using h

theorem freeMeshPairAt_limit {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (g : Grid) (T : ℝ) (j : ∀ m,SiteAt g m) {t : ℝ}
    (ht : Tendsto (fun m=>site g m (j m)) atTop (𝓝 t))
    (hr : ∀ᶠ m in atTop,t≤site g m (j m))
    {K : ℝ→ℝ} {B : ℝ} (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    Tendsto (fun m=>ENNReal.ofReal (freeMeshPairAt g m T Γ K (j m))) atTop
      (𝓝 (ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y t)))) := by
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  exact (physical_bounded_box_mesh_root_right_limit g T ht hr hC hB hK).congr
    (fun m=>freeMeshPairAt_exact prior g m T K (j m))

end SKCold
end

#print axioms SKCold.physical_bounded_box_mesh_root_right_limit
#print axioms SKCold.freeMeshPairAt_exact
#print axioms SKCold.freeMeshPairAt_limit
