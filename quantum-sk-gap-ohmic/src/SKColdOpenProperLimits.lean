module
public import SKColdOpenProperMesh
public import SKColdPhysicalRenewalTightness
public import SKNativeThresholdWindowMonotone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

/-- Bounded fixed-window true Gibbs sampling at an arbitrary moving lattice
mark. No pointwise path left-continuity or right-tag hypothesis is used:
the two-sided free Markov displacement controls the integrals. -/
theorem physical_bounded_box_mesh_root_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (T : ℝ) {u : ℕ→ℝ} {t : ℝ}
    (hu : Tendsto u atTop (𝓝 t)) {K : ℝ→ℝ} {B : ℝ}
    (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    Tendsto (fun m=>ratioP μ (freeMeshWeight g m T K) (fun y=>signP y 0*signP y (u m)))
      atTop (𝓝 (freeResponse μ T K (fun y=>signP y 0*signP y t))) := by
  let W := fun m=>freeMeshWeight g m T K
  let D := Real.exp (meshLocalCap T B)
  let F := fun (m : ℕ) (v : ℝ) (y : PathP)=>W m y*(signP y 0*signP y v)
  have hWm (m : ℕ) : Measurable (W m) :=
    Real.measurable_exp.comp (freeMeshAction_meas g m T K)
  have hFm (m : ℕ) (v : ℝ) : Measurable (F m v) :=
    (hWm m).mul ((signCoordP 0).mul (signCoordP v))
  have hR (v : ℝ) (y : PathP) : |signP y 0*signP y v|=1 := by
    rw [abs_mul,signUnitP,signUnitP,mul_one]
  have hw : ∀ᶠ m in atTop,∀ y,|W m y|≤D := by
    filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    intro y
    dsimp only [W,D,freeMeshWeight]
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (boundedMeshAction_cap g T hB hK hm.le y))
  have hInt (m : ℕ) (hm : ∀ y,|W m y|≤D) (v : ℝ) : Integrable (F m v) μ := by
    refine (integrable_const D).mono' (hFm m v).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y=>by
      change ‖W m y*(signP y 0*signP y v)‖≤D
      rw [Real.norm_eq_abs,abs_mul,hR,mul_one]
      exact hm y
  have hDiff : Tendsto (fun m=>(∫ y,F m (u m) y ∂μ)-(∫ y,F m t y ∂μ)) atTop (𝓝 0) := by
    have hρ : Tendsto (fun m=>D*(1-rho Γ |t-u m|)) atTop (𝓝 0) := by
      have hf : Continuous (fun v : ℝ=>D*(1-rho Γ |t-v|)) := by unfold rho; fun_prop
      simpa [Function.comp_def,rho] using (hf.tendsto t).comp hu
    refine squeeze_zero_norm' ?_ hρ
    filter_upwards [hw] with m hm
    rw [←integral_sub (hInt m hm (u m)) (hInt m hm t)]
    let U (y : PathP) := |signP y (u m)-signP y t|
    have hU : Integrable U μ := by
      have huM : Measurable U := by
        unfold U
        simp only [←Real.norm_eq_abs]
        exact ((signCoordP (u m)).sub (signCoordP t)).norm
      refine (integrable_const (2:ℝ)).mono' huM.aestronglyMeasurable ?_
      exact Eventually.of_forall fun y=>by simpa [U,Real.norm_eq_abs] using
        (abs_sub (signP y (u m)) (signP y t)).trans_eq (by rw [signUnitP,signUnitP]; norm_num : |signP y (u m)|+|signP y t|=2)
    refine (norm_integral_le_of_norm_le (hU.const_mul D) (Eventually.of_forall fun y=>?_)).trans ?_
    · change ‖W m y*(signP y 0*signP y (u m))-W m y*(signP y 0*signP y t)‖≤D*U y
      rw [←mul_sub,←mul_sub,Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,one_mul]
      exact mul_le_mul_of_nonneg_right (hm y) (abs_nonneg _)
    · rw [integral_const_mul]
      unfold U
      rw [physical_prior_mark_displacement prior]
  have hWLim (y : PathP) : Tendsto (fun m=>W m y) atTop (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (boundedMeshAction_limit g T hC hB hK y)
  have hNum0 : Tendsto (fun m=>∫ y,F m t y ∂μ) atTop
      (𝓝 (∫ y,freeWeight T K y*(signP y 0*signP y t) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>D)
      (Eventually.of_forall fun m=>(hFm m t).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall fun y=>(hWLim y).mul_const _) 
    exact hw.mono fun m hm=>Eventually.of_forall fun y=>by
      change ‖W m y*(signP y 0*signP y t)‖≤D
      rw [Real.norm_eq_abs,abs_mul,hR,mul_one]
      exact hm y
  have hDen : Tendsto (fun m=>∫ y,W m y ∂μ) atTop (𝓝 (∫ y,freeWeight T K y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>D)
      (Eventually.of_forall fun m=>(hWm m).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall hWLim)
    exact hw.mono fun m hm=>Eventually.of_forall fun y=>by rw [Real.norm_eq_abs]; exact hm y
  unfold ratioP freeResponse
  refine (Tendsto.div ?_ hDen (freeWeight_pos hC.measurable hK T).ne')
  simpa only [zero_add,sub_add_cancel] using hDiff.add hNum0

theorem freeMeshPairAt_limit_two_sided {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (T : ℝ) (j : ∀ m,SiteAt g m) {t : ℝ}
    (ht : Tendsto (fun m=>site g m (j m)) atTop (𝓝 t))
    {K : ℝ→ℝ} {B : ℝ} (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    Tendsto (fun m=>freeMeshPairAt g m T Γ K (j m)) atTop
      (𝓝 (freeResponse μ T K (fun y=>signP y 0*signP y t))) :=
  (physical_bounded_box_mesh_root_limit prior g T ht hC hB hK).congr
    (fun m=>freeMeshPairAt_exact prior g m T K (j m))

/-- At sufficiently fine meshes the full original open two-pin response
differs from its actual cropped free-window reference by arbitrarily
small error, uniformly in the full interval and the bounded lag. -/
theorem original_open_crop_uniform_error {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ℝ→ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ u,0≤K u)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (R : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀ T₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ, 0<h → h≤h₀ → ∀ {n : ℕ} (a b : Fin (n+1)),
      |h*((b.val:ℝ)-a.val)|≤R → ∀ T : ℝ, T₀≤T →
      originalMeshPair Γ h K (fun i=>h*(i.val:ℝ)) a b≤
        openExteriorPair Γ h K a b T+ε := by
  obtain ⟨h₁,h₁p,hTail⟩ := Winding.physicalRenewal_uniform_tight hΓ hI he hn hm hs
  obtain ⟨h₂,h₂p,hDel⟩ := original_open_exterior_deletion prior hΓ hI he hn hm hs he hn (fun _=>le_rfl)
  let B := (∫ t,K t)+K 0+1
  have hKn : 0≤(∫ t,K t) := integral_nonneg hn
  have hB : 0<B := by unfold B; linarith [hKn,hn 0]
  let e := ε/(2*B)
  have heP : 0<e := by unfold e; positivity
  obtain ⟨S,_,hS⟩ := hTail (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr heP)
  refine ⟨min h₁ (min h₂ 1),S+max R 0,lt_min h₁p (lt_min h₂p zero_lt_one),?_⟩
  intro h hh hh₀ n a b hr T hT
  have hh₁ := hh₀.trans (min_le_left _ _)
  have hh₂ := hh₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 := hh₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBd : Winding.mass (Winding.physicalBath K h)≤ENNReal.ofReal B := by
    refine (Winding.physicalBath_mass hh hI he hn hm).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := mul_le_mul_of_nonneg_right hh3 (hn 0)
    unfold B
    linarith
  have hST : S≤T := by linarith [le_max_right R 0]
  have hST' : S≤T-|h*((b.val:ℝ)-a.val)| := by linarith [le_max_left R 0]
  have hTail1 := (Winding.tail_mono_radius (h:=h) hST (Winding.physicalRenewal Γ K h)).trans (hS h hh hh₁)
  have hTail2 := (Winding.tail_mono_radius (h:=h) hST' (Winding.physicalRenewal Γ K h)).trans (hS h hh hh₁)
  have hbE : ENNReal.ofReal B*(ENNReal.ofReal e+ENNReal.ofReal e)=ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add heP.le heP.le,← ENNReal.ofReal_mul hB.le]
    congr 1
    dsimp [e]
    field_simp; ring
  have hErr := (mul_le_mul' hBd (add_le_add hTail1 hTail2)).trans_eq hbE
  have hDel := (hDel h hh hh₂ n a b T).trans (add_le_add le_rfl hErr)
  have hCropN : 0≤openExteriorPair Γ h K a b T := by
    unfold openExteriorPair spinExpect
    refine div_nonneg (originalSpinPartition_nonneg _ _ ?_ _) (spinPartition_empty_pos _).le
    intro e
    cases e with
    | inl i => exact openMeshJ_nonneg hΓ hh hn (fun i : Fin (n+1)=>h*(i.val:ℝ)) (.inl i)
    | inr ij =>
      rcases ij with ⟨i,j⟩
      simp only [openExteriorDelete]
      split_ifs
      · exact le_rfl
      · exact openMeshJ_nonneg hΓ hh hn (fun i : Fin (n+1)=>h*(i.val:ℝ)) (.inr (i,j))
  rw [← ENNReal.ofReal_add hCropN hε.le] at hDel
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hCropN hε.le)).mp hDel

end SKCold
end

#print axioms SKCold.physical_bounded_box_mesh_root_limit
#print axioms SKCold.freeMeshPairAt_limit_two_sided
#print axioms SKCold.original_open_crop_uniform_error
