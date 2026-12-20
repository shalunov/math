module
public import SKClonePrimalMarkedSignedTail
public import SKCloneOriginalAllArityFiberNativeSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK
set_option maxHeartbeats 1700000

variable {n d m : ℕ} {W : Type} [Fintype W] {Γ β θ ε b η τ : ℝ}

theorem clone_primal_marked_signed_tail_of_quenched_gap
    (hΓ : 0≤Γ) (hβ : 0<β) (hη : 0<η) (hτ : 0<τ)
    (K : Kern) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (r : W→Fin d) (D : Fin d×Fin d→Kern)
    (hGap : ∀ᶠ k in atTop,
      cloneFreeGroup (N k) (Fin d) Γ β (cloneExactGroupWindow β D ε)≠0 →
      (∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g ∂disorder (N k)) -
        (d:ℝ)*(∫ g,samplePressure Γ β 1 0 g K ∂disorder (N k))-θ*b+((d:ℝ)+1)*τ≤-η) :
    Tendsto (fun k=>
      ∫⁻ g : Sample (N k),Measure.pi (fun _ : Fin d=>clonePanelMarked Γ β 0 K g)
         (cloneExactGroupWindow β D ε ∩ {p : Fin d→History (N k) |
           θ*b<θ*clone_original_actual_empirical_moment β r p}) ∂disorder (N k)) atTop (𝓝 0) := by
  let E (n : ℕ) := cloneExactGroupWindow (n:=n) β D ε
  let U (n : ℕ) := {p : Fin d→History n | θ*b<θ*clone_original_actual_empirical_moment β r p}
  let L (n : ℕ) (g : Sample n) := Measure.pi (fun _ : Fin d=>clonePanelMarked Γ β 0 K g) (E n∩U n)
  let Q (k : ℕ) := ∫⁻ g,L (N k) g ∂disorder (N k)
  have hU (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_lt measurable_const (measurable_const.mul (clone_empirical_moment_meas β r))
  have hSign (n : ℕ) (p : Fin d→History n) (hp : p∈U n) :
      θ*b≤θ*clone_original_actual_empirical_moment β r p := (show θ*b<θ*clone_original_actual_empirical_moment β r p from hp).le
  let B := fun k=>Real.exp (-(N k:ℝ)*η)+((d:ℝ)^2+1)*β^2/(N k:ℝ)/τ^2
  have hCap : ∀ᶠ k in atTop,Q k≤ENNReal.ofReal (B k) := by
    filter_upwards [hN.eventually_ge_atTop 1,hGap] with k hk hg
    have hn : 0<N k := hk
    by_cases hz : cloneFreeGroup (N k) (Fin d) Γ β (E (N k))=0
    · have zz (g : Sample (N k)) :
          Measure.pi (fun _ : Fin d=>clonePanelMarked Γ β 0 K g) (E (N k)∩U (N k))=0 :=
        measure_mono_null inter_subset_left (clone_primal_marked_restricted_actual_null hΓ hβ K g hz)
      show Q k≤_
      simp only [Q,L,zz,lintegral_zero,zero_le]
    have hBound := clone_primal_marked_signed_annealed_fiber_tail (θ:=θ) hΓ hβ hn K r D ε b η hτ hz
      (hU (N k)) (hSign (N k))
    simp only [Fintype.card_fin] at hBound
    have e := hBound (hg hz)
    let J := fun g : Sample (N k)=>(L (N k) g).toReal
    have hMeas : Measurable J := by
      have h := clone_site_actual_product_measure_meas (R:=Fin d) (n:=N k) hΓ hβ 0 K
      have he : MeasurableSet (E (N k)∩U (N k)) :=
        (clone_exact_group_window_meas β D ε).inter (hU (N k))
      unfold J L
      exact ((Measure.measurable_coe he).comp h).ennreal_toReal
    have hj (g : Sample (N k)) : L (N k) g≤1 := by
      have hV := clone_panel_marked_probability hΓ hβ 0 K g
      have hV' : ∀ _ : Fin d,IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) := fun _=>hV
      unfold L
      exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
    have Jint : Integrable J (disorder (N k)) :=
      (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun g=>by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_toReal ((hj g).trans_lt ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr (hj g)))
    have Lof (g : Sample (N k)) : ENNReal.ofReal (J g)=L (N k) g :=
      ENNReal.ofReal_toReal ((hj g).trans_lt ENNReal.one_lt_top).ne
    have H := ofReal_integral_eq_lintegral_ofReal Jint (ae_of_all _ (fun _=>ENNReal.toReal_nonneg))
    simp_rw [Lof] at H
    change (∫ g,J g ∂disorder (N k))≤B k at e
    change Q k≤_
    exact H.symm.trans_le (ENNReal.ofReal_le_ofReal e)
  have hReal : Tendsto (fun k=>(N k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hExp : Tendsto (fun k=>Real.exp (-(N k:ℝ)*η)) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_atBot.comp (hReal.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    exact e.congr (fun k=>by
      change Real.exp (-η*(N k:ℝ))=Real.exp (-(N k:ℝ)*η)
      congr 1
      ring)
  have hInv := tendsto_inv_atTop_zero.comp hReal
  have hOther := ((hInv.const_mul (((d:ℝ)^2+1)*β^2)).div_const (τ^2))
  simp only [mul_zero,zero_div] at hOther
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B,div_eq_mul_inv,zero_add,Function.comp_apply] using hExp.add hOther
  have hLim := (ENNReal.continuous_ofReal.tendsto 0).comp hB
  rw [ENNReal.ofReal_zero] at hLim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun _=>zero_le)) hCap

theorem clone_primal_marked_retained_window_signed_measure (hΓ : 0≤Γ) (hβ : 0<β) (K : Kern) (i : Fin n)
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b θ : ℝ) :
    (cloneRetainedLaw hΓ hβ 0 K i : Measure CloneRetained) (cloneRetainedGroupWindowSigned r l D ε b θ) =
      ∫⁻ g : Sample n, Measure.pi (fun _ : Fin d=>clonePanelMarked Γ β 0 K g)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History n |
          θ*b<θ*clone_original_actual_empirical_moment β l p}) ∂disorder n := by
  let U := cloneRetainedGroupWindowSigned r l D ε b θ
  let E := cloneExactGroupWindow (n:=n) β D ε ∩ {p : Fin d→History n |
      θ*b<θ*clone_original_actual_empirical_moment β l p}
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ 0 K
  have hU := (clone_retained_group_window_signed_open r l D ε b θ).measurableSet
  have hE : MeasurableSet E := (clone_exact_group_window_meas β D ε).inter
    (measurableSet_lt measurable_const (measurable_const.mul (clone_empirical_moment_meas β l)))
  have hM : Measurable (fun p : ℕ→History n=>fun j=>p (r j)) :=
    measurable_pi_lambda _ (fun j=>measurable_pi_apply (r j))
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) U=_
  rw [Measure.map_apply (clone_retained_actual_meas β i) hU,Measure.bind_apply
    ((clone_retained_actual_meas β i) hU) κ.aemeasurable]
  apply lintegral_congr
  intro g
  change cloneOriginalInfinite Γ β 0 K g ((cloneRetainedActual β i) ⁻¹' U)= _
  rw [clone_retained_window_signed_at_original β i r l D ε b θ,← Measure.map_apply hM hE,
    clone_actual_finite_replica_map hΓ hβ 0 K r g]

/-- Portmanteau converts a vanishing sequence of exact original
finite annealed event probabilities into an exclusion on the
closed support of the common retained law, whenever that event
is an open neighborhood of the point in question. -/
theorem clone_primal_marked_retained_support_fiber_signed (hΓ : 0≤Γ) (hβ : 0<β)
    (K : Kern) (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 K (i k)) atTop (𝓝 ρ))
    (r : Fin d ↪ ℕ) (l : Fin m→Fin d) (D : Fin d×Fin d→Kern) (ε b θ : ℝ)
    (hTail : Tendsto (fun k=>
      ∫⁻ g : Sample (N k), Measure.pi (fun _ : Fin d=>clonePanelMarked Γ β 0 K g)
        (cloneExactGroupWindow β D ε ∩ {p : Fin d→History (N k) |
          θ*b<θ*clone_original_actual_empirical_moment β l p}) ∂disorder (N k)) atTop (𝓝 0)) :
    ∀ x∈(ρ : Measure CloneRetained).support,
      (∀ j : Fin d×Fin d,‖x.1 (r j.1,r j.2)-D j‖<ε) →
      θ*(x.2 (cloneGlobalMomentKey r l)).2.val≤θ*b := by
  let U := cloneRetainedGroupWindowSigned r l D ε b θ
  have hU := clone_retained_group_window_signed_open r l D ε b θ
  have hT : Tendsto (fun k=>(cloneRetainedLaw hΓ hβ 0 K (i k) : Measure CloneRetained) U)
      atTop (𝓝 0) := by
    exact hTail.congr (fun k=>(clone_primal_marked_retained_window_signed_measure hΓ hβ K (i k) r l D ε b θ).symm)
  have hM := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hU
  rw [hT.liminf_eq] at hM
  have hz : (ρ : Measure CloneRetained) U=0 := nonpos_iff_eq_zero.mp hM
  intro x hx hD
  by_contra! hb
  have hxU : x∈U := ⟨hD,hb⟩
  exact (ne_of_gt ((Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU))) hz

end SK
end
end
#print axioms SK.clone_primal_marked_signed_tail_of_quenched_gap
#print axioms SK.clone_primal_marked_retained_support_fiber_signed
