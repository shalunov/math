module
public import SKCloneSameEnsembleContact
public import SKCloneNativeThermalMeanDensity
public import SKCloneActualTopNeighbors

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

/-- Data of the positive-gap Brownian bridge in R102, after the
weighted Gaussian representation has actually been constructed.
The data do not assert that the continuation has this density. -/
structure ClonePrintedBridgeData {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) where
  c : ℝ
  bound : ℝ
  hc : 0≤c
  w : T→ℝ
  hw : ∀ t,0≤w t
  hwi : Integrable w ν
  hweight : 0<∫ t,w t ∂ν
  path : Ω→T→ℝ
  tail : T→ℝ→ℝ
  hB : ∀ ω,Integrable (fun t=>|path ω t|) ν
  htt : ∀ t z,0≤tail t z
  htg : ∀ t z,|z|-bound≤tail t z
  hI : ∀ z ω,Integrable (fun t=>tail t (path ω t+w t*z)) ν
  hMeas : ∀ z,AEStronglyMeasurable (fun ω=>Real.exp (-bridgeTerminalScore ν w path tail z ω)) μ

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure T} [IsFiniteMeasure ν]
variable {Γ β q s u y : ℝ}

def clonePrintedBridgeDensity (b : ClonePrintedBridgeData μ ν) (z : ℝ) :=
  b.c * ∫ ω,Real.exp (-bridgeTerminalScore ν b.w b.path b.tail z ω) ∂μ

def clonePrintedBridgeRead (b : ClonePrintedBridgeData μ ν) (β s q u m : ℝ) :=
  ∫ z,Real.exp (m*z) ∂(gaussianReal u (Real.toNNReal (β^2*(q-s)))).withDensity
    (fun z=>ENNReal.ofReal (clonePrintedBridgeDensity b z))

set_option linter.unusedSectionVars false in
theorem clone_printed_bridge_density_bound (b : ClonePrintedBridgeData μ ν) (z : ℝ) :
    clonePrintedBridgeDensity b z ≤ b.c := by
  have h₀ (ω : Ω) : 0≤bridgeTerminalScore ν b.w b.path b.tail z ω :=
    integral_nonneg (fun t=>b.htt _ _)
  unfold clonePrintedBridgeDensity
  nth_rw 2 [← mul_one b.c]
  apply mul_le_mul_of_nonneg_left _ b.hc
  calc
    _ ≤ ∫ _ : Ω,(1:ℝ) ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun _=>(Real.exp_pos _).le) (integrable_const _)
      (ae_of_all _ fun ω=>Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ ω)))
    _ = _ := by simp

/-- The unproved physical input, when needed, is the actual
continuation's disintegration into the weighted Brownian bridge
density displayed below. Equality of the two mean laws is no longer
an assumption about their Laplace transforms: positivity, Radon–
Nikodym uniqueness and exact cancellation derive it. -/
theorem clone_native_radius_of_exact_bridge_contact (hΓ : 0<Γ) (hβ : 0<β)
    (D : Kern) (b : ClonePrintedBridgeData μ ν) (A : Measure ℝ)
    (hA : A=(clonePhysicalMeanReference Γ β D).withDensity
      (fun m=>ENNReal.ofReal (Real.exp (-β^2*q*m^2/2)*clonePrintedBridgeRead b β s q u m)))
    (hContact : A=(thermalTilt Γ hβ D s y).map (timeMean β (0:Fin 1))) :
    q≤s := by
  let R := clonePhysicalMeanReference Γ β D
  let Z := cloneThermalMeanPartition Γ β D s y
  let E := fun m : ℝ=>Real.exp (-β^2*q*m^2/2)
  let f := fun m : ℝ=>ENNReal.ofReal (E m*clonePrintedBridgeRead b β s q u m)
  let g := fun m : ℝ=>ENNReal.ofReal (Real.exp (y*m-β^2*s*m^2/2)/Z)
  let hR : IsFiniteMeasure R := clone_physical_mean_reference_finite hΓ.le hβ D
  have hZ : 0<Z := clone_thermal_mean_partition_pos hΓ.le hβ D s y
  have hd : Continuous (clonePrintedBridgeRead b β s q u) :=
    clone_bounded_density_continuous_laplace (clone_printed_bridge_density_bound b)
  have hf : Measurable f := ((show Continuous E by unfold E; fun_prop).mul hd).measurable.ennreal_ofReal
  have hg : Measurable g := by unfold g; fun_prop
  have hL : R.withDensity f=R.withDensity g :=
    hA.symm.trans (hContact.trans (clone_native_thermal_mean_density hΓ.le hβ D s y))
  have a := Measure.rnDeriv_withDensity R hf
  have k := Measure.rnDeriv_withDensity R hg
  rw [hL] at a
  have e := a.symm.trans k
  have hLaplace : (clonePrintedBridgeRead b β s q u) =ᵐ[R]
      (fun m=>Z⁻¹*Real.exp (y*m+(β^2*(q-s))*m^2/2)) := by
    filter_upwards [e] with m hm
    have hl : 0≤clonePrintedBridgeRead b β s q u m := integral_nonneg (fun z=>(Real.exp_pos _).le)
    have hr : 0≤Real.exp (y*m-β^2*s*m^2/2)/Z := div_nonneg (Real.exp_pos _).le hZ.le
    have p := congrArg ENNReal.toReal hm
    change (ENNReal.ofReal (E m*clonePrintedBridgeRead b β s q u m)).toReal =
      (ENNReal.ofReal (Real.exp (y*m-β^2*s*m^2/2)/Z)).toReal at p
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hl),ENNReal.toReal_ofReal hr] at p
    have r : Real.exp (y*m-β^2*s*m^2/2)/Z = E m*(Z⁻¹*Real.exp (y*m+(β^2*(q-s))*m^2/2)) := by
      calc
        _ = Z⁻¹ * Real.exp (y*m-β^2*s*m^2/2) := by rw [div_eq_mul_inv,mul_comm]
        _ = _ := by
          unfold E
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          ring
    rw [r] at p
    exact mul_left_cancel₀ (Real.exp_pos _).ne' p
  exact clone_bridge_excludes_positive_radius_gap μ ν hΓ hβ hZ b.hc
    (local_tilt_tame β ((β^2/2) • D) 1).1 b.hw b.hwi b.hweight b.path b.tail b.hB b.htt b.htg b.hI b.hMeas
    hLaplace

variable {ρ : ProbabilityMeasure CloneRetained} {hβ : 0<β} {x : CloneRetained} {j : ℕ}

/-- End-to-end consumer of the two exact same-ensemble hit limits.
The last hypothesis is only the still physical forward-to-Gaussian
bridge identification. It must concern this L, this s and q and
this original diagonal; an independently matched scalar law cannot
satisfy it. -/
theorem clone_same_ensemble_q_le_dual_of_exact_bridge (hΓ : 0<Γ)
    {τ σ : ProbabilityMeasure ℝ} {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
    (hPhysical : ∀ (d : ℕ),0<d→∀ (m : ℕ) (word : Fin m→Fin d) (b : Bool),
        Tendsto (fun n=>hitAverage hβ ρ j word b n x) atTop
          (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂σ.toMeasure)))
    (hThermal : cloneSharedThermalTrial Γ hβ ρ x j τ)
    (hBridge :
      let s := cloneActualDualRadius hβ x j
      s<q→∀ᵐ u ∂σ.toMeasure,∃ b : ClonePrintedBridgeData μ ν,
        (L u).map (timeMean β (0:Fin 1)) =
          (clonePhysicalMeanReference Γ β (x.1 (j,j))).withDensity
            (fun m=>ENNReal.ofReal (Real.exp (-β^2*q*m^2/2)*clonePrintedBridgeRead b β s q u m))) :
    q≤cloneActualDualRadius hβ x j := by
  by_contra! hs
  have e := clone_same_ensemble_mean_contact (hΓ:=hΓ.le) hPhysical hThermal
  have ha : ∀ᵐ u ∂σ.toMeasure, (∃ b : ClonePrintedBridgeData μ ν,
        (L u).map (timeMean β (0:Fin 1)) =
          (clonePhysicalMeanReference Γ β (x.1 (j,j))).withDensity
            (fun m=>ENNReal.ofReal (Real.exp (-β^2*q*m^2/2)*
              clonePrintedBridgeRead b β (cloneActualDualRadius hβ x j) q u m))) ∧
      (∃ y, (L u).map (timeMean β (0:Fin 1)) =
        (thermalTilt Γ hβ (x.1 (j,j)) (cloneActualDualRadius hβ x j) y).map (timeMean β (0:Fin 1))) :=
    (hBridge hs).and e
  obtain ⟨u,⟨b,hb⟩,y,hy⟩ := ha.exists
  exact hs.not_ge (clone_native_radius_of_exact_bridge_contact hΓ hβ (x.1 (j,j)) b _ hb hy)

/-- Separate same-array geometry alternative: the near-q witnesses
can replace the bridge argument, but must come from this retained x. -/
theorem clone_same_ensemble_radius_to_midpoint (hx : sampledPhysical Γ hβ ρ x) (hq : q≤1)
    (h : q≤cloneActualDualRadius hβ x j ∨ cloneSameLawTopNeighbors hβ x j q) :
    q≤cloneActualDualRadius hβ x j ∧
      cloneActualDualRadius hβ x j≤cloneCanonicalLag Γ hβ (x.1 (j,j)) (β/2) := by
  refine ⟨h.elim id (fun hNear=>clone_actual_top_le_dual_radius_of_same_law_neighbors hβ x j hq hNear
    (hx.2.2.1 j).1.2), (hx.1.2.2.2.2 j).2.2.1⟩

end SK
end
end
#print axioms SK.clone_printed_bridge_density_bound
#print axioms SK.clone_native_radius_of_exact_bridge_contact
#print axioms SK.clone_same_ensemble_q_le_dual_of_exact_bridge
#print axioms SK.clone_same_ensemble_radius_to_midpoint
