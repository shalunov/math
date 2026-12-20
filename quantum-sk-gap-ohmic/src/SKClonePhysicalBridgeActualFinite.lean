module
public import SKClonePhysicalBridgePathRead
public import SKClonePhysicalBridgeTerminalMixture
public import SKClonePhysicalBridgeCutConvergence
public import SKClonePhysicalBridgeTerminalFloor
public import SKClonePhysicalBridgeRegress

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Ω : Type} [MeasurableSpace Ω]
variable {Γ β s q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

theorem clone_bridge_kernel_recombine {F : ℝ→ℝ} {C : ℝ} (hF : controlledLog C F)
    (K : Kernel ℝ Ω) (n : ℕ) (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (r : ℝ) :
    cloneSpinSuffixKernel hF K n w hw r= K ∘ₖ cloneSpinSuffixKernel hF Kernel.id n w hw r := by
  induction n generalizing w with
  | zero => exact (Kernel.comp_id K).symm
  | succ n ih =>
    let H := heatTower (shiftSeq w) (fun _=>r) n F
    let hH := Classical.choose_spec (heat_tree_control (w:=shiftSeq w) n (fun _=>r) hF
      (fun i=>hw (i+1)))
    let A : Kernel ℝ ℝ := ⟨spatialLaw H (w 0) r,spatial_meas hH (hw 0) r⟩
    change cloneSpinSuffixKernel hF K n (shiftSeq w) (fun i=>hw (i+1)) r ∘ₖ A =
      K ∘ₖ (cloneSpinSuffixKernel hF Kernel.id n (shiftSeq w) (fun i=>hw (i+1)) r ∘ₖ A)
    have e := congrArg (fun B : Kernel ℝ Ω=>B ∘ₖ A) (ih (shiftSeq w) (fun j=>hw (j+1)))
    exact e.trans (Kernel.comp_assoc _ _ _)

theorem clone_bridge_original_terminal_control (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ) :
    controlledLog |printedScalarTerminal Γ β X T 0| (printedScalarTerminal Γ β X T) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun y=>
    (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
  rw [add_comm]
  exact terminal_linear hΓ hβ X T y

def clonePhysicalEndpointLaw (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (s q : ℝ) (k : ℕ) (u : ℝ) : Measure ℝ :=
  let a := clockIndex k s
  let b := clockIndex k q
  let w := fun i=>slabMass α k (a+i)
  cloneSpinSuffixKernel (clone_bridge_original_terminal_control hΓ hβ X (level k b)) Kernel.id
    (b-a) w (fun i=>(slab_unit (α:=α) k (a+i)).1) (width β k) u

instance clonePhysicalEndpointLaw_prob (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (s q : ℝ) (k : ℕ) (u : ℝ) :
    IsProbabilityMeasure (clonePhysicalEndpointLaw hΓ hβ X α s q k u) := by
  unfold clonePhysicalEndpointLaw
  infer_instance

def clonePhysicalInversePartitionEndpoint (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (s q : ℝ) (k : ℕ) (u : ℝ) :
    Measure ℝ :=
  clonePhysicalInversePartitionLaw
    (clonePhysicalEndpointLaw hΓ hβ ((β^2/2) • D) α s q k u)
    Γ β D (level k (clockIndex k q))

/-- Finite actual path law read after the normalized scalar suffix,
not a separately selected one-site law. -/
theorem clone_original_cut_read_actual_bind (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (B : History 1→ℝ) (hB : Tame B) (k : ℕ) (u : ℝ) :
    clonePhysicalCutLoopRead hΓ hβ X α s q B k u =
     ∫ p,B p ∂(clonePhysicalEndpointLaw hΓ hβ X α s q k u).bind
       (cloneOriginalTerminalKernel hΓ hβ X (level k (clockIndex k q))) := by
  let a := clockIndex k s
  let b := clockIndex k q
  let w := fun i=>slabMass α k (a+i)
  let hw : ∀ i,0≤w i := fun i=>(slab_unit (α:=α) k (a+i)).1
  let hF := clone_bridge_original_terminal_control hΓ hβ X (level k b)
  let K := cloneOriginalTerminalKernel hΓ hβ X (level k b)
  let r := width β k
  change pull r w (b-a) (printedScalarTerminal Γ β X (level k b))
      (fun y=>∫ p,B p ∂K y) u =
    ∫ p,B p ∂(K ∘ₖ cloneSpinSuffixKernel hF Kernel.id (b-a) w hw r) u
  rw [← clone_bridge_kernel_recombine]
  exact (clone_spin_suffix_kernel_read hF K hB r (b-a) w hw u).symm

set_option linter.unusedTactic false in
theorem clone_bridge_weighted_tape_inverse_law {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (r : ℝ) (n : ℕ) (a : ℕ→ℝ) (ha : ∀ i,0≤a i) (u : ℝ) :
    ((cloneSpinSuffixKernel hF Kernel.id n a ha r) u).withDensity
      (fun y=>ENNReal.ofReal (Real.exp (-F y))) =
    ((cloneBridgeWhite n).withDensity (fun p=>ENNReal.ofReal
      (Real.exp (cloneBridgeRawExponent F r n a u p-F (cloneBridgePosition r u p n))))).map
      (fun p=>cloneBridgePosition r u p n) := by
  let Z := fun p : Fin n→ℝ=>cloneBridgePosition r u p n
  let f := fun y=>ENNReal.ofReal (Real.exp (-F y))
  let R := fun p : Fin n→ℝ=>cloneBridgeRawExponent F r n a u p
  let W := fun p : Fin n→ℝ=>ENNReal.ofReal (Real.exp (R p-F (Z p)))
  have hZ : Measurable Z := (clone_bridge_position_measurable r n n).comp
    (measurable_const.prodMk measurable_id)
  have hf : Measurable f := hF.1.neg.exp.ennreal_ofReal
  have hR : Measurable R :=
    (clone_bridge_raw_exponent_measurable hF r n a ha).comp (measurable_const.prodMk measurable_id)
  have hW : Measurable W := (hR.sub (hF.1.comp hZ)).exp.ennreal_ofReal
  ext1 U hU
  change (((cloneSpinSuffixKernel hF Kernel.id n a ha r) u).withDensity f) U=
    (((cloneBridgeWhite n).withDensity W).map Z) U
  rw [withDensity_apply _ hU,Measure.map_apply hZ hU,withDensity_apply _ (hZ hU),
    ← lintegral_indicator hU,← lintegral_indicator (hZ hU),
    clone_physical_bridge_path_lintegral hF r n a ha u (hf.indicator hU)]
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (Real.exp (R p))*U.indicator f (Z p)=(Z ⁻¹' U).indicator W p
  by_cases hp : Z p∈U
  · simp only [Set.indicator_of_mem hp,Set.indicator_of_mem (show p∈Z ⁻¹' U from hp)]
    change ENNReal.ofReal (Real.exp (R p))*f (Z p)=W p
    unfold f W
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,sub_eq_add_neg]
  · simp only [Set.indicator_of_notMem hp,Set.indicator_of_notMem (show p∉Z ⁻¹' U from hp),mul_zero]

/-- Literal scale: after normalizing the actual endpoint by its own
terminal partition, the physical clipped time-mean density is exactly
its bilateral Laplace transform with original q-grid quadratic factor. -/
theorem clone_original_cut_mean_laplace_density (hΓ : 0≤Γ) (hβ : 0<β)
    (D : Kern) (k : ℕ) (u : ℝ) :
    ((clonePhysicalEndpointLaw hΓ hβ ((β^2/2) • D) α s q k u).bind
      (cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) (level k (clockIndex k q)))).map
      (timeMean β (0:Fin 1)) =
    (clonePhysicalMeanReference Γ β D).withDensity (fun m=>
      ENNReal.ofReal (Real.exp (-β^2*level k (clockIndex k q)*m^2/2))*
      ∫⁻ y,ENNReal.ofReal (Real.exp (y*m)) ∂clonePhysicalInversePartitionEndpoint hΓ hβ D α s q k u) :=
  clone_physical_terminal_mixture_mean_density hΓ hβ _ D _

set_option maxHeartbeats 1900000 in
/-- The inverse terminal partition of the actual clipped process has
a uniform exponentially decaying Gaussian density envelope, on the
literal finite variances. No independent thermal law is assumed. -/
theorem clone_original_cut_weighted_gaussian_envelope (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern)
    (hs : s∈Icc (0:ℝ) 1) {z : ↥Band} (hz : z∈α.support)
    (hq : z.val∈Icc (0:ℝ) 1) (hGap : s<z.val) (u : ℝ) :
    ∃ δ>0,∃ C>0,∀ᶠ k in atTop,
      clonePhysicalInversePartitionEndpoint hΓ hβ D α s z.val k u ≤
      (gaussianReal u (Real.toNNReal (((clockIndex k z.val-clockIndex k s:ℕ):ℝ)*(width β k)^2))).withDensity
        (fun y=>ENNReal.ofReal (C*Real.exp (-δ*|y|))) := by
  obtain ⟨δ,hδ,event⟩ := clone_original_bridge_grid_uniform_positive hs hz hq hGap
  let X := (β^2/2) • D
  obtain ⟨L,hL⟩ := clone_original_physical_bridge_terminal_floor hΓ hβ X
  refine ⟨δ,hδ,Real.exp L*(2*Real.exp (|u|+β^2/2)),by positivity,?_⟩
  filter_upwards [event] with k hk
  let a := clockIndex k s
  let b := clockIndex k z.val
  let n := b-a-1
  let A := fun i=>slabMass α k (a+i)
  let r := width β k
  let T := level k b
  let F := printedScalarTerminal Γ β X T
  let hF := clone_bridge_original_terminal_control hΓ hβ X T
  have hba : n+1=b-a := by dsimp [n,a,b]; omega
  have ha : Monotone A := fun i j hij=>clone_physical_bridge_slab_monotone α k (Nat.add_le_add_left hij _)
  have hA (i : ℕ) : 0≤A i := (slab_unit (α:=α) k (a+i)).1
  have hA₁ : A n≤1 := (slab_unit (α:=α) k (a+n)).2
  have hSlope : δ≤cloneBridgeRegressionSlope n A := by
    simpa only [clone_bridge_grid_slope_eq_prefix_average α s z.val k,cloneBridgeRegressionSlope] using hk.2
  have hT : T≤1 := (left_index k hq).2.1.trans hq.2
  have hB : ((n:ℝ)+1)*r^2≤β^2 := by
    have hn : n+1≤k+1 := hba.trans_le ((Nat.sub_le _ _).trans (left_index k hq).1)
    rw [show ((n:ℝ)+1)=((n+1:ℕ):ℝ) by simp]
    have he : ((n+1:ℕ):ℝ)/((k:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
    rw [show r^2=β^2/((k:ℝ)+1) by
      dsimp [r]; rw [clone_original_unit_grid_width_variance β k 0]; simp [level,div_eq_mul_inv]]
    calc
      _ = β^2*(((n+1:ℕ):ℝ)/((k:ℝ)+1)) := by ring
      _ ≤ β^2 := mul_le_of_le_one_right (sq_nonneg _) he
  let W := fun p : Fin (n+1)→ℝ=>ENNReal.ofReal (Real.exp
    (cloneBridgeRawExponent F r (n+1) A u p-F (cloneBridgePosition r u p (n+1))))
  have hW : Measurable W := by
    have hR : Measurable (fun p : Fin (n+1)→ℝ=>cloneBridgeRawExponent F r (n+1) A u p) :=
      (clone_bridge_raw_exponent_measurable hF r (n+1) A hA).comp (measurable_const.prodMk measurable_id)
    have hZ : Measurable (fun p : Fin (n+1)→ℝ=>cloneBridgePosition r u p (n+1)) :=
      (clone_bridge_position_measurable r (n+1) (n+1)).comp (measurable_const.prodMk measurable_id)
    exact (hR.sub (hF.1.comp hZ)).exp.ennreal_ofReal
  have hE (p : Fin (n+1)→ℝ) : W p≤ENNReal.ofReal (Real.exp L*
      Real.exp (-|cloneBridgeWeightedPosition n A r u p|)) := by
    unfold W
    rw [← Real.exp_add,Real.exp_sub]
    exact ENNReal.ofReal_le_ofReal (clone_bridge_original_score_envelope hF A ha (hA 0) hA₁ r L u (hL T hT) p)
  have hh := clone_bridge_weighted_tape_endpoint_envelope n A ha (hA 0) hA₁ r u
    (Real.exp L) (β^2) δ (Real.exp_pos _).le hδ.le hSlope hB W hW hE
  rw [← clone_bridge_weighted_tape_inverse_law hF r (n+1) A hA u] at hh
  change ((cloneSpinSuffixKernel hF Kernel.id (b-a) A hA r) u).withDensity
      (fun y=>ENNReal.ofReal (Real.exp (-F y)))≤
    (gaussianReal u (Real.toNNReal (((b-a:ℕ):ℝ)*r^2))).withDensity _
  rw [← hba,Nat.cast_succ]
  convert hh using 2
  funext y
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  congr 1
  ring

end SK
end
end
#print axioms SK.clone_bridge_kernel_recombine
#print axioms SK.clone_bridge_original_terminal_control
#print axioms SK.clone_original_cut_read_actual_bind
#print axioms SK.clone_bridge_weighted_tape_inverse_law
#print axioms SK.clone_original_cut_weighted_gaussian_envelope
#print axioms SK.clone_original_cut_mean_laplace_density
