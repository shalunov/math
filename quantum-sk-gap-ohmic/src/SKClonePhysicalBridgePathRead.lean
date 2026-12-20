module
public import SKClonePhysicalBridgePathCoordinates
public import SKCloneOriginalPhysicalPredictedFiberSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

private theorem clone_bridge_path_integrand_measurable {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (w : ℕ→ℝ) (hw : ∀ i,0≤w i)
    (r : ℝ) (n : ℕ) {G : ℝ→ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun a : ℝ×(Fin n→ℝ)=>ENNReal.ofReal
      (Real.exp (cloneBridgeRawExponent F r n w a.1 a.2))*G (cloneBridgePosition r a.1 a.2 n)) :=
  ((clone_bridge_raw_exponent_measurable hF r n w hw).exp.ennreal_ofReal).mul
    (hG.comp (clone_bridge_position_measurable r n n))

set_option maxHeartbeats 2200000 in
/-- The endpoint of the actual recursively normalized Pass12 heat
steps is the original white finite tape weighted by the product of
the physical transition densities. Positive tests need not be bounded. -/
theorem clone_physical_bridge_path_lintegral {F : ℝ→ℝ} {C : ℝ} (hF : controlledLog C F)
    (r : ℝ) (n : ℕ) (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (x : ℝ)
    {G : ℝ→ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y,G y ∂cloneSpinSuffixKernel hF Kernel.id n w hw r x)=
      ∫⁻ p,ENNReal.ofReal (Real.exp (cloneBridgeRawExponent F r n w x p))*
        G (cloneBridgePosition r x p n) ∂cloneBridgeWhite n := by
  induction n generalizing w x with
  | zero =>
    simp [cloneSpinSuffixKernel,Kernel.id_apply,cloneBridgeRawExponent,clone_bridge_position_zero]
  | succ n ih =>
    let H := heatTower (shiftSeq w) (fun _=>r) n F
    let hH := Classical.choose_spec (heat_tree_control (w:=shiftSeq w) n (fun _=>r)
      hF (fun i=>hw (i+1)))
    let K : Kernel ℝ ℝ := ⟨spatialLaw H (w 0) r,spatial_meas hH (hw 0) r⟩
    let K' := cloneSpinSuffixKernel hF Kernel.id n (shiftSeq w) (fun i=>hw (i+1)) r
    let P := fun y p=>ENNReal.ofReal
      (Real.exp (cloneBridgeRawExponent F r n (shiftSeq w) y p))*G (cloneBridgePosition r y p n)
    have hP : Measurable (Function.uncurry P) :=
      clone_bridge_path_integrand_measurable hF (shiftSeq w) (fun i=>hw (i+1)) r n hG
    let A := fun y=>ENNReal.ofReal (Real.exp (w 0*(H y-massStep (w 0) r H x)))
    have hA : Measurable A := by
      unfold A
      exact (measurable_const.mul (hH.1.sub measurable_const)).exp.ennreal_ofReal
    have hI : Measurable (fun y=>∫⁻ p,P y p ∂cloneBridgeWhite n) := hP.lintegral_prod_right'
    change (∫⁻ y,G y ∂(K' ∘ₖ K) x)=_
    rw [Kernel.lintegral_comp _ _ _ hG]
    simp_rw [show ∀ y, (∫⁻ z,G z ∂K' y)=∫⁻ p,P y p ∂cloneBridgeWhite n
      from fun y=>ih (shiftSeq w) (fun i=>hw (i+1)) y]
    change (∫⁻ y,(∫⁻ p,P y p ∂cloneBridgeWhite n) ∂spatialLaw H (w 0) r x)=_
    rw [clone_physical_bridge_step_density hH r (w 0) x,
      lintegral_withDensity_eq_lintegral_mul _ hA hI]
    have hh := clone_physical_bridge_affine_normal x r
    rw [← hh.map_eq,lintegral_map (hA.mul hI) hh.measurable]
    let R := fun p : Fin (n+1)→ℝ=>ENNReal.ofReal
      (Real.exp (cloneBridgeRawExponent F r (n+1) w x p))*G (cloneBridgePosition r x p (n+1))
    have hR : Measurable R :=
      (clone_bridge_path_integrand_measurable hF w hw r (n+1) hG).comp
        (measurable_const.prodMk measurable_id)
    have hhead := clone_bridge_white_head_split n
    change _=∫⁻ p,R p ∂cloneBridgeWhite (n+1)
    rw [← hhead.map_eq,lintegral_map hR hhead.measurable]
    have hRP : Measurable (fun a : ℝ×(Fin n→ℝ)=>R (Fin.cons a.1 a.2)) :=
      hR.comp hhead.measurable
    rw [lintegral_prod (fun a : ℝ×(Fin n→ℝ)=>R (Fin.cons a.1 a.2)) hRP.aemeasurable]
    apply lintegral_congr
    intro z
    change A (x+r*z)*(∫⁻ p,P (x+r*z) p ∂cloneBridgeWhite n)=
      ∫⁻ p,R (Fin.cons z p) ∂cloneBridgeWhite n
    have hPz : Measurable (P (x+r*z)) := by
      change Measurable (Function.uncurry P ∘ (fun p : Fin n→ℝ => (x+r*z,p)))
      exact hP.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hPz]
    apply lintegral_congr
    intro p
    unfold R A P
    rw [clone_bridge_position_head]
    simp only [cloneBridgeRawExponent,Fin.cons_zero,Fin.cons_succ]
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]

end SK
end
end
#print axioms SK.clone_physical_bridge_path_lintegral
