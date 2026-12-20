module

public import SKClonePrimalMarkedThermalReceiver
public import SKClonePrimalMarkedGroupGeometry
public import SKR102OriginalMarkedSampledPricing
public import SKClonePrimalMarkedPriceCapInterface

@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

set_option maxHeartbeats 2100000

/-- The original positive-mark thermal input, on its own retained law;
one conditional bias measure serves all group sizes and words. -/
def R102PrimalMarkedThermalWords {Γ β : ℝ} (hb : 0<β)
    (K : Kern) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ) : Prop :=
    ∀ᵐ x ∂ρ.toMeasure, ∃ (τ : ProbabilityMeasure ℝ) (r : (d : ℕ)→ℕ→(Fin d ↪ ℕ)),
      ∀ d,2≤d →
        Tendsto (fun n=>panelRead (r d n) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
        ∀ m (l : Fin m → Fin d), Tendsto
          (fun n=>restoredMean ρ x (cloneGlobalMomentKey (r d n) l)) atTop
          (𝓝 (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
            (Finset.univ.filter (fun a : Fin m => l a = i)).card
            ∂thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K (x.1 (j,j)))
              (cloneActualDualRadius hb x j) y) ∂τ.toMeasure))
private theorem clone_primal_marked_grid_midpoint_eq {Γ β : ℝ} (hb : 0<β) (hg : 0≤Γ)
    {Y : Kern} {w : GridSpace β} {H : ℝ→ℝ}
    (hw : unitProfile Γ hb w =ᵐ[clock2] Y)
    (hW : ∀ t ∈ Icc (0:ℝ) β, |profile Γ hb w t|≤1)
    (hH : (fun v : ℝ×ℝ=>H |β*v.1-β*v.2|) =ᵐ[clock2] Y)
    (hC : Continuous H) (hB : ∀ t∈Icc (0:ℝ) β, |H t|≤1) :
    profile Γ hb w (β/2)=H (β/2) := by
  have hL (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : β*s∈Icc (0:ℝ) β :=
    ⟨mul_nonneg hb.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hb.le).trans_eq (mul_one _)⟩
  have gap (x : ℝ×ℝ) (hx : x∈cloneUnitSquare) : |β*x.1-β*x.2|∈Icc (0:ℝ) β := by
    have a := hL _ hx.1
    have b := hL _ hx.2
    exact ⟨abs_nonneg _,abs_sub_le_iff.mpr
      ⟨by linarith only [a.2,b.1],by linarith only [a.1,b.2]⟩⟩
  have cA := unit_cont hg hb w
  have cf : Continuous (fun v : ℝ×ℝ=>H |β*v.1-β*v.2|) :=
    hC.comp (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).abs)
  have t0 : (0:ℝ)∈Icc 0 1 := by norm_num
  have t1 : (1/2:ℝ)∈Icc 0 1 := by norm_num
  have a := (clone_representative_pin t0 t1 Y (unitProfile Γ hb w) hw cA.measurable
    (fun x hx=>hW _ (gap x hx)) cA.continuousAt.continuousWithinAt).2
  have b := (clone_representative_pin t0 t1 Y (fun v=>H |β*v.1-β*v.2|) hH cf.measurable
    (fun x hx=>hB _ (gap x hx)) cf.continuousAt.continuousWithinAt).2
  have eq := a.symm.trans b
  change profile Γ hb w |β*0-β*(1/2)|=H |β*0-β*(1/2)| at eq
  rwa [show |β*0-β*(1/2)|=β/2 by
    rw [mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    ring] at eq

/-- The exact sampled price/cap of R102 Ch4:1293–1344 for a positive
external mark. The scalar minimizer is priced at the actual sampled
physical diagonal, while the original reflected midpoint and the
same-ensemble thermal property refer only to its actual primal law. -/
theorem clone_primal_marked_sampled_price_cap_of_thermal
    {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) {K : Kern} (hK : positiveClock K)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x))
    (hStatic : RayPhysicalStatic Γ β K) (j : ℕ)
    (hGrid : ∀ᵐ x ∂ρ.toMeasure,∃ w : GridSpace β,GridGood Γ hb w ∧
      unitProfile Γ hb w=ᵐ[clock2] x.1 (j,j) ∧
      ∀ t∈Icc (0:ℝ) β, |profile Γ hb w t|≤1)
    (hThermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j) :
    R102PrimalMarkedPriceCap (Γ:=Γ) hb K ρ j := by
  filter_upwards [hClock,hGrid,hThermal,
    clone_primal_marked_on_fiber hρ,r102_retained_marked_norm hg.le hb N i hρ,
    clone_primal_marked_group_geometry hRP hN hρ H hClock,
    r102_original_retained_marked_sampled_price hg.le hb K N hN i hρ hStatic] with x hC hG hT hF hNorm hGeom hPrice
  obtain ⟨w,hw,hW,hBound⟩ := hG
  obtain ⟨τ,r,hr⟩ := hT
  obtain ⟨hs,hm,hResidual,_,_⟩ := hGeom j
  obtain ⟨hOpt,α,z,hα,hX,_⟩ := hPrice j
  let s := cloneActualDualRadius hb x j
  let T := max s z.val
  have hR : positiveClock (x.1 (j,j)-T • probeMark hb 0) := by
    unfold T
    rcases le_total s z.val with e|e
    · rw [max_eq_right e]
      exact hα.2.2
    · rw [max_eq_left e]
      exact hResidual
  have hT0 : T∈Icc (0:ℝ) 1 :=
    ⟨hs.1.trans (le_max_left _ _),(clone_static_terminal_norm_floor hb _ hR).trans (hNorm (j,j))⟩
  have hz : z.val≤s := clone_primal_marked_top_of_restored_thermal hg hb hK hN hρ hF j
    hα hs hT0 (le_max_left _ _) (le_max_right _ _) hR hOpt hX τ r hr
  have hMid := clone_primal_marked_grid_midpoint_eq hb hg.le hW hBound
    (hC.diagonal j) (hC.continuous j) (hC.bound j)
  exact ⟨w,α,z,hw,hW,hBound,hα,hX,hz.trans (hm.trans_eq hMid.symm)⟩

end SK
end
#print axioms SK.clone_primal_marked_sampled_price_cap_of_thermal
