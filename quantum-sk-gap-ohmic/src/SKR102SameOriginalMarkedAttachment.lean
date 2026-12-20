module

public import SKR102SameMarkedGrid
public import SKR102OriginalMarkedSampledPricing

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology Classical
namespace SK

set_option maxHeartbeats 1200000

/-- Genuinely sampled diagonals of the original normalized fixed-K
retained weak limit are literally the unique original stationary
center; no corresponding corrected array appears in this proof. -/
theorem r102_actual_fixed_mark_retained_diagonal_of_unique
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (uniq : ∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y) :
    ∀ᵐ x ∂ρ.toMeasure,∀ j : ℕ,x.1 (j,j)=Y := by
  filter_upwards [Measure.support_mem_ae (μ:=ρ.toMeasure)] with x hx
  intro j
  exact uniq _ (r102_original_retained_marked_support_optimizer hg hb K N hN i hρ hx j)

/-- The sealed original marked geometry's exact retained clock.
Only data on the true stationary physical mark are consumed. -/
theorem r102_actual_fixed_mark_clock
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (uniq : ∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y)
    (F : C(AddCircle (1:ℝ),ℝ)) (hEven : ∀ v,F (-v)=F v)
    (hF : (fun v:ℝ×ℝ=>F ((v.2:AddCircle (1:ℝ))-(v.1:AddCircle (1:ℝ))))=ᵐ[clock2] Y)
    (hBound : ∀ t∈Icc (0:ℝ) 1,|F (t:AddCircle (1:ℝ))|≤1)
    (hStatic : ∀ᵐ x ∂ρ.toMeasure,∀ j l : ℕ,j≠l→x.1 (j,l)=cloneStaticProjection hb (x.1 (j,l))) :
    ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>r102MarkedOrdinaryLag β F) :=
  r102_original_marked_retained_clock_of_singleton hb F hEven hF hBound
    (r102_actual_fixed_mark_retained_diagonal_of_unique hg hb N hN i hρ uniq) hStatic

/-- Actual grid attachment on the exact same marked ρ. The new local
estimate to get GridGood is the original sharp clock bound, rather
than any unmarked GridLimit or an abstract dictionary of test moments. -/
theorem r102_actual_fixed_mark_clock_and_grid
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (uniq : ∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y)
    (F : C(AddCircle (1:ℝ),ℝ)) (hEven : ∀ v,F (-v)=F v)
    (hF : (fun v:ℝ×ℝ=>F ((v.2:AddCircle (1:ℝ))-(v.1:AddCircle (1:ℝ))))=ᵐ[clock2] Y)
    (hBound : ∀ t∈Icc (0:ℝ) 1,|F (t:AddCircle (1:ℝ))|≤1)
    (one : F 0=1)
    (lip : ∀ s t : ℝ,t∈Icc (0:ℝ) β → s∈Icc (0:ℝ) β →
      |r102MarkedOrdinaryLag β F s-r102MarkedOrdinaryLag β F t|≤2*Γ*|s-t|)
    (hStatic : ∀ᵐ x ∂ρ.toMeasure,∀ j l : ℕ,j≠l→x.1 (j,l)=cloneStaticProjection hb (x.1 (j,l))) :
    ∃ z : GridSpace β,GridGood Γ hb z ∧
      EqOn (profile Γ hb z) (r102MarkedOrdinaryLag β F) (Icc 0 β) ∧
      ∀ᵐ x ∂ρ.toMeasure, R102MarkedRetainedClock hb x (fun _=>r102MarkedOrdinaryLag β F) ∧
        ∀ j : ℕ,unitProfile Γ hb z=ᵐ[clock2] x.1 (j,j) := by
  let H := r102MarkedOrdinaryLag β F
  have b (t : ℝ) (ht : t∈Icc (0:ℝ) β) : |H t|≤1 :=
    hBound _ ⟨div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  have hNorm : H 0=1 := by simpa only [H,r102MarkedOrdinaryLag,zero_div,AddCircle.coe_zero] using one
  refine ⟨r102MarkedGrid H b,
    r102_marked_grid_good hg hb H b hNorm (fun t _=>r102_marked_ordinary_lag_fold hb F hEven t) lip,
    r102_marked_profile_grid_eq hg hb H b (r102_marked_ordinary_lag_cont β F) lip,?_⟩
  filter_upwards [r102_actual_fixed_mark_clock hg hb N hN i hρ uniq F hEven hF hBound hStatic] with x hx
  exact ⟨hx,fun j=>r102_marked_grid_unit_profile hg hb H b (r102_marked_ordinary_lag_cont β F) lip (hx.diagonal j)⟩

end SK
end
#print axioms SK.r102_actual_fixed_mark_retained_diagonal_of_unique
#print axioms SK.r102_actual_fixed_mark_clock
#print axioms SK.r102_actual_fixed_mark_clock_and_grid
