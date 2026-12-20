module
public import SKContinuumPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def unitProfile (Γ : ℝ) (hb : 0 < β) (z : GridSpace β) (y : ℝ × ℝ) :=
  limitQ Γ hb z (β*y.1) (β*y.2)

theorem unit_cont (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) :
    Continuous (unitProfile Γ hb z) :=
  by
    change Continuous (profile Γ hb z ∘ fun y : ℝ × ℝ => |β*y.1-β*y.2|)
    apply Continuous.comp (profile_cont hg hb z)
    fun_prop

theorem clock_ext {f g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous g) (e : f =ᵐ[clock] g) :
    EqOn f g (Icc 0 1) := by
  have a : EqOn f g (Ioc 0 1) :=
    Measure.eqOn_of_ae_eq (μ := volume) e hf.continuousOn hh.continuousOn (by
      rw [interior_Ioc,closure_Ioo zero_ne_one];exact Ioc_subset_Icc_self)
  have l := closure_minimal (show Ioc (0:ℝ) 1 ⊆ {x | f x = g x} from fun _ hx => a hx)
    (isClosed_eq hf hh)
  rw [closure_Ioc zero_ne_one] at l
  exact fun _ h => l h

theorem square_ext {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hh : Continuous g)
    (e : f =ᵐ[clock2] g) : EqOn f g (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  apply clock_ext (hf.comp (continuous_id.prodMk (continuous_const (y := y))))
    (hh.comp (continuous_id.prodMk continuous_const)) _ hx
  filter_upwards [Measure.ae_ae_of_ae_prod e] with a ha
  exact clock_ext (hf.comp ((continuous_const (y := a)).prodMk continuous_id))
    (hh.comp (continuous_const.prodMk continuous_id)) ha hy

theorem lag_from_block (hg : 0 ≤ Γ) {z w : GridSpace β}
    (e : unitProfile Γ hb z =ᵐ[clock2] unitProfile Γ hb w) :
    EqOn (profile Γ hb z) (profile Γ hb w) (Icc 0 β) := by
  intro t ht
  have u : (0,t/β) ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    ⟨⟨le_rfl,zero_le_one⟩,div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  simpa only [unitProfile,limitQ,mul_zero,mul_div_cancel₀ _ hb.ne',zero_sub,abs_neg,
    abs_of_nonneg ht.1] using square_ext (unit_cont hg hb z) (unit_cont hg hb w) e u

def PhysicalCenter (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) : Prop :=
  ∀ ρ, GridLimit hg hb ρ → ∀ᵐ z ∂(ρ : Measure _), unitProfile Γ hb z =ᵐ[clock2] D

theorem center_fixes_lag {D : Kern} (h : PhysicalCenter hg hb D) :
    ∃ c, FixedLag hg hb c ∧ (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D := by
  obtain ⟨ρ,hl,_⟩ := grid_compact hg hb id tendsto_id
  obtain ⟨w,hw⟩ := (h _ hl).exists
  exact ⟨profile Γ hb w,fun _ hμ => (h _ hμ).mono fun _ hz =>
    lag_from_block hg (hz.trans hw.symm),hw⟩

theorem selected_physical_law {D : Kern} (h : PhysicalCenter hg hb D)
    (hN : Tendsto N atTop atTop) (pos : ∀ k, 0 < N k) :
    ∃ c ν, FixedLag hg hb c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
      SpectralLimit β c ν ∧ WeakInProb (fun k => bondLaw (N k))
        (fun k => bondSpectrum (pos k) Γ β) ν ∧
      Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  obtain ⟨c,a,b⟩ := center_fixes_lag h
  obtain ⟨_,ν,m,_,q,_,u⟩ := physical_after_selection a hN pos
  exact ⟨c,ν,a,b,m,q,u⟩

-- REPORTS
end SK
end
end
#check SK.unit_cont
#print axioms SK.unit_cont
#check SK.clock_ext
#print axioms SK.clock_ext
#check SK.square_ext
#print axioms SK.square_ext
#check SK.lag_from_block
#print axioms SK.lag_from_block
#check SK.center_fixes_lag
#print axioms SK.center_fixes_lag
#check SK.selected_physical_law
#print axioms SK.selected_physical_law
