module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKWardPassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

theorem fixed_square (h : FixedLag hg hb c) (ht : t ∈ Icc 0 β) :
    Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
      ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0) := by
  apply grid_exhaustion (N := id) hg hb tendsto_id
  intro φ hp ρ l
  have a := along_grid hp.tendsto_atTop l ht (F := fun x => (x-c t)^2) (by fun_prop)
  have e : (∫ z, (profile Γ hb z t-c t)^2 ∂(ρ : Measure _)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h ρ ⟨φ,hp.tendsto_atTop,l⟩] with z hz
    simp [hz ht]
  rw [e] at a
  exact a

theorem pair_sample (pos : ∀ k, 0 < N k)
    (h : NearReal (fun k => disorder (N k))
      (fun k g => thermalLag β (orderedSpectrum (pos k) Γ β g) t) (c t)) :
    NearReal (fun k => bondLaw (N k))
      (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t) := by
  intro ε he
  apply Tendsto.congr _ (h ε he)
  intro k
  have m : MeasurableSet {J | ε < |thermalLag β (bondSpectrum (pos k) Γ β J) t - c t|} :=
    measurableSet_lt measurable_const ((bond_lag_cont (pos k) Γ β t).measurable.sub measurable_const).abs
  dsimp only
  rw [← original_law,Measure.map_apply (Measurable.of_eval coupling_meas) m]
  simp_rw [original_spectrum];rfl

theorem unmarked_response (hg : 0 ≤ Γ) (h : SecantUpper Γ hb K)
    (m : Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2))) :
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] K ∧ SpectralLimit β c ν ∧
      c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ)) ∧
      (Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2) ∧
      (∀ t ∈ Icc 0 β, Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ pos : ∀ k, 0 < N k,
        (∀ t ∈ Icc 0 β, NearReal (fun k => bondLaw (N k))
          (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t)) ∧
        WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  obtain ⟨c,f,q⟩ := center_fixes_lag (pressure_selects hg h m)
  have hn : ∀ k : ℕ, 0 < k+1 := Nat.succ_pos
  obtain ⟨a,ν,s,_,_,_,l⟩ := physical_after_selection f (N := Nat.succ) (tendsto_add_atTop_nat 1) hn
  obtain ⟨u,v,sym,kms⟩ := closed_endpoints hb s
  refine ⟨c,ν,f,a,q,s,u,v,sym,kms,ward_integrable (mean_ward_limit hn l),
    fun _ ht => fixed_square f ht,?_⟩
  intro N hN pos
  obtain ⟨_,z,r,i,b,_,e⟩ := physical_after_selection f hN pos
  have eq : z = ν := ProbabilityMeasure.toMeasure_injective (s.2 _ r.1)
  subst z
  exact ⟨fun t ht => pair_sample pos (i t ht),b,e⟩

-- REPORTS
end SK
end
end
#check SK.fixed_square
#print axioms SK.fixed_square
#check SK.pair_sample
#print axioms SK.pair_sample
#check SK.unmarked_response
#print axioms SK.unmarked_response
