module
public import SKJointConcentration

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def FixedLag (hg : 0 ≤ Γ) (hb : 0 < β) (c : ℝ → ℝ) : Prop :=
  ∀ ρ, GridLimit hg hb ρ → ∀ᵐ z ∂(ρ : Measure _), EqOn (profile Γ hb z) c (Icc 0 β)

theorem fixed_normal (h : FixedLag hg hb c) : NormalLag β c := by
  obtain ⟨ρ,hl,_⟩ := grid_compact hg hb id tendsto_id
  obtain ⟨z,hz,a⟩ := ((grid_good hl).and (h _ hl)).exists
  have u : (0:ℝ) ∈ Icc 0 β := ⟨le_rfl,hb.le⟩
  exact ⟨(profile_cont hg hb z).continuousOn.congr a.symm,
    (a u).symm.trans ((profile_tick hg hz (origin hb)).trans (hz.diag _))⟩

theorem fixed_error (h : FixedLag hg hb c) (ht : t ∈ Icc 0 β) :
    Tendsto (jointError Γ β t (c t)) atTop (𝓝 0) := by
  apply grid_exhaustion (N := id) hg hb tendsto_id
  intro φ hp ρ l
  have a := along_grid hp.tendsto_atTop l ht
    ((continuous_id' (X := ℝ)).sub (continuous_const (y := c t))).abs
  have e : (∫ z, |profile Γ hb z t-c t| ∂(ρ : Measure _)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h ρ ⟨φ,hp.tendsto_atTop,l⟩] with z hz
    simp [hz ht]
  simp only [Pi.sub_apply,e] at a
  exact a

theorem fixed_iff_ticks (hg : 0 ≤ Γ) (hb : 0 < β) (hc : NormalLag β c) :
    FixedLag hg hb c ↔ ∀ t : Tick β, Tendsto (jointError Γ β t (c t)) atTop (𝓝 0) := by
  refine ⟨fun h t => fixed_error h t.property.1,fun e ρ hl => ?_⟩
  obtain ⟨N,hN,l⟩ := hl.subsequence
  have a (t : Tick β) : ∀ᵐ z ∂(ρ : Measure _), profile Γ hb z t = c t := by
    have i : Integrable (fun z => |profile Γ hb z t-c t|) (ρ : Measure _) :=
      profile_integral hl (fun _ : Unit => t) (fun _ => t.property.1)
        ((continuous_apply ()).sub (continuous_const (y := c t))).abs
    have w : (∫ z, |profile Γ hb z t-c t| ∂(ρ : Measure _)) = 0 :=
      tendsto_nhds_unique (along_grid hN l t.property.1
        ((continuous_id' (X := ℝ)).sub (continuous_const (y := c t))).abs) ((e t).comp hN)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) i).mp w] with z hz
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  filter_upwards [ae_all_iff.mpr a] with z hz
  intro t ht
  have p := lower_tendsto hb ht
  have w := (hc.cont _ ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨p,Eventually.of_forall fun i => (lowerTick hb i t).property.1⟩)
  exact tendsto_nhds_unique (((profile_cont hg hb z).tendsto t).comp p)
    (w.congr fun i => (hz (lowerTick hb i t)).symm)

theorem fixed_mean (h : FixedLag hg hb c) (hl : GridLimit hg hb μ) :
    EqOn (meanProfile Γ hb μ) c (Icc 0 β) := by
  intro t ht
  have a := integral_congr_ae ((h _ hl).mono fun _ e => e ht)
  exact a.trans (by simp)

-- REPORTS
end SK
end
end
#check SK.fixed_normal
#print axioms SK.fixed_normal
#check SK.fixed_error
#print axioms SK.fixed_error
#check SK.fixed_iff_ticks
#print axioms SK.fixed_iff_ticks
#check SK.fixed_mean
#print axioms SK.fixed_mean
