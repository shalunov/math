module
public import SKDInitial

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
variable {π : ProbabilityMeasure BiasTape}

theorem initial_marginal (a : atLastSite hg hb M ν ρ η) (v : initialResponses Γ hb ρ π) :
    π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  have u := ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable
    (μ:=ρ.toMeasure.map Prod.fst)
  rw [integral_map (f:=fun A => panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable u,
      integral_map (f:=fun A => panelWeight F n (panelRead (initialPins n) A)) measurable_fst.aemeasurable
        ((panelWeight F n).continuous.comp (panel_continuous (initialPins n))).aestronglyMeasurable]
  have e := initial_padded hg v (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0) (panelWeight F n)
  rw [empty_label a] at e
  simpa only [biasWord,Finset.univ_eq_empty,Finset.prod_empty,mul_one,Function.comp_apply] using e

theorem initial_cylinder (a : atLastSite hg hb M ν ρ η) (v : initialResponses Γ hb ρ π) :
    cylinderBias Γ hb ρ π :=
  ⟨initial_marginal a v,fun _ _ _ => initial_padded hg v⟩

theorem original_fixed_passage (a : atLastSite hg hb M ν ρ η) (r : Fin d ↪ ℕ)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (b : ∀ B, |F B| ≤ 1)
    {φ : ℕ → ℕ} (u : Tendsto φ atTop atTop) {Z : ℕ → ℝ} {y : ℝ}
    (e : ∀ L : ℕ, 0 < L → Tendsto (fun k => ∫ z, dataResponse β (finiteSiteTest F) z
      ∂(physicalDataLaw hg hb l L (M (φ k))).toMeasure) atTop (𝓝 (Z L)))
    (p : Tendsto Z atTop (𝓝 y)) :
    (∫ x, finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure) = y := by
  let c := ∫ x, finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure
  have t : Tendsto (fun L : ℕ => 4 * Real.exp (2*(d:ℝ)^2*β^2) / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q : (y - c)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((p.sub (tendsto_const_nhds (x:=c))).pow 2) t
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : NeZero L := ⟨hL.ne'⟩
    apply le_of_tendsto (((e L hL).sub ((a.2.2 _ _ r l (finiteSiteTest F)).comp u)).pow 2)
    filter_upwards [(a.1.comp u).eventually (eventually_gt_atTop 0)] with k h
    change ( (∫ z, dataResponse β (finiteSiteTest F) z ∂(physicalDataLaw hg hb l L (M (φ k))).toMeasure)
      - successorReading Γ β (M (φ k)) l (finiteSiteTest F))^2 ≤ _
    change 0 < M (φ k) at h
    rw [data_law_identity hg hb h l _ (finite_site_cap b)]
    exact marked_batch_error hg hb h l _ (finite_site_cap b)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _)))).symm

-- REPORTS
end SK
end
end
#check SK.initial_marginal
#print axioms SK.initial_marginal
#check SK.initial_cylinder
#print axioms SK.initial_cylinder
#check SK.original_fixed_passage
#print axioms SK.original_fixed_passage
