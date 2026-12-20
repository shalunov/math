module
public import SKDNormalizeRow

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
variable {ξ : Measure T} [IsProbabilityMeasure ξ] {κ : Kernel T GramPoint} [IsMarkovKernel κ]
variable {Y : P → GramPoint → ℝ}

def physicalBatchPassage (hg : 0 ≤ Γ) (hb : 0 < β) (M φ : ℕ → ℕ)
    (ξ : Measure T) (μ : Measure P) (κ : Kernel T GramPoint) (Y : P → GramPoint → ℝ) :=
  ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
    ∃ Z : ℕ → ℝ,
      (∀ L : ℕ, 0 < L → Tendsto (fun k => ∫ z, dataResponse β (finiteSiteTest F) z
        ∂(physicalDataLaw hg hb l L (M (φ k))).toMeasure) atTop (𝓝 (Z L))) ∧
      Tendsto Z atTop (𝓝 (commonFieldValue Γ hb ξ μ κ Y l F))

variable {φ : ℕ → ℕ}
theorem batch_initial (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (u : StrictMono φ) (t : physicalBatchPassage hg hb M φ ξ μ κ Y)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (b : ∀ B, |F B| ≤ 1)
    (g : ∀ᵐ z ∂successorMeasure hg hb ξ μ κ h, m = 0 ∨ decodedGram hb z.2) :
    (∫ x, finiteSiteTest F (markedRead (initialPins d) l x) ∂ρ.toMeasure) =
      ∫ z, F (panelRead (initialPins d) z.1) * biasWord Γ hb (initialPins d) l z
        ∂(successorLaw hg hb ξ μ κ h).toMeasure := by
  obtain ⟨Z,w,p⟩ := t d m l F b
  exact (original_fixed_passage a (initialPins d) l F b u.tendsto_atTop w p).trans
    (normalized_joint_read hg h v l F g).symm

theorem batch_marginal (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (u : StrictMono φ) (t : physicalBatchPassage hg hb M φ ξ μ κ Y) :
    (successorLaw hg hb ξ μ κ h).toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
  let π := successorLaw hg hb ξ μ κ h
  have z (n : ℕ) (F : PinPanel n →ᵇ ℝ) (b : ∀ B, |F B| ≤ 1) :
      (∫ x, F (panelRead (initialPins n) x.1) ∂ρ.toMeasure) =
        ∫ x, F (panelRead (initialPins n) x.1) ∂π.toMeasure := by
    let l := (Fin.elim0 : Fin 0 → Fin n)
    have w := batch_initial a h v u t l F b (.of_forall fun _ => Or.inl rfl)
    have i : cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0) =
        cloneGlobalMomentKey (initialPins n) l := by
      unfold cloneGlobalMomentKey
      congr 1
      exact Subsingleton.elim _ _
    rw [← empty_label a F,i]
    have j (x : BiasTape) : biasWord Γ hb (initialPins n) l x = 1 := by
      simp only [biasWord,Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,
        idle_power hg,Finset.prod_const_one]
    simp_rw [j,mul_one] at w
    exact w
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro A
  apply tendsto_nhds_unique (block_pad_integral _ A)
  apply (block_pad_integral _ A).congr
  intro n
  let F := panelWeight A n
  let c := ‖F‖ + 1
  have p : 0 < c := by unfold c;positivity
  let G := c⁻¹ • F
  have b (B : PinPanel n) : |G B| ≤ 1 := by
    change |c⁻¹ * F B| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one,← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have e := z n G b
  change (∫ x, c⁻¹ * F (panelRead (initialPins n) x.1) ∂ρ.toMeasure) =
    ∫ x, c⁻¹ * F (panelRead (initialPins n) x.1) ∂π.toMeasure at e
  rw [integral_const_mul,integral_const_mul] at e
  have r (W : Type) [MeasurableSpace W] (sigma : Measure (FullBlocks × W)) :
      (∫ B, F (panelRead (initialPins n) B) ∂sigma.map Prod.fst) =
      ∫ x, F (panelRead (initialPins n) x.1) ∂sigma :=
    integral_map (f:=fun B => F (panelRead (initialPins n) B)) measurable_fst.aemeasurable
      (F.continuous.comp (panel_continuous _)).aestronglyMeasurable
  exact (r _ ρ.toMeasure).trans ((mul_left_cancel₀ (inv_ne_zero p.ne') e).trans (r _ π.toMeasure).symm)

-- REPORTS
end SK
end
end
#check SK.batch_initial
#print axioms SK.batch_initial
#check SK.batch_marginal
#print axioms SK.batch_marginal
