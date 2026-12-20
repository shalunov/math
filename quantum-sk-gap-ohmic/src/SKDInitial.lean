module
public import SKDPadding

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

def initialResponses (Γ : ℝ) (hb : 0 < β) (ρ : ProbabilityMeasure CloneRetained)
    (π : ProbabilityMeasure BiasTape) :=
  ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
    (∫ x, finiteSiteTest F (markedRead (initialPins d) l x) ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u ∂π.toMeasure

theorem initial_unscaled (v : initialResponses Γ hb ρ π) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins d) x.1) * labelMoment true (cloneGlobalMomentKey (initialPins d) l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u ∂π.toMeasure := by
  let c := ‖F‖+1
  have p : 0 < c := by unfold c;positivity
  let G := c⁻¹ • F
  have b (B : PinPanel d) : |G B| ≤ 1 := by
    change |c⁻¹ * F B| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
    rw [← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have a := v d m l G b
  change (∫ x, c⁻¹ * F (panelRead (initialPins d) x.1) * labelMoment true (cloneGlobalMomentKey (initialPins d) l) x
     ∂ρ.toMeasure) = ∫ u, c⁻¹ * F (panelRead (initialPins d) u.1) *
       biasWord Γ hb (initialPins d) l u ∂π.toMeasure at a
  simp only [mul_assoc,integral_const_mul] at a
  exact mul_left_cancel₀ (inv_ne_zero p.ne') a

theorem initial_padded (hg : 0 ≤ Γ) (v : initialResponses Γ hb ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel n →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins n) x.1) * labelMoment true (cloneGlobalMomentKey r l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins n) u.1) * biasWord Γ hb r l u ∂π.toMeasure := by
  let N := n + Finset.univ.sup r + 1
  have p : n ≤ N := by unfold N;omega
  have u (i : Fin d) : r i < N := by
    have : r i ≤ Finset.univ.sup r := Finset.le_sup (f:=r) (Finset.mem_univ _)
    unfold N;omega
  simp_rw [pad_word hg hb r l u]
  exact initial_unscaled v (fun a => ⟨r (l a),u _⟩) (projectPanel p F)

theorem empty_label (a : atLastSite hg hb M ν ρ η) (F : PinPanel n →ᵇ ℝ) :
    (∫ x, F (panelRead (initialPins n) x.1) *
      labelMoment true (cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0)) x
      ∂ρ.toMeasure) = ∫ x, F (panelRead (initialPins n) x.1) ∂ρ.toMeasure := by
  let l := (Fin.elim0 : Fin 0 → Fin n)
  have h := a.2.1.1
  let r := initialPins n
  have u := mark_test_limit h ((finiteSiteTest F).continuous.comp (marked_continuous r l))
    (pair_tame (f:=finiteSiteTest F) (r:=markedRead r l) (weight_tame (finiteSiteTest F)) (marked_continuous r l).measurable)
  let G : MarkedPanel n →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => F x.1) (F.continuous.comp continuous_fst) ‖F‖ (fun _ => F.norm_coe_le_norm _)
  have w := mark_test_limit h (G.continuous.comp (marked_continuous r l))
    (pair_tame (f:=G) (r:=markedRead r l) (weight_tame G) (marked_continuous r l).measurable)
  have e := tendsto_nhds_unique u (w.congr (by
    intro k
    change (∫ x, G (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 (lastSpin (M k))).toMeasure) =
      ∫ x, finiteSiteTest F (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 (lastSpin (M k))).toMeasure
    rw [read_marked_finite hg hb _ r l (weight_tame G),
        read_marked_finite hg hb _ r l (weight_tame (finiteSiteTest F))]
    simp [finiteSiteTest,G,panelMoment,originalRead,cloneOriginalSiteMoment]))
  have z : cloneGlobalMomentKey (initialPins 0) (Fin.elim0 : Fin 0 → Fin 0) =
      cloneGlobalMomentKey r l := by
    unfold cloneGlobalMomentKey
    congr 1
    exact Subsingleton.elim _ _
  rw [z]
  exact e

-- REPORTS
end SK
end
end
#check SK.initial_unscaled
#print axioms SK.initial_unscaled
#check SK.initial_padded
#print axioms SK.initial_padded
#check SK.empty_label
#print axioms SK.empty_label
