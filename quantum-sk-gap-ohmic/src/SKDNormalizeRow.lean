module
public import SKDTuple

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

def conditionalGain (Γ : ℝ) (hb : 0 < β) (ω : Measure GramPoint) (Y : P → GramPoint → ℝ)
    (g : P) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :=
  (∫ x, jointWeight d (rowW Γ hb Y g) x * finiteGain Γ hb (Y g) l F x
    ∂Measure.pi (fun _ : Fin d => ω)) / (∫ b, rowW Γ hb Y g b ∂ω)^d

def commonFieldValue (Γ : ℝ) (hb : 0 < β) (ξ : Measure T) (μ : Measure P)
    (κ : Kernel T GramPoint) (Y : P → GramPoint → ℝ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :=
  ∫ t, ∫ g, conditionalGain Γ hb (κ t) Y g l F ∂μ ∂ξ

theorem normalized_joint_read (hg : 0 ≤ Γ) (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (e : ∀ᵐ z ∂successorMeasure hg hb ξ μ κ h, m = 0 ∨ decodedGram hb z.2) :
    (∫ u, F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u
      ∂(successorLaw hg hb ξ μ κ h).toMeasure) = commonFieldValue Γ hb ξ μ κ Y l F := by
  let K := streamKernel (drawnKernel hg hb κ h)
  let A (u : BiasTape) := F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u
  let B := A ∘ reachedTape T hb Y
  let C (r : Reach T P) := finiteGain Γ hb (Y r.1.2) l F (fun i => r.2 i.val)
  have b : Tame B := pair_tame (f:=A) (r:=reachedTape T hb Y) (tape_gain hg hb l F) (reached_meas T hb h)
  have c : B =ᵐ[successorMeasure hg hb ξ μ κ h] C := by
    filter_upwards [e] with z a
    rcases a with a|a
    · subst m
      simp only [B,A,Function.comp_apply,reachedTape,gramTape,C,finiteGain,biasWord,
        Finset.univ_eq_empty,Finset.filter_empty,Finset.card_empty,idle_power hg]
      congr 2
      funext p
      simp only [panelRead,initialPins,Function.Embedding.coeFn_mk,gramBlocks,gramPanel,Fin.val_inj]
    exact gain_read (Y:=Y z.1.2) a Γ l F
  have k : Tame C := by
    have a : Measurable C := by
      unfold C finiteGain
      refine Measurable.mul ?_ (Finset.measurable_prod _ fun i _ => ?_)
      · apply F.continuous.measurable.comp
        apply measurable_pi_lambda
        intro p
        unfold gramPanel
        split <;> fun_prop
      · apply (power_cont hg hb _).measurable.comp
        exact (show Measurable (fun z : Reach T P => ((z.2 i.val).2,gramRadius (z.2 i.val),Y z.1.2 (z.2 i.val))) from
          (show Measurable (fun z : Reach T P => (z.2 i.val).2) by fun_prop).prodMk
          ((show Measurable (fun z : Reach T P => gramRadius (z.2 i.val)) by unfold gramRadius; fun_prop).prodMk
            (h.comp (show Measurable (fun z : Reach T P => (z.1.2,z.2 i.val)) by fun_prop))))
    refine ⟨a,‖F‖,fun r => ?_⟩
    unfold C finiteGain
    rw [abs_mul,Finset.abs_prod]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => local_power_cap hg hb ..))).trans ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _))
  have t := kernel_tame K k
  have i := tame_int (μ:=successorMeasure hg hb ξ μ κ h) k
  rw [successorLaw,ProbabilityMeasure.coe_mk,
      integral_map (f:=A) (reached_meas T hb h).aemeasurable (tape_gain hg hb l F).1.aestronglyMeasurable]
  change (∫ r, B r ∂successorMeasure hg hb ξ μ κ h) = _
  rw [integral_congr_ae c]
  unfold successorMeasure at i ⊢
  rw [Measure.integral_compProd i,integral_prod _ (tame_int t)]
  unfold commonFieldValue
  apply integral_congr_ae
  filter_upwards [v] with a w
  apply integral_congr_ae
  filter_upwards [(field_mass_control hg w).2] with g u
  have x : drawnKernel hg hb κ h (a,g) = weightedDraw (κ a) (rowW Γ hb Y g) :=
    tilted_on_valid (κ:=unshifted κ P) (W:=fun z => rowW Γ hb Y z.2) _ _ u
  change (∫ z, finiteGain Γ hb (Y g) l F (fun i => z i.val)
    ∂iidStream (drawnKernel hg hb κ h (a,g))) = _
  have hm : Measurable (Y g) := h.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map (φ:=fun z : GramSample => fun i : Fin d => z i.val)
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable
    (gain_meas hg hb hm l F).aestronglyMeasurable,head_projection,x]
  exact panel_normalization u _

-- REPORTS
end SK
end
end
#check SK.normalized_joint_read
#print axioms SK.normalized_joint_read
