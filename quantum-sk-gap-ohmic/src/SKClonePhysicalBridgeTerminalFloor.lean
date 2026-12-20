module
public import SKClonePhysicalBridgeGridMass
public import SKOriginalTerminalSignAtoms

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ}

/-- Both constant paths give a uniform |y|-C floor at all original
terminal cutoffs T≤1, using only the actual free atom masses and a
bounded dyad mark. This is also a uniform lower bound −C, so moving
G to G+C in the bridge density needs no separate symmetry premise. -/
theorem clone_original_physical_bridge_terminal_floor (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) : ∃ C : ℝ,∀ (T : ℝ),T≤1→∀ y,|y|-C≤printedScalarTerminal Γ β X T y := by
  let μ := freeLoops 1 Γ β
  let M := timeMean β (0:Fin 1)
  let A := localMark β X (n:=1)
  have hμ : IsProbabilityMeasure μ := free_prob hΓ hβ 1
  have hM : Measurable M := (mean_tame β (0:Fin 1)).1
  have hA : Measurable A := (local_tilt_tame β X 1).1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  let Eplus : Set (History 1) := {p | M p=1}
  let Eminus : Set (History 1) := {p | M p= -1}
  have eplus : 0<μ Eplus := by simpa only [Bool.false_eq_true,if_false] using free_loop_sign_atom Γ β false
  have eminus : 0<μ Eminus := by simpa only [if_true] using free_loop_sign_atom Γ β true
  let d := min (μ.real Eplus) (μ.real Eminus)
  have hd : 0<d := lt_min (ENNReal.toReal_pos eplus.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos eminus.ne' (measure_ne_top _ _))
  refine ⟨B+β^2/2-Real.log d,?_⟩
  intro T hT y
  let E : Set (History 1) := if 0≤y then Eplus else Eminus
  have hE : MeasurableSet E := by
    unfold E Eplus Eminus
    split <;> exact measurableSet_eq_fun hM measurable_const
  have hEd : d≤μ.real E := by
    unfold E
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  let F := fun p=>y*M p+A p-(β^2*T)*(M p)^2/2
  have fi : Integrable (fun p=>Real.exp (F p)) μ :=
    ScalarCascade.terminal_param_integrable hM hA (mean_abs β (0:Fin 1)) hB (β^2*T) y
  have hl (p : History 1) (hp : p∈E) : |y|-B-β^2/2≤F p := by
    have ha : -B≤A p := (abs_le.mp (hB p)).1
    have hb : β^2*T≤β^2 := (mul_le_of_le_one_right (sq_nonneg _) hT)
    by_cases hy : 0≤y
    · have hMp : M p=1 := by simpa only [E,Eplus,hy,if_true,Set.mem_ofPred_eq] using hp
      simp only [F,hMp,abs_of_nonneg hy,one_pow,mul_one]
      linarith only [ha,hb]
    · have hMp : M p= -1 := by simpa only [E,Eminus,hy,if_false,Set.mem_ofPred_eq] using hp
      rw [abs_of_neg (lt_of_not_ge hy)]
      unfold F
      rw [hMp]
      norm_num
      linarith only [ha,hb]
  let R := Real.exp (|y|-B-β^2/2)
  have hp : d*R≤∫ p,Real.exp (F p) ∂μ := by
    calc
      d*R≤μ.real E*R := mul_le_mul_of_nonneg_right hEd (Real.exp_pos _).le
      _ = ∫ _ in E,R ∂μ := by simp [integral_const,smul_eq_mul]
      _ ≤ ∫ p in E,Real.exp (F p) ∂μ := setIntegral_mono_on
        (integrable_const _) fi.integrableOn hE (fun p hp=>Real.exp_le_exp.mpr (hl p hp))
      _ ≤ ∫ p,Real.exp (F p) ∂μ := setIntegral_le_integral fi (ae_of_all _ fun _=>(Real.exp_pos _).le)
  calc
    _ = Real.log (d*R) := by rw [Real.log_mul hd.ne' (Real.exp_pos _).ne',Real.log_exp]; ring
    _ ≤ Real.log (∫ p,Real.exp (F p) ∂μ) := Real.log_le_log (mul_pos hd (Real.exp_pos _)) hp
    _ = printedScalarTerminal Γ β X T y := rfl

end SK
end
end
#print axioms SK.clone_original_physical_bridge_terminal_floor
