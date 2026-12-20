module
public import SKBareCompare

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

abbrev CutIndex (n : ℕ) (s : Finset ℕ) := Σ k : s, TensorIndex n (k.val+1)
def flatPower (s : Finset ℕ) (h : PowerDraw n) (j : CutIndex n s) := h j.1.val j.2

theorem flat_law (n : ℕ) (s : Finset ℕ) :
    MeasurePreserving (flatPower s) (powerLaw n) (white (CutIndex n s)) := by
  have m : Measurable (flatPower (n:=n) s) := by unfold flatPower;fun_prop
  refine ⟨m,(Measure.pi_eq fun B hB => ?_).symm⟩
  let T (k : s) := Set.univ.pi (fun u => B ⟨k,u⟩)
  have t : MeasurableSet (Set.univ.pi T) :=
    MeasurableSet.univ_pi fun k => MeasurableSet.univ_pi (fun u => hB ⟨k,u⟩)
  have e : flatPower s ⁻¹' (Set.univ.pi B) =
      s.restrict ⁻¹' (Set.univ.pi T : Set (∀ k : s, TensorSample n (k.val+1))) := by
    ext h
    simp only [Set.mem_preimage,Set.mem_univ_pi,T,flatPower]
    exact ⟨fun u i j => u ⟨i,j⟩,fun u ⟨i,j⟩ => u i j⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hB),e,← Measure.map_apply
    (Finset.measurable_restrict _) t,powerLaw,Measure.infinitePi_map_restrict,Measure.pi_pi]
  simp only [T,tensorLaw,Measure.pi_pi,Fintype.prod_sigma]

def sliceLoad (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ)
    (j : CutIndex n s) (p : History m) :=
  ((n:ℝ)^γ * ((1/2:ℝ)^(j.1.val+1)*a j.1.val)) *
    multiCoeff (fun _ i => timeMean β (I i) p) j.2

theorem slice_tame_load (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ)
    (j : CutIndex n s) : Tame (sliceLoad I β γ a s j) := by
  apply tame_mul (tame_const _)
  refine ⟨Finset.measurable_fun_prod _ (fun i _ => (mean_tame _ _).1.div_const _),
    ∏ _ : Fin (j.1.val+1), (1:ℝ)/Real.sqrt n, fun p => ?_⟩
  simp only [multiCoeff,abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg n)]
  exact div_le_div_of_nonneg_right (mean_abs ..) (Real.sqrt_nonneg _)

-- REPORTS
end SK
end
end
#check SK.flat_law
#print axioms SK.flat_law
#check SK.slice_tame_load
#print axioms SK.slice_tame_load
