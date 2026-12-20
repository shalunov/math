module
public import SKDistinctPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β ε : ℝ} {F : Kern → ℝ} {K D : Kern}

def splitCenters (β : ℝ) (F : Kern → ℝ) (J : Kern) (r : ℝ) :=
  {K : Kern | ∃ A ∈ optimizerSet β F K, ∃ B ∈ optimizerSet β F K, inner ℝ A J + r ≤ inner ℝ B J}

theorem split_closed (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (J : Kern) (r : ℝ) :
    IsClosed (splitCenters β F J r) := by
  apply IsSeqClosed.isClosed
  intro u X a l
  choose A d B e p using (show ∀ i, ∃ A ∈ optimizerSet β F (u i),
      ∃ B ∈ optimizerSet β F (u i), inner ℝ A J + r ≤ inner ℝ B J from a)
  obtain ⟨Y,φ,m,v,y⟩ := perturbed_subseq hg hb h (v:=A) l d
  obtain ⟨Z,ψ,m',w,z⟩ := perturbed_subseq hg hb h (v:=B ∘ φ) (l.comp m.tendsto_atTop) (fun i => e _)
  refine ⟨Y,y,Z,z,?_⟩
  exact le_of_tendsto_of_tendsto'
    (((v.comp m'.tendsto_atTop).inner (tendsto_const_nhds (x:=J))).add_const r)
    (w.inner tendsto_const_nhds) (fun i => p (φ (ψ i)))

def intensity (ε : ℝ) (i : ℕ) (t : ℝ) :=
  (ε/4 * (1/2)^i) / (1 + Real.exp t)

theorem intensity_pos (he : 0 < ε) (i : ℕ) (t : ℝ) : 0 < intensity ε i t := by
  unfold intensity; positivity

theorem intensity_inj (he : 0 < ε) (i : ℕ) : Function.Injective (intensity ε i) := by
  intro x y h
  have p : (ε/4 * (1/2)^i) ≠ 0 := by positivity
  unfold intensity at h
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  exact Real.exp_injective (add_left_cancel (inv_inj.mp (mul_left_cancel₀ p h)))

theorem intensity_le (he : 0 < ε) (i : ℕ) (t : ℝ) :
    intensity ε i t ≤ ε/4 * (1/2)^i :=
  div_le_self (by positivity) (le_add_of_nonneg_right (Real.exp_pos _).le)

def multiMark (ε : ℝ) (J : ℕ → Kern) (x : ℕ → ℝ) : Kern :=
  ∑' i, intensity ε i (x i) • J i

variable {J : ℕ → Kern}

theorem multi_major (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) (i : ℕ) (x : ℕ → ℝ) :
    ‖intensity ε i (x i) • J i‖ ≤ ε/4 * (1/2)^i := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (intensity_pos he _ _)]
  exact (mul_le_of_le_one_right (intensity_pos he _ _).le (b i)).trans (intensity_le he _ _)

theorem multi_cont (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) :
    Continuous (multiMark ε J) := by
  unfold multiMark
  refine continuous_tsum (fun i => ?_) (summable_geometric_two.mul_left (ε/4)) (multi_major he b)
  unfold intensity
  have c : Continuous fun x : ℕ → ℝ => 1 + Real.exp (x i) := by fun_prop
  have z : ∀ x : ℕ → ℝ, 1 + Real.exp (x i) ≠ 0 := fun x => by positivity
  exact (continuous_const.div c z).smul continuous_const

theorem multi_piece (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) (x : ℕ → ℝ) (k : ℕ) :
    ∃ A, ∀ t, multiMark ε J (Function.update x k t) = A + intensity ε k t • J k := by
  refine ⟨∑' i, if i = k then (0:Kern) else intensity ε i (x i) • J i, fun t => ?_⟩
  have s : Summable (fun i => intensity ε i (Function.update x k t i) • J i) :=
    (summable_geometric_two.mul_left (ε/4)).of_norm_bounded (fun i => multi_major he b i _)
  rw [multiMark,s.tsum_eq_add_tsum_ite k,Function.update_self,add_comm]
  congr 1
  apply tsum_congr
  intro i
  by_cases e : i = k
  · simp [e]
  simp [e]

theorem probe_cap (hb : 0 < β) (w : ℝ) : ‖probeMark hb w‖ ≤ 1 := by
  have e : ∀ᵐ y ∂clock2, ‖probeMark hb w y‖ ≤ 1 := by
    filter_upwards [(osc_mem hb w).coeFn_toLp,osc_bound hb] with y a b
    rw [probeMark,a]
    exact b w
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one e


theorem multi_budget (he : 0 < ε) (b : ∀ i, ‖J i‖ ≤ 1) (x : ℕ → ℝ) :
    Summable (fun i => intensity ε i (x i)) ∧ (∑' i, intensity ε i (x i)) < ε ∧
    Summable (fun i => intensity ε i (x i) • J i) ∧ ‖multiMark ε J x‖ < ε := by
  have a := summable_geometric_two.mul_left (ε/4)
  have d := Summable.of_nonneg_of_le (fun i => (intensity_pos he i (x i)).le)
    (fun i => intensity_le he i (x i)) a
  have l : (∑' i : ℕ, ε/4 * (1/2)^i) < ε := by
    rw [tsum_mul_left,tsum_geometric_two];linarith
  have f := fun i => multi_major he b i x
  have m := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) f a
  exact ⟨d,(d.tsum_le_tsum (fun i => intensity_le he i (x i)) a).trans_lt l,
    a.of_norm_bounded f,(norm_tsum_le_tsum_norm m).trans_lt ((m.tsum_le_tsum f a).trans_lt l)⟩

-- REPORTS
end SK
end
end
#check SK.split_closed
#print axioms SK.split_closed
#check SK.intensity_pos
#print axioms SK.intensity_pos
#check SK.intensity_inj
#print axioms SK.intensity_inj
#check SK.intensity_le
#print axioms SK.intensity_le
#check SK.multi_major
#print axioms SK.multi_major
#check SK.multi_cont
#print axioms SK.multi_cont
#check SK.multi_piece
#print axioms SK.multi_piece
#check SK.probe_cap
#print axioms SK.probe_cap
#check SK.multi_budget
#print axioms SK.multi_budget
