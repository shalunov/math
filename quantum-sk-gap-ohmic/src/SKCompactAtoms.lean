module
public import SKCompactKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {m : ℕ}

theorem x_atoms {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → CompactX)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    ∃ ν : ProbabilityMeasure CompactX, ∀ f : CompactX → ℝ,
      (∫ y, f y ∂(ν : Measure _)) = ∑ i, w i * f (x i) := by
  let ρ : Measure CompactX := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)
  have h : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hn,ENNReal.ofReal_one]
  refine ⟨⟨ρ,h⟩,fun f => ?_⟩
  change (∫ y, f y ∂ρ) = _
  unfold ρ
  rw [integral_finsetSum_measure]
  · exact sum_congr rfl fun i _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i),smul_eq_mul]
  exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem folded_atoms {v : ℕ → ℝ} (w d : Fin (m+1) → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hd : ∀ k, 0 < d k)
    (h : ∀ j ≤ oddN m, v j = ∑ k, w k * d k ^ j) (h0 : 0 < v 0) :
    ∃ ν : ProbabilityMeasure CompactX, ∀ j ≤ oddN m,
      (∫ x, testK (frac m j) x ∂(ν : Measure _)) =
      (v j+v (oddN m-j))/(v 0+v (oddN m)) := by
  let N := oddN m
  let b := fun k => w k * (1 + d k ^ N)
  have hn : 0 ≤ v N := by
    rw [h N le_rfl]
    exact sum_nonneg fun k _ => mul_nonneg (hw k) (pow_pos (hd k) _).le
  have z : 0 < v 0+v N := add_pos_of_pos_of_nonneg h0 hn
  have e : ∑ k, b k = v 0+v N := by
    rw [h 0 (Nat.zero_le _),h N le_rfl]
    simp [b,mul_add,sum_add_distrib]
  obtain ⟨ν,l⟩ := x_atoms (fun k => b k / (v 0+v N))
    (fun k => foldNode (d k ^ N) (pow_pos (hd k) _))
    (fun k => div_nonneg (mul_nonneg (hw k)
      (add_pos one_pos (pow_pos (hd k) _)).le) z.le)
    (by rw [← sum_div,e,div_self z.ne'])
  refine ⟨ν,fun j hj => ?_⟩
  rw [l,h j hj,h (oddN m-j) (Nat.sub_le _ _),← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [fold_node_value (hd k) hj]
  have q := add_pos one_pos (pow_pos (hd k) (oddN m))
  unfold b N
  field_simp

-- REPORTS
end SK
end
end
#check SK.x_atoms
#print axioms SK.x_atoms
#check SK.folded_atoms
#print axioms SK.folded_atoms
