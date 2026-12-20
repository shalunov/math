module
public import SKMovingTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

structure Foldable (β : ℝ) (c : ℝ → ℝ) : Prop where
  cont : Continuous c
  start : c 0 = 1
  symm : ∀ t ∈ Icc 0 β, c (β-t) = c t
  positive : HankelPositive β c

variable {β : ℝ} {c : ℝ → ℝ}

theorem grid_atoms (hb : 0 < β) (h : Foldable β c) (m : ℕ) :
    ∃ ν : ProbabilityMeasure CompactX, ∀ j ≤ oddN m,
      (∫ x, testK (frac m j) x ∂(ν : Measure _)) =
      (regular β c m j+regular β c m (oddN m-j))/(regular β c m 0+regular β c m (oddN m)) := by
  obtain ⟨w,d,hw,hd,e⟩ := regular_quadrature hb h.positive m
  apply folded_atoms w d hw hd e
  rw [regular,meshValues,frac_zero,mul_zero,h.start]
  exact add_pos_of_pos_of_nonneg one_pos (seed_error m 0).1

theorem compact_law (hb : 0 < β) (h : Foldable β c) :
    ∃ ρ : ProbabilityMeasure CompactX, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      (∫ x, testK t x ∂(ρ : Measure _)) = c (β*t) := by
  choose ν e using grid_atoms hb h
  obtain ⟨ρ,φ,p,l⟩ := CompactSpace.tendsto_subseq ν
  refine ⟨ρ,fun t ht => ?_⟩
  obtain ⟨j,hj,g⟩ := frac_seq (Set.Ioo_subset_Icc_self ht)
  have r := moving_kernel ht (g.comp p.tendsto_atTop) l
  have f := regular_tendsto β h.cont (j := fun _ => 0) (x := 0) (by
    simp only [frac_zero];exact tendsto_const_nhds)
  have a := regular_tendsto β h.cont (j := oddN) (x := 1) (by
    simp only [frac_full];exact tendsto_const_nhds)
  have q := regular_tendsto β h.cont (j := fun m => oddN m-j m)
    (x := 1-t) (by simp_rw [frac_diff (hj _)];exact g.const_sub 1)
  have b : c β = 1 := by simpa [h.start] using h.symm 0 ⟨le_rfl,hb.le⟩
  rw [mul_zero,h.start] at f
  rw [mul_one,b] at a
  rw [mul_sub,mul_one,h.symm _ ⟨mul_nonneg hb.le ht.1.le,
    mul_le_of_le_one_right hb.le ht.2.le⟩] at q
  have u := ((regular_tendsto β h.cont g).add q).div (f.add a) (by norm_num)
  rw [show (c (β*t)+c (β*t))/(1+1) = c (β*t) by ring] at u
  exact tendsto_nhds_unique r ((u.comp p.tendsto_atTop).congr fun i =>
    (e _ _ (hj (φ i))).symm)

-- REPORTS
end SK
end
end
#check SK.grid_atoms
#print axioms SK.grid_atoms
#check SK.compact_law
#print axioms SK.compact_law
