module
public import SKRotation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}
variable {κ : Type} [Fintype κ] {G : κ → P → ℝ}

def wickValue (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) :=
  gValue μ b F 1 (renorm 1)

theorem white_split_int (f : (ι → ℝ) × (κ → ℝ) → ℝ) :
    (∫ g, f (g ∘ Sum.inl,g ∘ Sum.inr) ∂white (ι ⊕ κ)) =
      ∫ z, f z ∂(white ι).prod (white κ) :=
  (white_pair ι κ).integral_comp (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : ι ⊕ κ => ℝ)).measurableEmbedding f

theorem rotate_first (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (G : κ → P → ℝ) :
    rotateV μ b F G 0 = wickValue μ b F := by
  have e (g : ι ⊕ κ → ℝ) : gScore b (Sum.elim F G) (axes 0) (renorm (axes 0)) g =
      gScore b F 1 (renorm 1) (g ∘ Sum.inl) := by
    funext p
    simp [gScore,Fintype.sum_sum_type,axes,renorm]
  unfold rotateV gValue gLog
  simp_rw [e]
  exact (white_split_int (fun z : (ι → ℝ) × (κ → ℝ) => gLog μ b F 1 (renorm 1) z.1)).trans
    (by rw [integral_fun_fst,probReal_univ,one_smul];rfl)

theorem rotate_last (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (G : κ → P → ℝ) :
    rotateV μ b F G (Real.pi/2) = wickValue μ b G := by
  have e (g : ι ⊕ κ → ℝ) :
      gScore b (Sum.elim F G) (axes (Real.pi/2)) (renorm (axes (Real.pi/2))) g =
      gScore b G 1 (renorm 1) (g ∘ Sum.inr) := by
    funext p
    simp [gScore,Fintype.sum_sum_type,axes,renorm]
  unfold rotateV gValue gLog
  simp_rw [e]
  exact (white_split_int (fun z : (ι → ℝ) × (κ → ℝ) => gLog μ b G 1 (renorm 1) z.2)).trans
    (by rw [integral_fun_snd,probReal_univ,one_smul];rfl)

theorem wick_compare (h : Tame b) (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i))
    (r : ∀ p q, ∑ i, G i p * G i q ≤ ∑ i, F i p * F i q) :
    wickValue μ b F ≤ wickValue μ b G := by
  have t := Real.pi_div_two_pos.le
  rw [← rotate_first μ b F G,← rotate_last μ b F G]
  exact rotation_mono h k l r (left_mem_Icc.mpr t) (right_mem_Icc.mpr t) t

-- REPORTS
end SK
end
end
#check SK.white_split_int
#print axioms SK.white_split_int
#check SK.rotate_first
#print axioms SK.rotate_first
#check SK.rotate_last
#print axioms SK.rotate_last
#check SK.wick_compare
#print axioms SK.wick_compare
