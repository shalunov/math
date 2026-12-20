module
public import SKTClockStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable {W : massPath} {ε : ℝ}

theorem mass_rails [IsProbabilityMeasure α] (u : ↥Band) (k : ℕ) : affineMass (moveSlabs α u k) := by
  constructor
  · intro i t ht
    unfold moveSlabs
    rw [moved_cell u k i ht,move_start,moved_cell u k i (show (1:ℝ) ∈ Set.Icc 0 1 by simp)]
    ring
  intro i t ht
  have := move_prob (α:=α) u ht
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem downstream (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : affineMass W) (s : ℝ) (l : ℕ) :
    let G := heatTower (shiftSeq (W 0)) (fun _ => s) l F
    ∃ A, controlledLog A G ∧ unitSlope G ∧ heatSmooth G := by
  have m (i) : shiftSeq (W 0) i ∈ Set.Icc (0:ℝ) 1 := b.2 (i+1) 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨_,i⟩ := heat_tree_control l (fun _ => s) h (fun i => (m i).1)
  exact ⟨_,i,tower_unit h j (fun i => (m i).1) _ _,tower_smooth h j a m _ _⟩

theorem clock_tame (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : affineMass W) (s : ℝ) (l : ℕ) :
    Measurable (clockTower F s l W) ∧ ∀ x, |clockTower F s l W x| ≤ (l:ℝ)*s^2 := by
  induction l generalizing W with
  | zero => simp [clockTower]
  | succ l ih =>
    let G := heatTower (shiftSeq (W 0)) (fun _ => s) l F
    obtain ⟨_,e,_,v⟩ := downstream h j a b s l
    obtain ⟨i,c⟩ := ih (affine_down b)
    have y := b.2 0 0 ⟨le_rfl,zero_le_one⟩
    have u := b.2 0 1 ⟨zero_le_one,le_rfl⟩
    simp only [clockTower]
    constructor
    · exact (show Measurable (clockCell G s (W 0 0) (W 1 0)) by
        unfold clockCell; have := measurable_deriv G; fun_prop).add (heat_test_meas e i y.1 _)
    intro x
    have := heat_draw_prob e (W 0 0) s x
    refine (abs_add_le _ _).trans ((add_le_add (clock_cell_bound v y u s x) ?_).trans_eq
      (show s^2 + (l:ℝ)*s^2 = (↑(l+1:ℕ):ℝ)*s^2 by push_cast; ring))
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=(l:ℝ)*s^2) (Eventually.of_forall fun z =>
      by rw [Real.norm_eq_abs]; exact c _)).trans_eq (by simp)

-- REPORTS
end SK
end
end
#check SK.mass_rails
#print axioms SK.mass_rails
#check SK.downstream
#print axioms SK.downstream
#check SK.clock_tame
#print axioms SK.clock_tame
