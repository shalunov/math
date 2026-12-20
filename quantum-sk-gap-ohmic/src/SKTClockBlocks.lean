module
public import SKTRescale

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


theorem block_combine (h : controlledLog C F) (p : 0 ≤ d)
    (l m : ℕ) (a : ∀ i ∈ Set.Ico l (l+m), w i = d)
    (e : t^2 = (m:ℝ)*s^2) :
    heatTower w (fun _ => s) (l+m) F =
    heatTower w (fun _ => s) l (massStep d t F) := by
  induction m generalizing F C t with
  | zero =>
    have b : t = 0 := by simpa using e
    rw [b,step_zero,Nat.add_zero]
  | succ m ih =>
    change heatTower w (fun _ => s) (l+m) (massStep (w (l+m)) s F) = _
    have v : (Real.sqrt m * s)^2 = (m:ℝ)*s^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    rw [a _ ⟨by omega,by omega⟩,ih (heat_step_bound h s p)
      (fun i hi => a i ⟨hi.1,lt_trans hi.2 (by omega)⟩) v,
      combine_step h p (t:=t) (by rw [v,e]; push_cast;ring)]

theorem block_whole (h : controlledLog C F) (p : 0 ≤ d)
    (m : ℕ) (a : ∀ i < m, w i = d) (e : t^2 = (m:ℝ)*s^2) :
    heatTower w (fun _ => s) m F = massStep d t F := by
  have b := block_combine (w:=w) h p 0 m (fun i hi => a _ (by simpa using hi.2)) e
  rw [zero_add] at b
  exact b

theorem clock_cell (β : ℝ) (ht : t ≤ 1) (k : ℕ) :
    (flowScale β t / Real.sqrt ((k:ℝ)+1))^2 = β^2*(1-t)/((k:ℝ)+1) := by
  rw [flowScale,div_pow,Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht)),
    Real.sq_sqrt (by positivity)]

theorem clock_two_steps (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (ht : t ≤ 1)
    (hd : 0 ≤ d) (hl : l ≤ k+1)
    (a : ∀ j < l, w j = d) (b : ∀ j ∈ Set.Ico l (k+1), w j = 1) :
    heatTower w (treeSite (flowScale β t) k) (k+1) (terminalLog Γ β X 1) =
    massStep d (Real.sqrt (β^2*((t+(1-t)*level k l)-t)))
      (terminalLog Γ β X (t+(1-t)*level k l)) := by
  let s := flowScale β t / Real.sqrt ((k:ℝ)+1)
  let y := t+(1-t)*level k l
  have hy : t ≤ y := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht)
    (by unfold level; positivity))
  have j : (Real.sqrt (β^2*(y-t)))^2 = (l:ℝ)*s^2 := by
    rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy))]
    unfold s y level
    rw [clock_cell β ht]; ring
  let u := Real.sqrt ((k+1-l:ℕ):ℝ)*s
  have v : u^2 = ((k+1-l:ℕ):ℝ)*s^2 := by
    unfold u
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have e : u^2 = β^2*(1-y) := by
    rw [v,Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]
    unfold s y level
    rw [clock_cell β ht]
    field_simp;ring
  have c := block_combine (w:=w) (terminal_controlled hg hb X) zero_le_one l (k+1-l)
    (by rw [Nat.add_sub_of_le hl]; exact b) v
  rw [Nat.add_sub_of_le hl,show massStep 1 u (terminalLog Γ β X 1) =
    terminalLog Γ β X y from funext fun x => spin_heat hg hb X y 1 x u e] at c
  have h : controlledLog |terminalLog Γ β X y 0| (terminalLog Γ β X y) := by
    rw [printed_terminal_eq]
    refine ⟨(continuous_iff_continuousAt.mpr
      fun x => (scalar_terminal_actual_mean hg hb X y x).continuousAt).measurable,fun x => ?_⟩
    rw [add_comm]
    exact terminal_linear hg hb X y x
  exact c.trans (block_whole h hd _ a j)

-- REPORTS
end SK
end
end
#check SK.block_combine
#print axioms SK.block_combine
#check SK.block_whole
#print axioms SK.block_whole
#check SK.clock_cell
#print axioms SK.clock_cell
#check SK.clock_two_steps
#print axioms SK.clock_two_steps
