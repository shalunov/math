module
public import SKTCarried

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

theorem clock_sum (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : affineMass W) (s : ℝ) (l : ℕ) (x : ℝ) :
    clockTower F s l W x =
    ∑ i ∈ Finset.range l, ((W 1 i-W 0 i)* (s^2/2))*carried F s l (W 0) i x := by
  induction l generalizing W x with
  | zero => simp [clockTower]
  | succ l ih =>
    let G := heatTower (shiftSeq (W 0)) (fun _ => s) l F
    obtain ⟨_,e,_,_⟩ := downstream h j a b s l
    have := heat_draw_prob e (W 0 0) s x
    let V := shiftMassPath W
    let M := heatDraw G (W 0 0) s x
    have v : affineMass V := affine_down b
    rw [Finset.sum_range_succ']
    change clockCell G s (W 0 0) (W 1 0) x + (∫ y, clockTower F s l V (x+s*y) ∂M) =
      (∑ i ∈ Finset.range l, (V 1 i - V 0 i)*(s^2/2)*
        ∫ y, carried F s l (V 0) i (x+s*y) ∂M) + (W 1 0-W 0 0)*(s^2/2)*deriv G x^2
    rw [add_comm]
    congr 1
    · simp_rw [ih v]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      intro i _
      obtain ⟨p,q⟩ := carried_unit h j a (w:=V 0) (fun i => v.2 i 0 ⟨le_rfl,zero_le_one⟩) s l i
      refine Integrable.const_mul (tame_int ⟨p.comp (measurable_const.add
        (measurable_const.mul measurable_id)),1,?_⟩) _
      intro y
      change |carried F s l (V 0) i (x+s*y)| ≤ 1
      rw [abs_of_nonneg (q _).1]
      exact (q _).2
    unfold clockCell
    ring

def meshWeight (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k i : ℕ) :=
  carried (terminalLog Γ β X 1) (β/Real.sqrt ((k:ℝ)+1)) (k+1) (slabMass α k) i 0

theorem weight_unit [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (k i : ℕ) : meshWeight Γ β X α k i ∈ Set.Icc (0:ℝ) 1 :=
  (carried_unit (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    (terminal_smooth hg hb X 1) (w:=slabMass α k)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) _ (k+1) i).2 0

theorem clock_weights [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) :
    meshClock Γ β X α u k =
      ∑ i ∈ Finset.range (k+1), ((if u.val < level k (i+1) then 1 else 0) - slabMass α k i) *
        ((β/Real.sqrt ((k:ℝ)+1))^2/2)*meshWeight Γ β X α k i := by
  rw [meshClock,clock_sum (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    (terminal_smooth hg hb X 1) (mass_rails u k)]
  apply Finset.sum_congr rfl
  intro i _
  unfold moveSlabs
  rw [move_start,moved_cell u k i (show (1:ℝ) ∈ Set.Icc 0 1 by simp)]
  simp only [sub_self,zero_mul,zero_add,one_mul,meshWeight]

-- REPORTS
end SK
end
end
#check SK.clock_sum
#print axioms SK.clock_sum
#check SK.weight_unit
#print axioms SK.weight_unit
#check SK.clock_weights
#print axioms SK.clock_weights
