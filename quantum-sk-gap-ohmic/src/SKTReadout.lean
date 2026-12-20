module
public import SKTChain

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


abbrev massPath := ℝ → ℕ → ℝ

def shiftMassPath (W : massPath) : massPath := fun t => shiftSeq (W t)

def towerRead (F : ℝ → ℝ) (s : ℝ) : ℕ → massPath → ℝ → ℝ
  := Nat.rec (motive:=fun _ => massPath → ℝ → ℝ) (fun _ _ => 0) fun l child W =>
    cellRead (heatTower (shiftSeq (W 0)) (fun _ => s) l F)
      (child (shiftMassPath W)) (W 0 0) (W 1 0) s

theorem moving_tower (h : controlledLog C F) (a : unitSlope F) (s : ℝ) (W : massPath)
    (e : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, W t i = (1-t)*W 0 i + t*W 1 i)
    (p : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, W t i ∈ Set.Icc (0:ℝ) 1) (l : ℕ) :
    movingHeat (fun t => heatTower (W t) (fun _ => s) l F) (towerRead F s l W)
      ((l:ℝ)*cellBudget s) := by
  induction l generalizing W with
  | zero =>
    refine ⟨fun _ _ => ⟨C,h⟩,a,?_,?_⟩
    · simp [heatTower]
    intro x
    exact (hasDerivAt_const (0:ℝ) (F x)).hasDerivWithinAt
  | succ l ih =>
    have j := ih (shiftMassPath W) (fun i => e (i+1)) (fun i => p (i+1))
    have b := moving_step (m:=fun t => W t 0) j (e 0) (p 0) s
    simp_rw [heat_from_left]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact b

def moveSlabs (α : Measure ↥Band) (u : ↥Band) (k : ℕ) : massPath :=
  fun t => slabMass (pointMove α u t) k

def meshResponse (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) (k : ℕ) :=
  towerRead (terminalLog Γ β X 1) (β/Real.sqrt ((k:ℝ)+1)) (k+1) (moveSlabs α u k) 0

theorem segment_heat [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) :
    movingHeat (fun t => heatTower (moveSlabs α u k t) (treeSite β k) (k+1)
      (terminalLog Γ β X 1))
      (towerRead (terminalLog Γ β X 1) (β/Real.sqrt ((k:ℝ)+1)) (k+1) (moveSlabs α u k))
      ((↑(k+1:ℕ):ℝ)*cellBudget (β/Real.sqrt ((k:ℝ)+1))) := by
  apply moving_tower (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
  · intro i t ht
    unfold moveSlabs
    rw [moved_cell u k i ht,move_start,moved_cell u k i (show (1:ℝ) ∈ Set.Icc 0 1 by simp)]
    ring
  intro i t ht
  have := move_prob (α:=α) u ht
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem mesh_first_variation [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) :
    HasDerivWithinAt (fun t => numeratorSteps Γ β X (pointMove α u t) k)
      (meshResponse Γ β X α u k) (Set.Icc (0:ℝ) 1) 0 :=
  (segment_heat (α:=α) hg hb X u k).tangent 0

theorem mesh_change [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : t ∈ Set.Icc (0:ℝ) 1) :
    |numeratorSteps Γ β X (pointMove α u t) k - numeratorSteps Γ β X α k| ≤
      (↑(k+1:ℕ):ℝ)*cellBudget (β/Real.sqrt ((k:ℝ)+1))*t := by
  have h := (segment_heat (α:=α) hg hb X u k).uniform t a 0
  unfold moveSlabs at h
  rw [move_start] at h
  exact h

-- REPORTS
end SK
end
end
#check SK.moving_tower
#print axioms SK.moving_tower
#check SK.segment_heat
#print axioms SK.segment_heat
#check SK.mesh_first_variation
#print axioms SK.mesh_first_variation
#check SK.mesh_change
#print axioms SK.mesh_change
