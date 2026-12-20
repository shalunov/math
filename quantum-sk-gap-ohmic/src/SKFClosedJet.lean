module
public import SKFQuadratic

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


variable {Y : ℕ → ℝ → ℝ} {x : ℕ → ℝ}

theorem square_limit (a : ∀ i, squareSmooth (Y i))
    (e : ∀ y, Tendsto (fun i => Y i (x i+y)) atTop (𝓝 (F (s+y))))
    (b : Tendsto (fun i => deriv (Y i) (x i)) atTop (𝓝 u)) : squareJet F s u := by
  have z := e 0
  simp only [add_zero] at z
  exact ⟨le_of_tendsto b.abs (Eventually.of_forall fun i => (a i (x i)).1),
    fun y => le_of_tendsto (((e y).sub z).sub (b.mul_const y)).abs
      (Eventually.of_forall fun i => (a i (x i)).2 y)⟩

theorem square_converge (a : ∀ i, squareSmooth (Y i))
    (e : ∀ y, Tendsto (fun i => Y i (x i+y)) atTop (𝓝 (F (s+y)))) :
    Tendsto (fun i => deriv (Y i) (x i)) atTop (𝓝 (deriv F s)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra v
  rw [eventually_atTop] at v
  push Not at v
  choose k p b using v
  have j := tendsto_atTop_mono p tendsto_id
  obtain ⟨u,_,l,m,z⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => deriv (Y (k i)) (x (k i))) (fun i => abs_le.mp (a _ _).1)
  have t := square_limit (Y:=Y ∘ k ∘ l) (x:=x ∘ k ∘ l) (F:=F) (s:=s)
    (fun _ => a _) (fun y => (e y).comp (j.comp m.tendsto_atTop)) z
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp z ε he).exists
  rw [← (square_jet_deriv t).deriv] at hi
  exact (b (l i)).not_gt hi

theorem square_closed (a : ∀ i, squareSmooth (Y i))
    (e : ∀ x, Tendsto (fun i => Y i x) atTop (𝓝 (F x))) : squareSmooth F := by
  intro s
  exact square_limit (x:=fun _ => s) a (fun y => e _) (square_converge
    (F:=F) (x:=fun _ => s) a (fun _ => e _))

theorem square_unit (h : squareSmooth F) : unitSlope F := by
  intro x y
  have b := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ) (f:=F)
    (fun u _ => (square_jet_deriv (h u)).differentiableAt)
    (fun u _ => (Real.norm_eq_abs _).trans_le (h u).1) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at b
  linarith [abs_le.mp b]

theorem flow_second [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (t : ℝ) : squareSmooth (deriv (backwardHeat Γ β X α t)) := by
  let Y := fun k => heatTower (slabMass (rescaledLaw t α) k)
    (treeSite (flowScale β t) k) (k+1) (terminalLog Γ β X 1)
  have h (i) : Spatial (Y i) 0 := tower_spatial (terminal_controlled hg hb X)
    (terminal_unit hg hb X 1) (terminal_spatial hg hb X 1) ⟨zero_le_one,le_rfl⟩
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (monotone_nat_of_le_succ (slab_order _))
    _ _ (fun _ _ => measureReal_le_one)
  apply square_closed (Y:=fun i => deriv (Y i))
    (fun i => spatial_square (h i) ⟨le_rfl,zero_le_one⟩)
  intro x
  exact square_converge (x:=fun _ => x) (F:=backwardHeat Γ β X α t)
    (fun i => heat_square (h i).smooth) (fun _ => backward_mesh hg hb X α t _)

-- REPORTS
end SK
end
end
#check SK.square_limit
#print axioms SK.square_limit
#check SK.square_converge
#print axioms SK.square_converge
#check SK.square_closed
#print axioms SK.square_closed
#check SK.square_unit
#print axioms SK.square_unit
#check SK.flow_second
#print axioms SK.flow_second
