module
public import SKFPositiveTop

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


variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem terminal_diff_bound (hg : 0 ≤ Γ) (hb : 0 < β) (X Y : Kern) (q y : ℝ) :
    |terminalLog Γ β Y q y - terminalLog Γ β X q y| ≤ ‖Y - X‖ := by
  have := free_prob hg hb 1
  apply log_expo_lip (spin_bounded β Y q y) (spin_bounded β X q y)
  intro p
  have e : spinExp β Y q y p - spinExp β X q y p = localMark β (Y-X) p := by
    rw [spinExp,spinExp,localMark,inner_sub_left,Nat.cast_one]
    ring
  rw [e]
  exact single_mark_le β _ _

theorem reprice_prefix (hg : 0 ≤ Γ) (hb : 0 < β) (X Y : Kern)
    (i : ℕ) (j : i ≤ k+1) (h : Tame F) {δ : ℝ}
    (u : ∀ x, trailing Γ β Y α k i x ≤ trailing Γ β X α k i x + F x + δ) :
    Real.exp (numeratorSteps Γ β Y α k - numeratorSteps Γ β X α k - δ) ≤
    ∫ y, Real.exp (F y) ∂(forwardGrid hg hb X α k i).toMeasure := by
  obtain ⟨_,a⟩ := trailing_control (α:=α) hg hb X k i
  obtain ⟨_,b⟩ := trailing_control (α:=α) hg hb Y k i
  obtain ⟨_,c⟩ := perturb_control a h
  have m := tower_le (w:=slabMass α k) (v:=slabMass α k) b c
    (fun _ => measureReal_nonneg) (fun _ => le_rfl) (fun _ => width β k) i u 0
  have e (Z : Kern) : heatTower (slabMass α k) (fun _ => width β k) i
      (trailing Γ β Z α k i) 0 = numeratorSteps Γ β Z α k := congrFun (suffix_full _ _ _ j) 0
  rw [e Y] at m
  have l := (march_insert a h (slab_unit (α:=α) k) (width β k) i).2
  rw [e X] at l
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) l

theorem reprice_top (a : actualForward hg hb X α η) (p : AdmissibleTop hb D α z) (Y : Kern) :
    Real.exp (continuumPrice Γ β Y α - continuumPrice Γ β X α) ≤
    ∫ y, Real.exp (terminalLog Γ β Y z.val y - terminalLog Γ β X z.val y) ∂(η z.val).toMeasure := by
  have v := support_unit p (support_top p)
  let F := fun y => terminalLog Γ β Y z.val y - terminalLog Γ β X z.val y
  have c (Z : Kern) := smooth_continuous (heat_square (terminal_smooth hg hb Z z.val))
  have d : Continuous F := (c _).sub (c _)
  have b : Tame F := ⟨d.measurable,_,terminal_diff_bound hg hb X Y _⟩
  let i := fun k => clockIndex k z.val
  have h : tracks i z.val := tracks_floor (r:=fun _ => z.val) (fun _ => v) tendsto_const_nhds
  have l := weak_test (a z.val i (by rwa [clamp_own v])) (Real.continuous_exp.comp d) (tame_exp b)
  rw [continuumPrice,continuumPrice,add_sub_add_right_eq_sub]
  let Δ := continuumNum Γ β Y α - continuumNum Γ β X α
  have u : Tendsto (fun r => Real.exp (Δ-r)) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp Δ)) := by
    simpa only [sub_zero,id_eq] using ((tendsto_const_nhds (x:=Δ)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).rexp
  refine le_of_tendsto u ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have g := (((numerator_continuum hg hb Y α).sub
    (numerator_continuum hg hb X α)).sub_const r).rexp
  refine le_of_tendsto_of_tendsto g l ?_
  have o (Z : Kern) := trailing_uniform (α:=α) hg hb Z h (half_pos (show 0 < r from hr))
  filter_upwards [o Y,o X] with k m n
  apply reprice_prefix hg hb X Y _ (h.1 k) b
  intro x
  specialize m x
  specialize n x
  rw [backward_tail hg hb p Y _ ⟨le_rfl,v.2⟩] at m
  rw [backward_tail hg hb p X _ ⟨le_rfl,v.2⟩] at n
  unfold F
  linarith [(abs_lt.mp m).2,(abs_lt.mp n).1]
-- REPORTS
end SK
end
end
#check SK.terminal_diff_bound
#print axioms SK.terminal_diff_bound
#check SK.reprice_prefix
#print axioms SK.reprice_prefix
#check SK.reprice_top
#print axioms SK.reprice_top
