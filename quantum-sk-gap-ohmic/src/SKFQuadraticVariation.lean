module
public import SKFClockLaw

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

def slopeGrid (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k i : ℕ) := slopeObservation hg hb X α k i i

def discreteRate (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k i : ℕ) :=
  ((k:ℝ)+1)*(slopeGrid hg hb X α k (i+1)-slopeGrid hg hb X α k i)

omit [IsProbabilityMeasure α] in
theorem grid_transition (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {i : ℕ} (a : i < k+1) (g : Tame G) :
    (∫ y, G y ∂(forwardGrid hg hb X α k (i+1)).toMeasure) =
      ∫ x, transportCell (trailing Γ β X α k (i+1)) (slabMass α k i) (width β k) G x
        ∂(forwardGrid hg hb X α k i).toMeasure := by
  let F := trailing Γ β X α k (i+1)
  let w := slabMass α k
  let s := width β k
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k (i+1)
  have y : trailing Γ β X α k i = massStep (w i) s F := suffix_step _ _ _ a
  have z := heat_step_bound h s (show 0 ≤ w i from measureReal_nonneg)
  have := march_prob (w:=w) z (fun _ => measureReal_nonneg) s i
  change (∫ y, G y ∂march w s (i+1) F) =
    ∫ x, transportCell F (w i) s G x ∂march w s i (trailing Γ β X α k i)
  rw [y,march_succ]
  exact (advance_facts h (show 0 ≤ w i from measureReal_nonneg) s
    (march w s i (massStep (w i) s F))).2 _ g

theorem grid_increment (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {i : ℕ} (a : i < k+1) :
    slopeGrid hg hb X α k (i+1)-slopeGrid hg hb X α k i =
      ∫ x, localBracket (trailing Γ β X α k (i+1)) (slabMass α k i) (width β k) x
        ∂(forwardGrid hg hb X α k i).toMeasure := by
  have g := square_tame (trailing_spatial (α:=α) hg hb X k (i+1)).smooth
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k (i+1)
  have p : 0 ≤ slabMass α k i := measureReal_nonneg
  have v : trailing Γ β X α k i =
      massStep (slabMass α k i) (width β k) (trailing Γ β X α k (i+1)) := suffix_step _ _ _ a
  simp only [slopeGrid,slopeObservation,localBracket]
  rw [grid_transition hg hb X a g,←integral_sub (tame_int (transport_tame h p _ g))
    (tame_int (square_tame (trailing_spatial hg hb X k i).smooth)),v]

theorem local_bracket_tame (h : controlledLog C F) (a : heatSmooth F) (p : d ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) : Tame (localBracket F d s) :=
  tame_sub (transport_tame h p.1 s (square_tame a))
    (square_tame (heat_draw_smooth h (square_unit (heat_square a)) a p s))

theorem bracket_error (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i < k+1,
      |discreteRate hg hb X α k i - bracketValue hg hb X α k i (i+1)| ≤ ε := by
  have y := variance_error (s:=width β) (fun _ => by unfold width; positivity) (cell_vanish β)
    (ε:=ε/β^2) (by positivity)
  filter_upwards [y] with k u i hi
  let F := trailing Γ β X α k (i+1)
  let μ := (forwardGrid hg hb X α k i).toMeasure
  obtain ⟨C,h⟩ := trailing_control (α:=α) hg hb X k (i+1)
  have m := trailing_spatial (α:=α) hg hb X k (i+1)
  have p := slab_unit (α:=α) k i
  have r : Tame (fun x => deriv (deriv F) x ^ 2) :=
    tame_sq ⟨measurable_deriv _,1,jet_curvature m.smooth⟩
  have v := mean_diff (μ:=μ)
    ((tame_int (local_bracket_tame h m.smooth p (width β k))).const_mul ((k:ℝ)+1))
    ((tame_int r).const_mul (β^2)) (B:=ε) (fun x => by
      have w := u F C h m x _ p
      have a : ((k:ℝ)+1)*width β k ^2 = β^2 := by
        rw [width,div_pow,Real.sq_sqrt (by positivity)];field_simp
      have l := mul_le_mul_of_nonneg_left w (show 0 ≤ (k:ℝ)+1 by positivity)
      rw [←abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity),←abs_mul,mul_sub,←mul_assoc,a,
        abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity),←mul_assoc,a,mul_div_cancel₀ _ (by positivity)] at l
      exact l)
  rw [integral_const_mul,integral_const_mul] at v
  rw [discreteRate,grid_increment hg hb X hi]
  exact v
-- REPORTS
end SK
end
end
#check SK.grid_transition
#print axioms SK.grid_transition
#check SK.grid_increment
#print axioms SK.grid_increment
#check SK.local_bracket_tame
#print axioms SK.local_bracket_tame
#check SK.bracket_error
#print axioms SK.bracket_error
