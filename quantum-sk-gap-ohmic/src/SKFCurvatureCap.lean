module
public import SKFSusceptibility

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


def spinCap (F : ℝ → ℝ) :=
  ∀ x, 0 ≤ deriv (deriv F) x ∧ deriv (deriv F) x + deriv F x ^ 2 ≤ 1

theorem terminal_cap (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    spinCap (terminalLog Γ β X q) := by
  have := free_prob hg hb 1
  intro x
  rw [printed_response_eq hg hb]
  refine ⟨(strict_site_variance hg hb X q x).le,?_⟩
  rw [conditional_slope hg hb,sub_add_cancel]
  exact (le_abs_self _).trans ((tested_bound hg hb _ _ _ _).trans (probe_cap ..))

theorem cap_step (h : controlledLog C F) (l : unitSlope F) (a : Spatial F d)
    (p : d ∈ Set.Icc (0:ℝ) 1) (e : spinCap F) (s : ℝ) :
    spinCap (massStep d s F) := by
  intro x
  let ν := heatDraw F d s x
  let g := fun z => deriv F (x+s*z)
  let v := fun z => deriv (deriv F) (x+s*z)
  have := heat_draw_prob h d s x
  have tg : Tame g := pair_tame (r:=fun z => x+s*z)
    (f:=deriv F) ⟨measurable_deriv _,1,fun t => (a.smooth t).1⟩ (by fun_prop)
  have tv : Tame v := pair_tame (r:=fun z => x+s*z)
    (f:=deriv (deriv F)) ⟨measurable_deriv _,1,jet_curvature a.smooth⟩ (by fun_prop)
  have j : 0 ≤ ∫ z, v z ∂ν := integral_nonneg fun z => (e _).1
  have b : (∫ z, v z ∂ν) + (∫ z, g z ^ 2 ∂ν) ≤ 1 := by
    rw [← integral_add (tame_int tv) (tame_int (tame_sq tg))]
    simpa only [integral_const,probReal_univ,one_smul,Pi.add_apply] using
      integral_mono (μ:=ν) ((tame_int tv).add (tame_int (tame_sq tg))) (integrable_const 1)
        (fun z => (e (x+s*z)).2)
  have i := sq_integral_le tg ν
  have w := congrFun (carry_curvature h l a p s).2 x
  change deriv (deriv (massStep d s F)) x + d * deriv (massStep d s F) x^2 =
    ∫ z, v z + d*g z ^ 2 ∂ν at w
  rw [integral_add (tame_int tv) ((tame_int (tame_sq tg)).const_mul d),integral_const_mul] at w
  have m : deriv (massStep d s F) x = ∫ z, g z ∂ν :=
    (heat_draw_mean h l a.smooth p s x).deriv
  rw [m] at w ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left i p.1]
  linarith [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr p.2)]

theorem cap_tower (h : controlledLog C F) (l : unitSlope F) (a : Spatial F d)
    (p : d ∈ Set.Icc (0:ℝ) 1) (e : spinCap F)
    (b : inMass w) (o : Monotone w) (r : ℕ → ℝ) (n : ℕ) (u : ∀ i < n, w i ≤ d) :
    spinCap (heatTower w r n F) := by
  induction n generalizing F C d with
  | zero => exact e
  | succ n ih =>
    have j := adj_change a p (b n).1 (u n (by omega))
    exact ih (heat_step_bound h (r n) (b n).1) (heat_unit h l (b n).1 _)
      (spatial_step h l j (b n) (r n)) (b n) (cap_step h l j (b n) e _)
      (fun i hi => o hi.le)

theorem backward_cap [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (t : ℝ) : spinCap (backwardHeat Γ β X α t) := by
  let Y := fun k => heatTower (slabMass (rescaledLaw t α) k)
    (treeSite (flowScale β t) k) (k+1) (terminalLog Γ β X 1)
  have h (i) : Spatial (Y i) 0 := tower_spatial (terminal_controlled hg hb X)
    (terminal_unit hg hb X 1) (terminal_spatial hg hb X 1) ⟨zero_le_one,le_rfl⟩
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (monotone_nat_of_le_succ (slab_order _))
    _ _ (fun _ _ => measureReal_le_one)
  have v (i) : spinCap (Y i) := cap_tower (terminal_controlled hg hb X)
    (terminal_unit hg hb X 1) (terminal_spatial hg hb X 1) ⟨zero_le_one,le_rfl⟩
    (terminal_cap hg hb X 1) (slab_unit _) (monotone_nat_of_le_succ (slab_order _))
    _ _ (fun _ _ => measureReal_le_one)
  have c (x) := square_converge (x:=fun _ => x) (F:=backwardHeat Γ β X α t) (s:=x)
    (Y:=Y) (fun i => heat_square (h i).smooth) (fun _ => backward_mesh hg hb X α t _)
  intro x
  have l := square_converge (x:=fun _ => x) (F:=deriv (backwardHeat Γ β X α t)) (s:=x)
    (Y:=fun i => deriv (Y i)) (fun i => spatial_square (h i) ⟨le_rfl,zero_le_one⟩)
    (fun y => c (x+y))
  exact ⟨ge_of_tendsto l (Eventually.of_forall fun i => (v i x).1),
    le_of_tendsto (l.add ((c x).pow 2)) (Eventually.of_forall fun i => (v i x).2)⟩
-- REPORTS
end SK
end
end
#check SK.terminal_cap
#print axioms SK.terminal_cap
#check SK.cap_step
#print axioms SK.cap_step
#check SK.cap_tower
#print axioms SK.cap_tower
#check SK.backward_cap
#print axioms SK.backward_cap
