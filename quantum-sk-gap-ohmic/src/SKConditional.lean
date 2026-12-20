module
public import SKSiteTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {r : ℕ} {ι : Type} [Fintype ι]
variable (t : Fin r → Tick β) (a : Fin r → ℝ) (u : ι → Tick β) (P : (ι → ℝ) → ℝ)

def hankel (c : ℝ → ℝ) (v b : Fin r → ℝ) :=
  ∑ i, ∑ j, b i * b j * c (v i + v j)

theorem half_sum {x y : Tick β} (hx : x.val ≤ β/2) (hy : y.val ≤ β/2) :
    x.val+y.val ∈ Icc 0 β :=
  ⟨add_nonneg x.property.1.1 y.property.1.1,by linarith⟩

theorem reflected_value {z : GridSpace β} (hg : 0 ≤ Γ) (hz : GridGood Γ hb z)
    (x y : Tick β) (hx : x.val ≤ β/2) (hy : y.val ≤ β/2) :
    readQ z x (reflectTick hb y) = profile Γ hb z (x.val+y.val) := by
  have e : x.val ≤ β-y.val := by linarith
  rw [lag_read hg hz _ _ e]
  change profile Γ hb z (β-y.val-x.val) = _
  rw [show β-y.val-x.val = β-(x.val+y.val) by ring,profile_symm hg hz (half_sum hx hy)]

omit [Fintype ι] in
theorem conditioned_value {z : GridSpace β} (hg : 0 ≤ Γ) (hz : GridGood Γ hb z)
    (ht : ∀ i, (t i).val ≤ β/2) :
    gridForm t a u P hb z =
      P (fun l => profile Γ hb z (u l).val)^2 *
      hankel (profile Γ hb z) (fun i => (t i).val) a := by
  have e (l : ι) : readQ z (lastTick hb) (reflectTick hb (u l)) =
      profile Γ hb z (u l).val :=
    (hz.seam _).trans ((profile_tick hg hz _).symm.trans
      (profile_symm hg hz (u l).property.1))
  simp only [gridForm,e,← profile_tick hg hz,reflected_value hg hz _ _ (ht _) (ht _),hankel,sq]

theorem conditional_grid (hl : GridLimit hg hb μ) (hp : Continuous P)
    (ht : ∀ i, (t i).val ≤ β/2) (hu : ∀ l, (u l).val ≤ β/2) :
    0 ≤ ∫ z, P (fun l => profile Γ hb z (u l).val)^2 *
      hankel (profile Γ hb z) (fun i => (t i).val) a ∂(μ : Measure _) :=
  (grid_positive t a u P hl hp ht hu).trans_eq (integral_congr_ae
    ((grid_good hl).mono fun _ hz => conditioned_value t a u P hg hz ht))

theorem fold_time (hb : 0 < β) (x y : Tick β) (hx : x.val ≤ β/2) (hy : y.val ≤ β/2) :
    ∃ u : Tick β, u.val ≤ β/2 ∧
      ∀ {Γ : ℝ} {z : GridSpace β}, 0 ≤ Γ → GridGood Γ hb z →
        profile Γ hb z u.val = profile Γ hb z (x.val+y.val) := by
  let v : Tick β := ⟨β-y.val-x.val,tick_sub hb x (reflectTick hb y)
    (show x.val ≤ β-y.val by linarith)⟩
  have e : v.val = β-(x.val+y.val) := by change β-y.val-x.val = _;ring
  by_cases h : v.val ≤ β/2
  · refine ⟨v,h,fun hg hz => ?_⟩
    rw [e,profile_symm hg hz (half_sum hx hy)]
  refine ⟨reflectTick hb v,show β-v.val ≤ β/2 by linarith,fun hg hz => ?_⟩
  change profile _ _ _ (β-v.val) = _
  rw [e,sub_sub_cancel]

-- REPORTS
end SK
end
end
#check SK.half_sum
#print axioms SK.half_sum
#check SK.reflected_value
#print axioms SK.reflected_value
#check SK.conditioned_value
#print axioms SK.conditioned_value
#check SK.conditional_grid
#print axioms SK.conditional_grid
#check SK.fold_time
#print axioms SK.fold_time
