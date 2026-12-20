module
public import SKMCurrentTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Fin m → ℝ} {Y : J → Fin m → ℝ} {Q : Fin m → Fin m → ℝ}
variable {ν : Measure (Fin m)} [IsProbabilityMeasure ν]

def siteTree (β : ℝ) (Z : I → Fin m → ℝ) (e : Fin n × I) (p : History n × Fin m) :=
  timeMean β e.1 p.1 * Z e.2 p.2

omit [Fintype I] in
theorem site_tree_tame (β : ℝ) (Z : I → Fin m → ℝ) (e : Fin n × I) :
    Tame (siteTree β Z e) :=
  tame_mul (pair_tame (mean_tame β e.1) measurable_fst)
    (pair_tame (finite_tame (Z e.2)) measurable_snd)

theorem field_dot (hn : 0 < n) (β : ℝ) (Z : I → Fin m → ℝ)
    (p r : History n × Fin m) :
    rowDot (siteTree β Z) p r =
      n * staticCoord β (p.1,r.1) * rowDot Z p.2 r.2 := by
  rw [static_formula, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  unfold rowDot
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold siteTree;dsimp;ring

theorem guerra_cov (hn : 0 < n)
    (hz : ∀ i j, rowDot Z i j = β^2 * Q i j)
    (hy : ∀ i j, rowDot Y i j = n * (β^2/2) * Q i j ^ 2)
    (p r : History n × Fin m) :
    rowDot (siteTree β Z) p r ≤ rowDot (pairField (siteLoad β) Y) p r := by
  have b := nonstatic_nonneg β (p.1,r.1)
  rw [static_identity] at b
  have e : rowDot (pairField (siteLoad β) Y) p r =
      n * (β^2/2) * ‖Rblock β p.1 r.1‖^2 + rowDot Y p.2 r.2 := by
    rw [← clockCoeff_product hn]
    simp only [rowDot,pairField,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,siteLoad]
  rw [field_dot hn,e,hz,hy]
  have u := add_nonneg b (sq_nonneg (staticCoord β (p.1,r.1) - Q p.2 r.2))
  nlinarith only [mul_nonneg (by positivity : 0 ≤ (n:ℝ) * (β^2/2)) u]

theorem original_wick_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n)
    (ν : Measure (Fin m)) [IsProbabilityMeasure ν] (w : Fin m → ℝ)
    (hz : ∀ i j, rowDot Z i j = β^2 * Q i j)
    (hy : ∀ i j, rowDot Y i j = n * (β^2/2) * Q i j ^ 2) :
    totalW Γ β X n + wickValue ν w Y ≤
      wickValue ((freeLoops n Γ β).prod ν) (pairMark (localMark β X) w) (siteTree β Z) := by
  have := free_prob hg hb n
  rw [total_wick hn,← wick_product (local_tilt_tame ..) (site_tame β) (finite_tame w)
    (fun i => finite_tame (Y i))]
  apply wick_compare (tame_add (pair_tame (local_tilt_tame β X n) measurable_fst)
    (pair_tame (finite_tame w) measurable_snd)) _ (site_tree_tame β Z) (guerra_cov hn hz hy)
  rintro (i|i)
  · exact pair_tame (r:=@Prod.fst (History n) (Fin m)) (f:=siteLoad β i) (site_tame β i) measurable_fst
  exact pair_tame (r:=@Prod.snd (History n) (Fin m)) (finite_tame (Y i)) measurable_snd

-- REPORTS
end SK
end
end
#check SK.site_tree_tame
#print axioms SK.site_tree_tame
#check SK.field_dot
#print axioms SK.field_dot
#check SK.guerra_cov
#print axioms SK.guerra_cov
#check SK.original_wick_upper
#print axioms SK.original_wick_upper
