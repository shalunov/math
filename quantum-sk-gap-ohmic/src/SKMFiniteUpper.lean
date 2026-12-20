module
public import SKMFieldSplit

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

def oneField (Z : I → Fin m → ℝ) (a : Fin n × I → ℝ) (l : Fin m) (i : Fin n) :=
  ∑ e, a (i,e) * Z e l

def treeSpinPrice (Γ β : ℝ) (X : Kern) (n : ℕ) (ν : Measure (Fin m)) (w : Fin m → ℝ)
    (Z : I → Fin m → ℝ) :=
  ∫ a, Real.log (∫ l, Real.exp (w l + ∑ i, terminalLog Γ β X 1 (oneField Z a l i)) ∂ν)
    ∂white (Fin n × I)

theorem site_score (X : Kern) (w : Fin m → ℝ)
    (h : ∀ i, rowDot Z i i = β^2) (a : Fin n × I → ℝ) (l : Fin m) (p : History n) :
    gScore (pairMark (localMark β X) w) (siteTree β Z) 1 (renorm 1) a (p,l) =
    w l + fieldSite β X (oneField Z a l) p := by
  simp only [gScore,pairMark,fieldSite,Fintype.sum_prod_type,Pi.one_apply,one_mul,renorm,
    one_pow,siteTree]
  rw [add_comm (localMark ..),add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold fieldSpin oneField
  rw [← h l,rowDot,Finset.sum_mul,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem site_free_price (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n)
    (ν : Measure (Fin m)) [IsProbabilityMeasure ν] (w : Fin m → ℝ)
    (h : ∀ i, rowDot Z i i = β^2) :
    wickValue ((freeLoops n Γ β).prod ν) (pairMark (localMark β X) w) (siteTree β Z) =
      treeSpinPrice Γ β X n ν w Z := by
  have := free_prob hg hb n
  unfold wickValue gValue gLog expoZ treeSpinPrice
  apply integral_congr_ae
  filter_upwards with a
  have v : Tame (pairMark (localMark (n:=n) β X) w) :=
    tame_add (pair_tame (local_tilt_tame β X n) measurable_fst)
      (pair_tame (finite_tame w) measurable_snd)
  rw [integral_prod_symm _ (tame_int (tame_exp (score_tame v (site_tree_tame β Z) _ _ _)))]
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  simp_rw [site_score X w h,Real.exp_add]
  rw [integral_const_mul,← terminal_product hg hb X hn]
  rfl

theorem finite_guerra_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n)
    (ν : Measure (Fin m)) [IsProbabilityMeasure ν] (w : Fin m → ℝ)
    (q : ∀ i, Q i i = 1) (hz : ∀ i j, rowDot Z i j = β^2 * Q i j)
    (hy : ∀ i j, rowDot Y i j = n * (β^2/2) * Q i j ^ 2) :
    totalW Γ β X n ≤ treeSpinPrice Γ β X n ν w Z - wickValue ν w Y := by
  have e := original_wick_upper hg hb X hn ν w hz hy
  rw [site_free_price hg hb X hn ν w (fun i => by rw [hz,q,mul_one])] at e
  exact le_sub_iff_add_le.mpr e

-- REPORTS
end SK
end
end
#check SK.site_score
#print axioms SK.site_score
#check SK.site_free_price
#print axioms SK.site_free_price
#check SK.finite_guerra_upper
#print axioms SK.finite_guerra_upper
