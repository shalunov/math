module
public import SKSiteMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {Γ β : ℝ} {k l : ℕ}

theorem prod_bound (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (a : LocalWord n k) (b : LocalWord n l) :
    ‖prodAvg Γ β a b‖ ≤ fixedBound Γ β (k+l) := by
  rw [(pair_assembly hg hb a b).2]
  apply mean_uniform hn
  intro i j
  have q := fixed_word hn hg hb (atPair a b i j) (pair_size ..)
  simp only [pair_deg,pair_eval] at q
  exact q

theorem swap_trivial (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) {R : Finset (Fin n)}
    (u : Word S) (a : Word T) (b : Word R) (v : Word S)
    (ht : T ⊆ S) (hr : R ⊆ S) (hq : S.card ≤ 2) :
    ‖swapGap Γ β u a b v‖ ≤ 2 * fixedBound Γ β (u.order+(a.order+b.order)+v.order) := by
  have x := fixed_word hn hg hb (.mul (.mul u (.mul (a.enlarge ht) (b.enlarge hr))) v) hq
  have y := fixed_word hn hg hb (.mul (.mul u (.mul (b.enlarge hr) (a.enlarge ht))) v) hq
  simp only [Word.eval,enlarge_eval,Word.order,enlarge_order] at x y
  rw [Nat.add_comm b.order a.order] at y
  rw [swapGap,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add x y)

def exchangeCost (Γ β : ℝ) (k : ℕ) := 2 * errorK Γ β 2 k + 2 * fixedBound Γ β k

theorem avg_swap (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (u v : ∀ i j : Fin n, Word ({i,j} : Finset (Fin n))) (a : LocalWord n k) (b : LocalWord n l)
    {s : ℕ} (degree : ∀ i j, (u i j).order+(k+l)+(v i j).order = s) :
    ‖mean2 (fun i j => swapGap Γ β (u i j) (a.atSite i) (b.atSite j) (v i j))‖ ≤
      exchangeCost Γ β s / n := by
  rw [exchangeCost,add_div]
  apply mean_control hn
  intro i j
  by_cases h : i=j
  · rw [if_pos h]
    have d := swap_trivial hn hg hb (u i j) (a.atSite i) (b.atSite j) (v i j)
      (by simp) (by simp) (pair_size ..)
    rw [a.deg,b.deg,degree] at d
    exact d.trans (le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num)
      (error_nn ..)) (by positivity)))
  · rw [if_neg h,add_zero]
    have d := exchange_at hn hg hb (u i j) (a.atSite i) (b.atSite j) (v i j)
      (by simp) (by simp) (by simp [h]) (pair_size ..)
    rw [a.deg,b.deg,degree] at d
    exact d

theorem unit_out (Γ : ℝ) (S : Finset (Fin n)) {R : Finset (Fin n)}
    (a : Word T) (b : Word R) :
    fourProd Γ (unitWord S) a b (unitWord S) = fun J => a.eval Γ J * b.eval Γ J := by
  funext J;simp [fourProd,unitWord,Word.eval]

theorem avg_comm (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k)
    (b : LocalWord n l) :
    ‖prodAvg Γ β a b - prodAvg Γ β b a‖ ≤ exchangeCost Γ β (k+l) / n := by
  have h := avg_swap hn hg hb (fun i j => unitWord {i,j}) (fun i j => unitWord {i,j}) a b
    (s := k+l) (by simp [unitWord,Word.order])
  simp only [swapGap,unit_out] at h
  rw [(pair_assembly hg hb a b).2,(pair_assembly hg hb b a).2,
    ← mean_swap (pairE Γ β b a),mean_sub]
  exact h

-- REPORTS
end SK
end
end
#check SK.prod_bound
#print axioms SK.prod_bound
#check SK.swap_trivial
#print axioms SK.swap_trivial
#check SK.avg_swap
#print axioms SK.avg_swap
#check SK.unit_out
#print axioms SK.unit_out
#check SK.avg_comm
#print axioms SK.avg_comm
