module
public import SKStrictSum

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
theorem factorial_budget (Γ β x : ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (he : u ≤ β) :
    budget (3*scaleK Γ β N) x N u ≤ 3 * (rate Γ β * |x|)^N * N.factorial := by
  have h := gevrey_nn Γ β 2
  have hp := hu.trans he
  have hn : 0 < (N.factorial:ℝ) := by positivity
  calc
    _ ≤ 3*((1+gevreyC Γ β 2)^N * (4^N*(N.factorial:ℝ)^2))*(3*|x| *β)^N/N.factorial := by
      unfold budget scaleK
      gcongr
      exact factorial_double N
    _ = 3*(rate Γ β * |x|)^N * N.factorial := by
      unfold rate
      rw [show 12*(1+gevreyC Γ β 2)*β*|x| = (1+gevreyC Γ β 2)*4*(3*|x| *β) by ring]
      simp only [mul_pow]
      field_simp

variable {Γ β h d : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (hh : 0 ≤ h) (hd : 0 ≤ d)
  (he : h+d ≤ β)
include hg hb hh hd he

theorem ray_factorial {N : ℕ} (hn : admissible Γ β N n) (x : ℝ) :
    ‖rayVal Γ β x n h d - rayPoly Γ β x n h d N‖ ≤ 3 * (rate Γ β * |x|)^N * N.factorial := by
  refine le_trans ?_ (factorial_budget Γ β x N (add_nonneg hh hd) he)
  unfold rayVal rayPoly rayJet
  split_ifs with ht
  · exact boundC hg hb hn x true N h d (h+d) hh ht.le (by linarith) 0 (by omega)
  exact boundC hg hb hn x false N d h (h+d) hd (le_of_not_gt ht) (by linarith) 0 (by omega)

theorem factorial_diameter {N : ℕ} (hn : admissible Γ β N n) {R x : ℝ} (hx : |x| ≤ R) :
    ‖Dn n Γ β h d x‖ ≤ 3 * (rate Γ β * |x|)^N * N.factorial + polyDiff Γ β n h d R N := by
  rw [real_D Γ x n hb hh hd,norm_div,Complex.norm_ofNat]
  have a := ray_factorial hg hb hh hd he hn x
  have b := ray_factorial hg hb le_rfl hd (by linarith) hn x
  have c := poly_compare Γ β n h d N hx
  have j := (norm_sub_le (rayVal Γ β x n h d - rayPoly Γ β x n h d N)
    (rayVal Γ β x n 0 d - rayPoly Γ β x n 0 d N)).trans (add_le_add a b)
  have k := (norm_add_le _ _).trans (add_le_add j c)
  rw [show (rayVal Γ β x n h d - rayPoly Γ β x n h d N) -
      (rayVal Γ β x n 0 d - rayPoly Γ β x n 0 d N) +
      (rayPoly Γ β x n h d N - rayPoly Γ β x n 0 d N) =
      rayVal Γ β x n h d - rayVal Γ β x n 0 d by ring] at k
  linarith [norm_nonneg (rayPoly Γ β x n h d N - rayPoly Γ β x n 0 d N)]


omit hb in
theorem microscopic_remainder (hp : 0 < β) (N : ℕ) (x : ℝ) :
    limsup (fun n => ‖Dn n Γ β h d x‖) atTop ≤ 3*(rate Γ β * |x|)^N * N.factorial := by
  let L := 3*(rate Γ β * |x|)^N * N.factorial
  have t : Tendsto (fun n => L + polyDiff Γ β n h d |x| N) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add (poly_diff_limit hg hp h d |x| N)
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le _ (fun _ => norm_nonneg _))
    t.isBoundedUnder_le).trans_eq t.limsup_eq
  filter_upwards [large_volume Γ β N] with n hn
  exact factorial_diameter hg hp.le hh hd he hn le_rfl

omit hh hd he in
theorem microscopic_square (q k : ℕ) (sites : ∀ n, Finset (Fin n)) (w : ∀ n, Word (sites n))
    (hq : ∀ᶠ n in atTop, (sites n).card ≤ q) (hk : ∀ᶠ n in atTop, (w n).order = k) :
    limsup (fun n => ‖averaged Γ β (fun J => star ((w n).eval Γ J) * (w n).eval Γ J)‖) atTop ≤
      gevreyC Γ β q ^ (2*k) * ((2*k).factorial : ℝ)^2 := by
  have t := microscopic_gevrey hg hb q (2*k) sites (fun n => (w n).adj.mul (w n)) hq
    (by filter_upwards [hk] with n hn;simp only [Word.order,hn,two_mul])
  simp only [Word.eval] at t
  exact t

-- REPORTS
end SK
end
end
#check SK.factorial_budget
#print axioms SK.factorial_budget
#check SK.ray_factorial
#print axioms SK.ray_factorial
#check SK.factorial_diameter
#print axioms SK.factorial_diameter
#check SK.microscopic_remainder
#print axioms SK.microscopic_remainder
#check SK.microscopic_square
#print axioms SK.microscopic_square
