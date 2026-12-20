module
public import SKSiteSwap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {Γ β : ℝ} {k l : ℕ}
def prodReal (Γ β : ℝ) (a : LocalWord n k) (b : LocalWord n l) (J : Bonds n) :=
  (expectation Γ β (fun P => a.avg Γ P * b.avg Γ P) J).re

def sqAvg (Γ β : ℝ) (a : LocalWord n k) := (prodAvg Γ β a.dag a).re

theorem prod_real_int (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k) (b : LocalWord n l) :
    Integrable (prodReal Γ β a b) (bondLaw n) := (pair_assembly hg hb a b).1.re

theorem prod_mean (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k) (b : LocalWord n l) :
    (∫ J, prodReal Γ β a b J ∂bondLaw n) = (prodAvg Γ β a b).re :=
  integral_re (pair_assembly hg hb a b).1

theorem sq_prod (Γ β : ℝ) (a : LocalWord n k) (J : Bonds n) :
    prodReal Γ β a.dag a J = energySq (basis (potential J) Γ) β (a.avg Γ J) := by
  simp only [prodReal,expectation,dag_avg];rfl

theorem sq_mean_nn (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k) :
    0 ≤ sqAvg Γ β a := by
  rw [sqAvg,← prod_mean hg hb]
  exact integral_nonneg fun J => by rw [sq_prod];exact sq_nonnegative ..

theorem thermal_average (hg : 0 ≤ Γ) (hb : 0 < β) (a : LocalWord n k)
    {t : ℝ} (ht : 0 < t) :
    sqAvg Γ β a.next ≤
      (β⁻¹+t)*((prodAvg Γ β a.dag a.next).re - (prodAvg Γ β a.next a.dag).re) +
      (t^2)⁻¹ * sqAvg Γ β a.next.next := by
  have hi {r s : ℕ} (x : LocalWord n r) (y : LocalWord n s) := prod_real_int hg hb.le x y
  have h (J : Bonds n) : prodReal Γ β a.next.dag a.next J ≤
      (β⁻¹+t)*(prodReal Γ β a.dag a.next J - prodReal Γ β a.next a.dag J) +
      (t^2)⁻¹ * prodReal Γ β a.next.next.dag a.next.next J := by
    rw [sq_prod,sq_prod]
    simp only [prodReal,expectation,next_avg,dag_avg]
    exact thermal_cut (basis (potential J) Γ) hb ht (a.avg Γ J)
  have h1 := ((hi a.dag a.next).sub (hi a.next a.dag)).const_mul (β⁻¹+t)
  have h2 := (hi a.next.next.dag a.next.next).const_mul (t^2)⁻¹
  have q := integral_mono (hi a.next.dag a.next) (h1.add h2) h
  simp only [Pi.add_apply,Pi.sub_apply] at q
  rw [integral_add (show Integrable (fun J => (β⁻¹+t)*(prodReal Γ β a.dag a.next J - prodReal Γ β a.next a.dag J)) (bondLaw n) from h1) h2,integral_const_mul,integral_const_mul,integral_sub (hi a.dag a.next) (hi a.next a.dag)] at q
  simp only [prod_mean hg hb.le] at q
  exact q

theorem motion_estimate (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (a : LocalWord n k)
    {t : ℝ} (ht : 0 < t) :
    sqAvg Γ β a.next ≤ (β⁻¹+t) * (exchangeCost Γ β (k+(k+1)) / n) +
      (t^2)⁻¹ * fixedBound Γ β (k+2+(k+2)) := by
  refine (thermal_average hg hb a ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (avg_comm hn hg hb.le _ _)
  · exact (Complex.re_le_norm _).trans
      (prod_bound hn hg hb.le a.next.next.dag a.next.next)

theorem prod_young (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k) (b : LocalWord n l)
    {u : ℝ} (hu : 0 < u) :
    ‖prodAvg Γ β a b‖ ≤ u * sqAvg Γ β a.dag + u⁻¹ * sqAvg Γ β b := by
  have h (J : Bonds n) : ‖expectation Γ β (fun P => a.avg Γ P * b.avg Γ P) J‖ ≤
      u * prodReal Γ β a.dag.dag a.dag J + u⁻¹ * prodReal Γ β b.dag b J := by
    rw [sq_prod,sq_prod]
    have p := weighted_cross (basis (potential J) Γ) β (star (a.avg Γ J)) (b.avg Γ J) hu
    rw [star_star] at p
    rw [dag_avg];exact p
  have h1 := (prod_real_int hg hb a.dag.dag a.dag).const_mul u
  have h2 := (prod_real_int hg hb b.dag b).const_mul u⁻¹
  have q := norm_integral_le_of_norm_le (h1.add h2) (Eventually.of_forall h)
  simp only [Pi.add_apply] at q
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,prod_mean hg hb,prod_mean hg hb] at q
  exact q

-- REPORTS
end SK
end
end
#check SK.prod_real_int
#print axioms SK.prod_real_int
#check SK.prod_mean
#print axioms SK.prod_mean
#check SK.sq_prod
#print axioms SK.sq_prod
#check SK.sq_mean_nn
#print axioms SK.sq_mean_nn
#check SK.thermal_average
#print axioms SK.thermal_average
#check SK.motion_estimate
#print axioms SK.motion_estimate
#check SK.prod_young
#print axioms SK.prod_young
