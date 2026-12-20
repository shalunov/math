module
public import SKTSelection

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


def adjusted (F : ℝ → ℝ) (d : ℝ) (x : ℝ) :=
  deriv (deriv F) x + d * deriv F x ^ 2

def scored (F : ℝ → ℝ) (d : ℝ) (G : ℝ → ℝ) (x : ℝ) :=
  Real.exp (d*F x) * G x

structure Spatial (F : ℝ → ℝ) (d : ℝ) : Prop where
  smooth : heatSmooth F
  twice : Differentiable ℝ (deriv F)
  three : Differentiable ℝ (adjusted F d)
  bound : ∀ x, |deriv (adjusted F d) x + d * deriv F x * adjusted F d x| ≤ 1+6*(1-d)

theorem unit_product (e : |a| ≤ 1) (j : |p| ≤ 1) : |a*p| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) e).trans j

theorem adj_bound (h : heatSmooth F) (p : d ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |adjusted F d x| ≤ 2 := by
  have b := (h x).1
  have j := unit_product (show |d| ≤ 1 by rw [abs_of_nonneg p.1];exact p.2) (unit_product b b)
  rw [←sq] at j
  exact (abs_add_le _ _).trans (by linarith [jet_curvature h x])

theorem adj_change (h : Spatial F d) (b : d ∈ Set.Icc (0:ℝ) 1) (e : 0 ≤ a) (j : a ≤ d) :
    Spatial F a := by
  have l (x : ℝ) : HasDerivAt (adjusted F a)
      (deriv (adjusted F d) x + (a-d)*(2 * deriv F x * deriv (deriv F) x)) x := by
    have k := (h.three x).hasDerivAt.add (((h.twice x).hasDerivAt.pow 2).const_mul (a-d))
    rw [show adjusted F a = fun y => adjusted F d y + (a-d)*deriv F y^2 by
      ext y;unfold adjusted;ring]
    simpa only [Pi.add_def,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using k
  refine ⟨h.smooth,h.twice,fun x => (l x).differentiableAt,fun x => ?_⟩
  rw [(l x).deriv]
  have k := (h.smooth x).1
  have w := unit_product k (jet_curvature h.smooth x)
  have o := unit_product k (unit_product k k)
  have c : |3*(deriv F x * deriv (deriv F) x)+(a+d)*(deriv F x*(deriv F x*deriv F x))| ≤ 6 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (a+d),abs_of_nonneg (add_nonneg e b.1),abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith [b.2]
  refine le_trans (b:=|(deriv (adjusted F d) x + d * deriv F x * adjusted F d x) +
    (a-d)*(3*(deriv F x * deriv (deriv F) x)+(a+d)*(deriv F x*(deriv F x*deriv F x)))|) ?_ ?_
  · apply le_of_eq; congr 1; unfold adjusted;ring
  apply (abs_add_le _ _).trans
  rw [abs_mul (a-d),abs_of_nonpos (sub_nonpos.mpr j)]
  linarith [h.bound x,mul_le_mul_of_nonneg_left c (neg_nonneg.mpr (sub_nonpos.mpr j))]

theorem curvature_lip (h : Spatial F d) (p : d ∈ Set.Icc (0:ℝ) 1) :
    Differentiable ℝ (deriv (deriv F)) ∧ ∀ x, |deriv (deriv (deriv F)) x| ≤ 7 := by
  have r := adj_change h p le_rfl p.1
  have w := r.three
  have y := r.bound
  simp only [show adjusted F 0 = deriv (deriv F) by ext; simp [adjusted],zero_mul,add_zero] at w y
  exact ⟨w,fun x => by linarith [y x]⟩
-- REPORTS
end SK
end
end
#check SK.unit_product
#print axioms SK.unit_product
#check SK.adj_bound
#print axioms SK.adj_bound
#check SK.adj_change
#print axioms SK.adj_change
#check SK.curvature_lip
#print axioms SK.curvature_lip
