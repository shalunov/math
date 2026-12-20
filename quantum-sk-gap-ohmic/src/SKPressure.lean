module
public import SKDisorder

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ} {T : Type} [Fintype T] {I : Type} [Fintype I]
def actionD (w : T → ℝ) (β : ℝ) (x : T → Cube n) (g : Sample n) :=
  ∑ t, w t * (-β * energy g (x t))

def coeffD (w : T → ℝ) (β : ℝ) (x : T → Cube n) (p : Bond n) :=
  ∑ t, w t * fieldCoeff β (x t) p

def diagonalD (x : T → Cube n) (p : T × T) := overlap (x p.1) (x p.2)
def pairing (w : T → ℝ) (D E : T × T → ℝ) :=
  ∑ t, ∑ u, (w t * w u) * (D (t,u) * E (t,u))

theorem as_linearD (w : T → ℝ) (β : ℝ) (x : T → Cube n) (g : Sample n) :
    actionD w β x g = linear (coeffD w β x) g := by
  simp only [actionD,exponent,linear,coeffD,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem coeff_square (hn : 0 < n) (w : T → ℝ) (β : ℝ) (x : T → Cube n) :
    (∑ p, coeffD w β x p ^ 2) =
      n * (β^2/2) * pairing w (diagonalD x) (diagonalD x) := by
  simp only [coeffD, sq (∑ _ : T, _), sum_mul_sum]
  rw [sum_comm]
  unfold pairing
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [diagonalD]
  rw [show (∑ p, w i * fieldCoeff β (x i) p * (w j * fieldCoeff β (x j) p)) =
      w i * w j * ∑ p, fieldCoeff β (x i) p * fieldCoeff β (x j) p by
        rw [mul_sum];exact sum_congr rfl fun _ _ => by ring,
      contraction hn]
  ring

def costD (n : ℕ) (β : ℝ) := (n:ℝ)*(β^2/4)

def wick (w : T → ℝ) (β : ℝ) (x : T → Cube n) (g : Sample n) :=
  Real.exp (actionD w β x g - costD n β * pairing w (diagonalD x) (diagonalD x))

theorem wick_one (hn : 0 < n) (w : T → ℝ) (β : ℝ) (x : T → Cube n) :
    (∫ g, wick w β x g ∂disorder n) = 1 := by
  simp_rw [wick, as_linearD,Real.exp_sub]
  rw [integral_div,laplace,coeff_square hn]
  unfold costD
  rw [show ∀ a : ℝ, (n:ℝ)*(β^2/2)*a/2=n*(β^2/4)*a by intro;ring,
    div_self (Real.exp_pos _).ne']

theorem wick_int (hn : 0 < n) (w : T → ℝ) (β : ℝ) (x : T → Cube n) :
    Integrable (wick w β x) (disorder n) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (wick_one hn w β x))

def marked (w : T → ℝ) (β : ℝ) (x : I → T → Cube n) (base : I → ℝ)
    (L : T × T → ℝ) (g : Sample n) :=
  ∑ i, (base i * Real.exp (n * pairing w L (diagonalD (x i)))) * wick w β (x i) g

theorem marked_mean (hn : 0 < n) (w : T → ℝ) (β : ℝ) (x : I → T → Cube n)
    (base : I → ℝ) (L : T × T → ℝ) :
    (∫ g, marked w β x base L g ∂disorder n) =
      ∑ i, base i * Real.exp (n * pairing w L (diagonalD (x i))) := by
  unfold marked
  rw [integral_finsetSum _ fun i _ => (wick_int hn w β (x i)).const_mul _]
  simp only [integral_const_mul,wick_one hn,mul_one]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ} {T : Type} [Fintype T] {I : Type} [Fintype I]

def distD (w : T → ℝ) (D E : T × T → ℝ) := pairing w (D-E) (D-E)

theorem dist_nn {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (D E : T × T → ℝ) :
    0 ≤ distD w D E :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (mul_self_nonneg _)

theorem polarization (w : T → ℝ) (D E : T × T → ℝ) :
    distD w D E = pairing w D D - 2 * pairing w E D + pairing w E E := by
  unfold distD pairing
  simp only [Pi.sub_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def shifted (β : ℝ) (L E : T × T → ℝ) := fun p => L p + β^2/2 * E p

theorem shift_formula (w : T → ℝ) (β : ℝ) (L E D : T × T → ℝ) :
    pairing w (shifted β L E) D = pairing w L D + β^2/2 * pairing w E D := by
  unfold pairing shifted
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def original (w : T → ℝ) (β : ℝ) (L : T × T → ℝ) (g : Sample n)
    (x : T → Cube n) := Real.exp (actionD w β x g + n * pairing w L (diagonalD x))

def touching (w : T → ℝ) (β : ℝ) (L E : T × T → ℝ) (g : Sample n)
    (x : I → T → Cube n) (base : I → ℝ) :=
  Real.exp (-(costD n β * pairing w E E)) * marked w β x base (shifted β L E) g

theorem touch_identity (w : T → ℝ) (β : ℝ) (L E : T × T → ℝ) (g : Sample n)
    (x : I → T → Cube n) (base : I → ℝ) :
    touching w β L E g x base =
      ∑ i, base i * original w β L g (x i) *
        Real.exp (-(costD n β * distD w (diagonalD (x i)) E)) := by
  unfold touching marked
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold original wick
  rw [shift_formula,polarization]
  simp only [mul_assoc]
  rw [mul_left_comm,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  unfold costD
  congr 2
  ring

theorem pressure_lower {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (β : ℝ) (L E : T × T → ℝ)
    (g : Sample n) (x : I → T → Cube n) {base : I → ℝ} (hb : ∀ i, 0 ≤ base i) :
    touching w β L E g x base ≤ ∑ i, base i * original w β L g (x i) := by
  rw [touch_identity]
  apply sum_le_sum
  intro i _
  have ha : 0 ≤ costD n β := by unfold costD;positivity
  exact mul_le_of_le_one_right (mul_nonneg (hb _) (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (dist_nn hw _ _))))

theorem pressure_upper {J : Type} [Fintype J] (w : T → ℝ) (β : ℝ) (L : T × T → ℝ)
    (g : Sample n) (x : I → T → Cube n) {base : I → ℝ} (hb : ∀ i, 0 ≤ base i)
    (E : J → T × T → ℝ) (δ : ℝ) (net : ∀ i, ∃ j, distD w (diagonalD (x i)) (E j) ≤ δ) :
    (∑ i, base i * original w β L g (x i)) ≤
      Real.exp (costD n β * δ) * ∑ j, touching w β L (E j) g x base := by
  simp_rw [touch_identity]
  rw [sum_comm (f := fun j i => base i * original w β L g (x i) *
    Real.exp (-(costD n β * distD w (diagonalD (x i)) (E j)))),mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := net i
  have a : 0 ≤ costD n β := by unfold costD;positivity
  have b : 0 ≤ base i * original w β L g (x i) := mul_nonneg (hb i) (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun j => base i * original w β L g (x i) *
      Real.exp (-(costD n β * distD w (diagonalD (x i)) (E j))))
    (fun _ _ => mul_nonneg b (Real.exp_pos _).le) (mem_univ j)) (Real.exp_pos _).le)
  rw [mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right b (Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hj a]))

end SK
end
end

#check SK.as_linearD
#print axioms SK.as_linearD
#check SK.coeff_square
#print axioms SK.coeff_square
#check SK.wick_one
#print axioms SK.wick_one
#check SK.wick_int
#print axioms SK.wick_int
#check SK.marked_mean
#print axioms SK.marked_mean
#check SK.dist_nn
#print axioms SK.dist_nn
#check SK.polarization
#print axioms SK.polarization
#check SK.shift_formula
#print axioms SK.shift_formula
#check SK.touch_identity
#print axioms SK.touch_identity
#check SK.pressure_lower
#print axioms SK.pressure_lower
#check SK.pressure_upper
#print axioms SK.pressure_upper
