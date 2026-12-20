module
public import SKColdWindingSamples

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

def latticeConv (f g : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  ∑' y : ℤ, f y*g (x-y)

def convReindex : (ℤ×ℤ) ≃ (ℤ×ℤ) :=
  { toFun := fun p => (p.2,p.1-p.2)
    invFun := fun p => (p.1+p.2,p.1)
    left_inv := fun p => Prod.ext (by dsimp;omega) rfl
    right_inv := fun p => Prod.ext rfl (by dsimp;omega) }

theorem latticeConv_weighted (a f g : ℤ → ℝ≥0∞) :
    (∑' z, a z*latticeConv f g z) =
      ∑' y, ∑' x, a (y+x)*(f y*g x) := by
  unfold latticeConv
  simp_rw [←ENNReal.tsum_mul_left]
  rw [←ENNReal.tsum_prod (f := fun z y => a z*(f y*g (z-y)))]
  let w := fun p : ℤ×ℤ => a (p.1+p.2)*(f p.1*g p.2)
  calc
    _ = ∑' p, w (convReindex p) := by
      apply tsum_congr
      intro p
      change a p.1*(f p.2*g (p.1-p.2))=a (p.2+(p.1-p.2))*(f p.2*g (p.1-p.2))
      rw [show p.2+(p.1-p.2)=p.1 by omega]
    _ = ∑' p, w p := convReindex.tsum_eq w
    _ = _ := ENNReal.tsum_prod (f := fun y x => a (y+x)*(f y*g x))

theorem mass_latticeConv (f g : ℤ → ℝ≥0∞) : mass (latticeConv f g)=mass f * mass g := by
  have h := latticeConv_weighted (fun _ => 1) f g
  simpa only [one_mul,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,mass] using h

def far (h R : ℝ) (z : ℤ) : ℝ≥0∞ := if R < (|h*(z:ℝ)|) then 1 else 0

theorem far_sum (h R S : ℝ) (u v : ℤ) :
    far h (R+S) (u+v) ≤ far h R u+far h S v := by
  unfold far
  have htri : |h*((u+v:ℤ):ℝ)| ≤ |h*(u:ℝ)|+|h*(v:ℝ)| := by
    rw [Int.cast_add,mul_add]
    exact abs_add_le _ _
  by_cases h0 : R+S < (|h*((u+v:ℤ):ℝ)|)
  · by_cases h1 : R < (|h*(u:ℝ)|)
    · rw [if_pos h0,if_pos h1]
      exact le_add_of_nonneg_right zero_le
    · have h2 : S < (|h*(v:ℝ)|) := by linarith [not_lt.mp h1]
      rw [if_pos h0,if_neg h1,if_pos h2,zero_add]
  · rw [if_neg h0]
    exact zero_le

theorem tail_weighted (h R : ℝ) (f : ℤ → ℝ≥0∞) : tail h R f = ∑' z, far h R z*f z := by
  unfold tail far
  apply tsum_congr
  intro z
  split <;> simp [*]

/-- Exact physical-distance convolution tightness inequality. Each term uses
ordinary lattice counting after the physical mesh factor was absorbed into
the sampled kernels. -/
theorem tail_latticeConv (h R S : ℝ) (f g : ℤ → ℝ≥0∞) :
    tail h (R+S) (latticeConv f g) ≤
      tail h R f*mass g + mass f*tail h S g := by
  rw [tail_weighted,latticeConv_weighted]
  calc
    _ ≤ ∑' y,∑' x,(far h R y+far h S x)*(f y*g x) :=
      ENNReal.tsum_le_tsum (fun y => ENNReal.tsum_le_tsum fun x =>
        mul_le_mul_of_nonneg_right (far_sum h R S y x) zero_le)
    _ = _ := by
      simp_rw [add_mul,ENNReal.tsum_add]
      congr 1
      · simp only [mass,tail_weighted]
        simp_rw [←mul_assoc,ENNReal.tsum_mul_left]
        exact ENNReal.tsum_mul_right
      · simp only [mass,tail_weighted]
        have he (y x : ℤ) : far h S x*(f y*g x)=f y*(far h S x*g x) := by ac_rfl
        simp_rw [he,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem tail_mono_radius {h R S : ℝ} (hRS : R≤S) (f : ℤ → ℝ≥0∞) :
    tail h S f ≤ tail h R f := by
  unfold tail
  apply ENNReal.tsum_le_tsum
  intro z
  by_cases hz : S < (|h*(z:ℝ)|)
  · rw [if_pos hz,if_pos (hRS.trans_lt hz)]
  · rw [if_neg hz]
    exact zero_le

theorem tail_le_mass (h R : ℝ) (f : ℤ → ℝ≥0∞) : tail h R f≤mass f := by
  unfold tail mass
  exact ENNReal.tsum_le_tsum (fun z => by split <;> simp)

def convolutionSteps (F P : ℤ → ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0 => F
  | n+1 => latticeConv (convolutionSteps F P n) P

theorem mass_convolutionSteps (F P : ℤ → ℝ≥0∞) (n : ℕ) :
    mass (convolutionSteps F P n) = mass F*(mass P)^n := by
  induction n with
  | zero => simp [convolutionSteps]
  | succ n ih => rw [convolutionSteps,mass_latticeConv,ih,pow_succ,mul_assoc]

/-- A finite head of the actual geometric renewal is uniformly tight once the
two sampled input tails are tight and the common convolution mass is ≤1. -/
theorem finiteHead_tail {h R : ℝ} (_hR : 0≤R) (F P : ℤ → ℝ≥0∞)
    (hP : mass P ≤ 1) (n : ℕ) :
    tail h (((n:ℝ)+1)*R) (convolutionSteps F P n) ≤
      tail h R F + (n:ℝ≥0∞)*(mass F*tail h R P) := by
  induction n with
  | zero => simp [convolutionSteps]
  | succ n ih =>
    rw [convolutionSteps,Nat.cast_succ,Nat.cast_succ,
      show ((n:ℝ)+1+1)*R=((n:ℝ)+1)*R+R by ring]
    have hmn : mass (convolutionSteps F P n)≤mass F := by
      rw [mass_convolutionSteps]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hP) zero_le).trans_eq (mul_one _)
    calc
      _ ≤ tail h (((n:ℝ)+1)*R) (convolutionSteps F P n)*mass P +
          mass (convolutionSteps F P n)*tail h R P :=
        tail_latticeConv h _ _ _ _
      _ ≤ tail h (((n:ℝ)+1)*R) (convolutionSteps F P n) +
          mass F*tail h R P :=
        add_le_add ((mul_le_mul_of_nonneg_left hP zero_le).trans_eq (mul_one _))
          (mul_le_mul_of_nonneg_right hmn zero_le)
      _ ≤ (tail h R F + (n:ℝ≥0∞)*(mass F*tail h R P)) +
          mass F*tail h R P := add_le_add ih le_rfl
      _ = _ := by rw [add_mul,one_mul,add_assoc]

def renewalKernel (F P : ℤ → ℝ≥0∞) (z : ℤ) := ∑' j : ℕ, convolutionSteps F P j z

theorem tail_renewalKernel (h R : ℝ) (F P : ℤ → ℝ≥0∞) :
    tail h R (renewalKernel F P)=∑' n : ℕ, tail h R (convolutionSteps F P n) := by
  simp only [tail_weighted,renewalKernel,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm (f := fun z n => far h R z * convolutionSteps F P n z)

end SKCold.Winding
end

#print axioms SKCold.Winding.tail_latticeConv
#print axioms SKCold.Winding.finiteHead_tail
#print axioms SKCold.Winding.tail_renewalKernel
