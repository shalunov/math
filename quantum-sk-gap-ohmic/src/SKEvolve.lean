module
public import SKRotate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Matrix Complex
structure Frozen (n : ℕ) where
  act : Bonds n → SpinMat n
  cont : Continuous act
  iso : ∀ J, star (act J) * act J = 1

def sampleRot (Γ β x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) :=
  expectation Γ β fun J => P.act J * rot Γ J x u (w.eval Γ J)

def evolve (Γ β x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) :=
  ∫ J, sampleRot Γ β x P w u J ∂bondLaw n

def pay (Γ β : ℝ) (w : Word S) (J : Bonds n) :=
  energySq (basis (potential J) Γ) β (w.eval Γ J)

theorem sample_cap (Γ β x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) (J : Bonds n)
    {L : ℝ} (hl : 0 < L) :
    ‖sampleRot Γ β x P w u J‖ ≤ L + L⁻¹ * pay Γ β w J := by
  have q := weighted_cross (basis (potential J) Γ) β (star (P.act J)) (rot Γ J x u (w.eval Γ J)) hl
  rw [star_star,rot_sq,energySq,star_star,mul_eq_one_comm.mp (P.iso J)] at q
  have e : Micro.expect (basis (potential J) Γ) (pop (basis (potential J) Γ) β) 1 = 1 := by
    change trace (gibbs (basis (potential J) Γ) β * 1) = 1
    rw [mul_one,normalized]
  rw [e,one_re,mul_one] at q
  exact q

theorem eval_cont (Γ : ℝ) (w : Word S) : Continuous (fun J => w.eval Γ J) := by
  induction w with
  | base => exact continuous_const
  | adj w h => exact h.star
  | mul a b h g => exact h.mul g
  | ad a h => exact ((ham_cont Γ).mul h).sub (h.mul (ham_cont Γ))

theorem rot_cont (Γ β x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) :
    Continuous (sampleRot Γ β x P w u) := by
  unfold sampleRot expectation rho
  simp_rw [gibbs_formula]
  have he := energy_cont (n := n) Γ (-β)
  have hn (J : Bonds n) : trace (energyExp (ham (potential J) Γ) (-β)) ≠ 0 := by
    rw [Z_trace (basis _ _)];exact Complex.ofReal_ne_zero.mpr (partition_pos _ _).ne'
  exact (((he.matrix_trace.inv₀ hn).smul he).mul
    (P.cont.mul (((energy_cont Γ _).mul (eval_cont Γ w)).mul (energy_cont Γ _)))).matrix_trace

theorem sample_deriv (Γ β x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) (J : Bonds n) :
    HasDerivAt (fun v => sampleRot Γ β x P w v J)
      (I*x*sampleRot Γ β x P w.ad u J) u := by
  have q := ((rot_deriv Γ J x u (w.eval Γ J)).const_mul (P.act J)).const_mul
    (rho (potential J) Γ β)
  have e := HasDerivAt.fun_sum (u := univ) (fun i _ => eval_deriv i i q)
  simp only [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,←mul_sum] at e
  exact e

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb
theorem pay_int (w : Word S) : Integrable (pay Γ β w) (bondLaw n) :=
  (microscopic_word hg hb (w.adj.mul w)).1.re

theorem rot_int (x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) :
    Integrable (sampleRot Γ β x P w u) (bondLaw n) := by
  refine ((integrable_const (1:ℝ)).add (pay_int hg hb w)).mono'
    (rot_cont Γ β x P w u).aestronglyMeasurable (Eventually.of_forall fun J => ?_)
  simpa using sample_cap Γ β x P w u J zero_lt_one

theorem evolve_deriv (x : ℝ) (P : Frozen n) (w : Word S) (u : ℝ) :
    HasDerivAt (evolve Γ β x P w) (I*x*evolve Γ β x P w.ad u) u := by
  have g := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := sampleRot Γ β x P w) (F' := fun v J => I*x*sampleRot Γ β x P w.ad v J)
    (x₀ := u) (s := Set.univ) univ_mem
    (Eventually.of_forall fun v => (rot_int hg hb x P w v).aestronglyMeasurable)
    (rot_int hg hb x P w u)
    ((rot_int hg hb x P w.ad u).const_mul (I*x)).aestronglyMeasurable
    (Eventually.of_forall fun J v _ => by
      rw [norm_mul];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using sample_cap Γ β x P w.ad v J zero_lt_one)
    (((integrable_const (1:ℝ)).add (pay_int hg hb w.ad)).const_mul ‖I*x‖)
    (Eventually.of_forall fun J v _ => sample_deriv Γ β x P w v J)
  rw [integral_const_mul] at g
  exact g.2

-- REPORTS
end SK
end
end
#check SK.sample_cap
#print axioms SK.sample_cap
#check SK.eval_cont
#print axioms SK.eval_cont
#check SK.rot_cont
#print axioms SK.rot_cont
#check SK.sample_deriv
#print axioms SK.sample_deriv
#check SK.pay_int
#print axioms SK.pay_int
#check SK.rot_int
#print axioms SK.rot_int
#check SK.evolve_deriv
#print axioms SK.evolve_deriv
