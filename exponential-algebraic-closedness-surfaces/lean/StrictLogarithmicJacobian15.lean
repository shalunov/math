module
public import StrictCornerDirection15
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

/-- Multiplicative exponential coordinates differentiate Laurent monomials
without positive-exponent or choice of logarithm assumptions. -/
def toricLine (t v : Vec d) (s : ℂ) : Vec d := t * expo (s • v)

@[simp] theorem toricLine_zero (t v : Vec d) : toricLine t v 0 = t := by
  ext j; simp [toricLine,expo]

theorem hasDerivAt_toricLine (t v : Vec d) : HasDerivAt (toricLine t v) (t*v) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  simpa [toricLine,expo] using ((((hasDerivAt_id (0:ℂ)).mul_const (v j)).cexp).const_mul (t j))

theorem monMap_toricLine (C : Rows n d) (t v : Vec d) (s : ℂ) (i : Fin n) :
    monMap C (toricLine t v s) i = monMap C t i * Complex.exp (s * integralRows C v i) := by
  have li : lin (C i) (s • v) = s * integralRows C v i := by
    simpa only [integralRows_apply,addMap,Pi.smul_apply,smul_eq_mul] using congrFun (map_smul (integralRows C) s v) i
  change chi (C i) (t * expo (s • v)) = _
  rw [show chi (C i) (t * expo (s • v)) = chi (C i) t * chi (C i) (expo (s • v)) by
    simp [chi, mul_zpow,Finset.prod_mul_distrib], chi_expo, li]
  rfl

/-- Pullback of an actual invariant logarithmic differential on an
analytic unit times a Laurent map, tested on arbitrary log-tangent v. -/
theorem scaled_log_derivative (C : Rows n d) (u : Vec d → ℂ) (i : Fin n) (t v : Vec d)
    (ht : Torus t) (hu : u t ≠ 0) (diff : DifferentiableAt ℂ u t) :
    deriv (fun s => u (toricLine t v s) * monMap C (toricLine t v s) i) 0 /
        (u t * monMap C t i) =
      integralRows C v i + fderiv ℂ u t (t*v) / u t := by
  have hu' : HasDerivAt (fun s => u (toricLine t v s)) (fderiv ℂ u t (t*v)) 0 := by
    exact diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_toricLine _ _) (toricLine_zero _ _).symm
  have hm : HasDerivAt (fun s => monMap C (toricLine t v s) i)
      (monMap C t i * integralRows C v i) 0 := by
    simp only [monMap_toricLine]
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const (integralRows C v i)).cexp.const_mul (monMap C t i))
  have eq := (hu'.mul hm).deriv
  simp only [Pi.mul_def,toricLine_zero] at eq
  rw [eq]
  field_simp [hu, mon_torus C ht i]
  simp only [Pi.mul_def]
  ring

/-- Analytic-unit correction in logarithmic normal coordinates. -/
def cornerJac (C : Rows n d) (u : Fin n → Vec d → ℂ) (t : Vec d) :
    Matrix (Fin n) (Fin d) ℂ :=
  fun i j => (C i j : ℂ) + fderiv ℂ (u i) t (t * Pi.single j 1) / u i t

@[simp] theorem cornerJac_zero (C : Rows n d) (u : Fin n → Vec d → ℂ) :
    cornerJac C u 0 = fun i j => (C i j : ℂ) := by
  ext i j; simp [cornerJac]

theorem cornerJac_continuousAt (C : Rows n d) (u : Fin n → Vec d → ℂ)
    (h : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0) :
    ContinuousAt (cornerJac C u) 0 := by
  apply continuousAt_pi.mpr; intro i
  apply continuousAt_pi.mpr; intro j
  apply continuousAt_const.add
  apply ContinuousAt.div _ (h i).continuousAt (nz i)
  apply ContinuousAt.clm_apply
  · exact (h i).contDiffAt.continuousAt_fderiv (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  · exact continuousAt_id.mul continuousAt_const

theorem integralRows_single (C : Rows n d) (i : Fin n) (j : Fin d) :
    integralRows C (Pi.single j 1) i = (C i j : ℂ) := by
  classical
  simp [addMap,lin,Pi.single_apply,Finset.sum_ite_eq',mul_ite]

theorem cornerJac_actual (C : Rows n d) (u : Fin n → Vec d → ℂ)
    (t : Vec d) (ht : Torus t) (hu : ∀ i, u i t ≠ 0)
    (hd : ∀ i, DifferentiableAt ℂ (u i) t) (i : Fin n) (j : Fin d) :
    cornerJac C u t i j = deriv (fun s => u i (toricLine t (Pi.single j 1) s) *
      monMap C (toricLine t (Pi.single j 1) s) i) 0 / (u i t * monMap C t i) := by
  rw [scaled_log_derivative C (u i) i t _ ht (hu i) (hd i),integralRows_single]
  rfl

end EAC.ResultI.StrictCone
end
