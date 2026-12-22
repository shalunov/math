module
public import WeightedResidualRows15
public import WeightedResidualMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I:Type*} [Fintype I] [Nonempty I]

/-- Uniform local operator norm of the residual hypersurface action. In
particular the estimate is independent of the rate of the other wall. -/
theorem wall_residual_bound (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (A:I→Vec n→L[ℂ]ℂ) (a b:I) (i j:Fin n) (p q:Fin r→MvPolynomial (Fin n) ℂ) (K:Set (Vec n)) (kc:IsCompact K):
    ∃C:ℝ,0≤C ∧ ∀(π:Vec n→Vec ((r+1)+1)) (ε:ℝ),0<ε→
      ∀(F:Vec n→ℂ) (M:ℝ),0≤M→(∀x∈K,‖F x‖≤M)→(∀x∉K,F x=0)→
      ‖cycleCoeff S π (residualBank (A a-A b) i p) (residualBank (A a-A b) j q)
        (fun x=>F x*(pairWeight (imaginary A) ε x a b:ℂ))‖≤M*C:=by
  let L:=A a-A b
  let P:=residualBank L i p
  let Q:=residualBank L j q
  obtain ⟨N,nf,bd⟩:=pair_single_mass S pr up P Q rfl K kc
  refine ⟨N.toReal,ENNReal.toReal_nonneg,fun π ε ep F M mn bound off=>?_⟩
  let w:=fun x=>pairWeight (imaginary A) ε x a b
  let G:=fun x=>F x*(w x:ℂ)
  let T:=mask K (fun g v=>bankJac P g v*bankJac Q g v*ENNReal.ofReal (laplace ε (eval (g v) (P 0)).im))
  have bounds (g:Vec ((r+1)+1)→Vec n) (v):‖coeffForm G P Q g v‖ₑ≤ENNReal.ofReal M*T g v:=by
    by_cases mem:g v∈K
    · have realb: w (g v)≤laplace ε (eval (g v) (P 0)).im:=by simpa [P,residualBank,L,laplace,edge] using hessian_exp_strip A ep (g v) a b
      simp only [T,mask,if_pos mem]
      change _≤ENNReal.ofReal M*(ENNReal.ofReal ‖polyDet P g v‖*ENNReal.ofReal ‖polyDet Q g v‖*ENNReal.ofReal _)
      rw [←ofReal_norm]
      have wp:0≤w (g v):=pairWeight_nonneg (imaginary A) ep (g v) a b
      simp only [coeffForm,G,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg wp,Complex.norm_conj]
      rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),←ENNReal.ofReal_mul mn]
      apply ENNReal.ofReal_le_ofReal
      calc _≤(M*laplace ε (eval (g v) (P 0)).im)*‖polyDet P g v‖*‖polyDet Q g v‖:=by
             exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (bound _ mem) realb wp mn) (norm_nonneg _)) (norm_nonneg _)
           _=_:=by ring
    · simp [coeffForm,G,off _ mem]
  have dom (u):‖frameTrace S π (coeffForm G P Q) u‖ₑ≤ENNReal.ofReal M*frameTrace S π T u:=by
    simpa using trace_enorm_sum (I:=Unit) S π (coeffForm G P Q) (fun _=>T) (ENNReal.ofReal M) (fun g v _=>by simpa using bounds g v) u
  have enorm:‖cycleCoeff S π P Q G‖ₑ≤ENNReal.ofReal M*N:=calc
    _≤∫⁻u,‖frameTrace S π (coeffForm G P Q) u‖ₑ:=enorm_integral_le_lintegral_enorm _
    _≤∫⁻u,ENNReal.ofReal M*frameTrace S π T u:=lintegral_mono dom
    _≤_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];exact mul_le_mul_of_nonneg_left (bd π ε ep) zero_le
  have realb:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top nf) enorm
  simpa only [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal mn] using realb
end EAC.ResultI.Weighted15.Fan
end
