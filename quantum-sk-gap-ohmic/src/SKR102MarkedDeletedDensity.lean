module

public import SKR102ActualMarkedRetainedLimit

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d : ℕ}
variable {F : (Fin d→Rail (n+1))→ℝ}

def r102MarkedRowZ (Γ β : ℝ) (K : Kern) (J : Sample n) (d : ℕ) (g : Fin n→ℝ) :=
  expoZ (r102MarkedBathSample Γ β K J d) (many (rowAction β g))

def r102MarkedRowDensity (Γ β : ℝ) (K : Kern) (J : Sample n) (g : Fin n→ℝ)
    (z : Fin d→Duo n 1) :=
  Real.exp (many (rowAction β g) z)/r102MarkedRowZ Γ β K J d g

theorem r102_marked_rowZ_cap (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern) (J : Sample n) (d : ℕ) :
    Integrable (r102MarkedRowZ Γ β K J d) (white (Fin n)) ∧
    (∫ g,r102MarkedRowZ Γ β K J d g ∂white (Fin n))≤Real.exp (rowBudget d β) := by
  have := r102_marked_before_probability hg hb K J
  have f : Tame (fun z : Fin d→Duo n 1=>(∑ i,fullLoad β z i^2)/2) := by
    simp only [div_eq_mul_inv]
    exact tame_mul (tame_sum (F:=fun i z=>fullLoad β z i^2)
      (fun i=>tame_sq (many_tame d (row_tame β i)))) (tame_const _)
  have e := exp_swap (μ:=r102MarkedBathSample Γ β K J d) (f:=fun g=>many (rowAction β g))
    (joint_row_action β n d) f (fun z=>by simpa only [one_mul,one_pow] using row_laplace β z 1)
  refine ⟨e.1,e.2.trans_le ?_⟩
  exact (integral_mono (μ:=r102MarkedBathSample Γ β K J d) (tame_int (tame_exp f))
    (integrable_const (Real.exp (rowBudget d β))) (fun z=>Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (full_load_bound hn β z) (by norm_num)))).trans_eq (by simp)

/-- The finite annealed restoration density stays uniformly bounded away
from zero in the original marked deleted product; unlike the upper
bound, the lower bound itself needs no mark contribution. -/
theorem r102_marked_deleted_density (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (J : Sample n) (z : Fin d→Duo n 1) (B : ℝ)
    (hB : ∀ t : History 1,|localMark β K t|≤B) :
    Integrable (fun g=>r102MarkedRowDensity Γ β K J g z) (white (Fin n)) ∧
    (∫ g,r102MarkedRowDensity Γ β K J g z ∂white (Fin n)) ∈
      Set.Icc (Real.exp (-rowBudget d β)) (Real.exp (rowBudget d β)/(Real.exp (-2*B))^d) := by
  let c := (Real.exp (-2*B))^d
  have hc : 0<c := pow_pos (Real.exp_pos _) _
  let A := fun g : Fin n→ℝ=>many (rowAction β g) z
  let Z := r102MarkedRowZ Γ β K J d
  have hZ (g) : c≤Z g := r102_marked_batch_mass_floor hg hb K J g d B hB
  have hp (g) : 0<Z g := hc.trans_le (hZ g)
  obtain ⟨j,e⟩ := joint_row_zero β z
  obtain ⟨u,b⟩ := weight_gaussian hn β z
  obtain ⟨p,a⟩ := r102_marked_rowZ_cap hg hb hn K J d
  have w (g) : Real.exp (A g)/Z g≤Real.exp (A g)/c :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hc (hZ g)
  have t : Integrable (fun g=>Real.exp (A g)/Z g) (white (Fin n)) :=
    (u.div_const c).mono' (u.aemeasurable.div p.aemeasurable).aestronglyMeasurable
      (.of_forall fun g=>(Real.norm_eq_abs _).trans_le
        ((abs_of_pos (div_pos (Real.exp_pos _) (hp g))).trans_le (w g)))
  refine ⟨t,?_,?_⟩
  · have s := (integrable_const (μ:=white (Fin n)) (2:ℝ)).add j
    have y := p.div_const (Real.exp (rowBudget d β))
    change Real.exp (-rowBudget d β) ≤ ∫ g,Real.exp (A g)/Z g ∂white (Fin n)
    refine le_trans ?_ (integral_mono ((s.sub y).const_mul _) t
      (fun g=>normalization_lower _ _ _ (hp g)))
    simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul]
    rw [integral_sub (f:=fun x=>2+many (rowAction β x) z) s y,integral_add (integrable_const _) j,
      integral_const,probReal_univ,one_smul,e,integral_div]
    have l := (div_le_one (Real.exp_pos (rowBudget d β))).mpr a
    exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  · change (∫ g,Real.exp (A g)/Z g ∂white (Fin n)) ≤ Real.exp (rowBudget d β)/c
    exact (integral_mono t (u.div_const c) w).trans
      (by rw [integral_div];exact div_le_div_of_nonneg_right b hc.le)

#print axioms SK.r102_marked_rowZ_cap
#print axioms SK.r102_marked_deleted_density
end SK
