module
public import SKContactFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def ampPress (n : ℕ) (Γ β l : ℝ) := quenched n Γ β l 0 0
def coupledLaw (Γ β l : ℝ) (g : Sample n) := gibbsLoops (energy (l • g)) Γ β
def sameSiteSq (Γ β l : ℝ) (g : Sample n) :=
  ∫ p, ‖Qblock β p‖^2 ∂coupledLaw Γ β l g
def crossSiteSq (Γ β l : ℝ) (g : Sample n) :=
  ∫ p, ∫ q, ‖Rblock β p q‖^2 ∂coupledLaw Γ β l g ∂coupledLaw Γ β l g

def sameMoment (Γ β l : ℝ) (n : ℕ) := ∫ g, sameSiteSq Γ β l g ∂disorder n
def pairMoment (Γ β l : ℝ) (n : ℕ) := ∫ g, crossSiteSq Γ β l g ∂disorder n

theorem one_sameMoment (Γ β : ℝ) (n : ℕ) : sameMoment Γ β 1 n = diagonalMoment Γ β n := by
  simp only [sameMoment,sameSiteSq,coupledLaw,one_smul,diagonalMoment]

theorem coupled_prob (hg : 0 ≤ Γ) (hb : 0 < β) (l : ℝ) (g : Sample n) :
    IsProbabilityMeasure (coupledLaw Γ β l g) := gibbs_probability _ hg hb.le

theorem amp_score (β l : ℝ) (g : Sample n) :
    gScore 0 (siteLoad β) (fun _ => l) 0 g = Gaction β (l • g) := by
  funext p
  simp only [gScore,siteLoad,Gaction,linear,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    zero_mul,add_zero,zero_add]
  exact sum_congr rfl fun _ _ => mul_comm .. 

theorem amp_action (β l : ℝ) (g : Sample n) (p : History n) :
    Gaction β (l • g) p = l * Gaction β g p := by
  simp only [Gaction,linear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem amp_formula (n : ℕ) (Γ β l : ℝ) :
    ampPress n Γ β l = gValue (freeLoops n Γ β) 0 (siteLoad β) (fun _ => l) 0 / n := by
  simp only [ampPress,quenched,samplePressure,gValue,gLog,amp_score,expoZ,amp_action,
    volumeZ,pathWeight,markTerm,inner_zero_left,zero_mul,add_zero,mul_zero,integral_div]
  rfl

theorem coupled_mean (hg : 0 ≤ Γ) (hb : 0 < β) (l : ℝ) (g : Sample n) (f : History n → ℝ) :
    gAvg (freeLoops n Γ β) 0 (siteLoad β) (fun _ => l) 0 f g =
      ∫ p, f p ∂coupledLaw Γ β l g := by
  rw [gAvg,expoE,amp_score]
  have a := div_pos (partition_pos (basis (energy (l • g)) Γ) β)
    (partition_pos (basis (0 : Cube n → ℝ) Γ) β)
  have e := congrArg (fun m => ∫ p, f p ∂m) (physical_tilt hg hb (l • g))
  rw [integral_withDensity_eq_integral_toReal_smul (expG_meas β _)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_smul_measure,
    ENNReal.toReal_ofReal a.le,smul_eq_mul] at e
  have p := a.ne'
  rw [free_partition,← marked_zero hg hb] at e p
  have z : expoZ (freeLoops n Γ β) (Gaction β (l • g)) = markedZ Γ β 0 (l • g) := by
    simp [expoZ,markedZ,volumeZ,pathWeight,markTerm]
  rw [z,div_eq_iff p,mul_comm]
  simpa only [expG,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,coupledLaw] using e

theorem pair_nonnegative (Γ β l : ℝ) (n : ℕ) : 0 ≤ pairMoment Γ β l n :=
  integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

-- REPORTS
end SK
end
end
#check SK.one_sameMoment
#print axioms SK.one_sameMoment
#check SK.coupled_prob
#print axioms SK.coupled_prob
#check SK.amp_score
#print axioms SK.amp_score
#check SK.amp_action
#print axioms SK.amp_action
#check SK.amp_formula
#print axioms SK.amp_formula
#check SK.coupled_mean
#print axioms SK.coupled_mean
#check SK.pair_nonnegative
#print axioms SK.pair_nonnegative
