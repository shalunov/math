module
public import SKRDelete

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def bathAction (β : ℝ) (J : Sample n) (p : History n) :=
  cavityAmp n * Gaction β J p

def rowAction (β : ℝ) (g : Fin n → ℝ) (z : Duo n 1) :=
  ∑ i, g i * rowLoad β i z

theorem bath_action_tame (β : ℝ) (J : Sample n) : Tame (bathAction β J) :=
  tame_mul (tame_const _) (tame_sum (F:=fun i p => clockCoeff β p i * J i)
    (fun i => tame_mul (site_tame β i) (tame_const _)))

theorem row_action_tame (β : ℝ) (g : Fin n → ℝ) : Tame (rowAction β g) :=
  tame_sum (F:=fun i p => g i * rowLoad β i p) fun i => tame_mul (tame_const _) (row_tame β i)

theorem score_exact (hb : 0 < β) (hn : 0 < n) (g : Sample (n+1)) (z : Duo n 1) :
    linear (together β z) g =
      selfBond β g + bathAction β (bathBonds g) z.1 + rowAction β (freshRow g) z := by
  have e (a : Fin n) :
      together β z (Fin.natAdd n (0 : Fin 1),Fin.castAdd 1 a) = rowLoad β a z / Real.sqrt 2 :=
    (cross_load_symm ..).trans (cross_load hb z a)
  rw [linear,Fintype.sum_prod_type,Fin.sum_univ_add]
  simp only [Fin.sum_univ_add,Fintype.sum_unique,Fin.default_eq_zero,retain_load hb hn,e,self_load]
  have f (a : Fin n) :
      together β z (Fin.castAdd 1 a,Fin.natAdd n (0 : Fin 1)) = rowLoad β a z / Real.sqrt 2 :=
    cross_load hb z a
  simp only [f,Finset.sum_add_distrib,selfBond,bathAction,Gaction,linear,bathBonds,
    rowAction,freshRow,lastSpin,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [add_div,add_mul,Finset.sum_add_distrib,mul_assoc]
  simp only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  ring

-- REPORTS
end SK
end
end
#check SK.bath_action_tame
#print axioms SK.bath_action_tame
#check SK.row_action_tame
#print axioms SK.row_action_tame
#check SK.score_exact
#print axioms SK.score_exact
