module
public import SKRSuccessor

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

def bathBonds (g : Sample (n+1)) : Sample n := fun p => g (Fin.castAdd 1 p.1,Fin.castAdd 1 p.2)
def lastSpin (n : ℕ) := Fin.natAdd n (0 : Fin 1)

def freshRow (g : Sample (n+1)) (a : Fin n) :=
  (g (Fin.castAdd 1 a,lastSpin n) + g (lastSpin n,Fin.castAdd 1 a))/Real.sqrt 2

def selfBond (β : ℝ) (g : Sample (n+1)) :=
  β / Real.sqrt (2*((n:ℝ)+1)) * g (lastSpin n,lastSpin n)

theorem bath_scale (β : ℝ) (hn : 0 < n) :
    β / Real.sqrt (2*((n:ℝ)+1)) = cavityAmp n * (β / Real.sqrt (2*(n:ℝ))) := by
  rw [cavityAmp,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem retain_load (hb : 0 < β) (hn : 0 < n) (z : Duo n 1) (a b : Fin n) :
    together β z (Fin.castAdd 1 a,Fin.castAdd 1 b) =
      cavityAmp n * clockCoeff β z.1 (a,b) := by
  rw [clockCoeff,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [mem_unit_clock] with t ht
  rw [leg,unrollRail_stitch hb.le z ht]
  simp only [fieldCoeff,bond,s,Nat.cast_add,Nat.cast_one,
    show ∀ (x : Cube n) (y : Cube 1),tensorSite n 1 (x,y) = Fin.append x y
    from fun _ _ => rfl,Fin.append_left,bath_scale β hn,mul_assoc]

theorem cross_load (hb : 0 < β) (z : Duo n 1) (a : Fin n) :
    together β z (Fin.castAdd 1 a,lastSpin n) = rowLoad β a z / Real.sqrt 2 := by
  rw [rowLoad,div_eq_mul_inv,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [mem_unit_clock] with t ht
  rw [unrollRail_stitch hb.le z ht]
  simp only [rowPoint,spin,fieldCoeff,bond,s,Nat.cast_add,Nat.cast_one,lastSpin,
    show ∀ (x : Cube n) (y : Cube 1),tensorSite n 1 (x,y) = Fin.append x y
    from fun _ _ => rfl,Fin.append_left,Fin.append_right,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem cross_load_symm (β : ℝ) (z : Duo n 1) (a b : Fin (n+1)) :
    together β z (a,b) = together β z (b,a) := by
  apply integral_congr_ae
  filter_upwards with t
  simp only [fieldCoeff,bond,mul_comm]

theorem self_load (β : ℝ) (z : Duo n 1) (a : Fin (n+1)) :
    together β z (a,a) = β / Real.sqrt (2*((n:ℝ)+1)) := by
  unfold together rails coeff
  have v (t : ℝ) : fieldCoeff β (unrollRail (stitch β z) t) (a,a) = β / Real.sqrt (2*((n:ℝ)+1)) := by
    simp only [fieldCoeff,bond,s,Nat.cast_add,Nat.cast_one]
    split <;> ring
  simp [v]

-- REPORTS
end SK
end
end
#check SK.bath_scale
#print axioms SK.bath_scale
#check SK.retain_load
#print axioms SK.retain_load
#check SK.cross_load
#print axioms SK.cross_load
#check SK.cross_load_symm
#print axioms SK.cross_load_symm
#check SK.self_load
#print axioms SK.self_load
