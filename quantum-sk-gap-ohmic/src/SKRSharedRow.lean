module
public import SKRBatch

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
set_option maxHeartbeats 200000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

variable {F : (Fin m → Rail (n+1)) → ℝ}

theorem successor_cap (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (J : Sample n) (g : Fin n → ℝ) :
    |jointSuccessor Γ β J g F| ≤ 1 := by
  let x := insertBonds (J,g)
  have := gibbs_probability (energy (insertBonds (J,g))) hg hb.le
  have e := replica_successor hg hb hn x u
  simp only [x,bath_insert,fresh_insert] at e
  rw [← e]
  have a := pair_tame (r:=readMany m (rail β)) (show Tame F from ⟨u,1,v⟩) (read_many_meas _ (rail_m _))
  exact (abs_integral_le_integral_abs ..).trans ((integral_mono (tame_int a).abs
    (integrable_const 1) (fun p => v _)).trans_eq (by simp))

def trialReading (Γ β : ℝ) (J : Sample n) (F : (Fin m → Rail (n+1)) → ℝ) (l : ℕ) :=
  ∫ z, ∫ g, physicalBatch β g F z ∂white (Fin n) ∂iidPaths (bathSample Γ β J m) l

def exactReading (Γ β : ℝ) (J : Sample n) (F : (Fin m → Rail (n+1)) → ℝ) :=
  ∫ g, jointSuccessor Γ β J g F ∂white (Fin n)

theorem joint_successor_tame (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    Tame (fun z : Sample n × (Fin n → ℝ) => jointSuccessor Γ β z.1 z.2 F) :=
  ⟨successor_measurable hg hb hn u,1,fun z => successor_cap hg hb hn u v z.1 z.2⟩

theorem batch_mse [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (J : Sample n) :
    let μ := (white (Fin n)).prod (iidPaths (bathSample Γ β J m) l)
    let err := fun z : (Fin n → ℝ) × BathDraw n m l =>
      physicalBatch β z.1 F z.2 - jointSuccessor Γ β J z.1 F
    Tame err ∧ (∫ z, err z ^ 2 ∂μ) ≤ 4 * Real.exp (2*(m:ℝ)^2*β^2) / l := by
  intro μ err
  have := pair_before_prob hg hb J
  have k : Tame (fun z : (Fin n → ℝ) × BathDraw n m l => physicalBatch β z.1 F z.2) :=
    ⟨batch_meas β l u,1,fun z => batch_cap β z.1 u v z.2⟩
  have t₀ := tame_row (joint_successor_tame hg hb hn u v) J
  have h : Tame err := tame_sub k (pair_tame (r:=@Prod.fst (Fin n → ℝ) (BathDraw n m l)) t₀ measurable_fst)
  have t := tame_sq h
  have i := tame_avg t (iidPaths (bathSample Γ β J m) l)
  obtain ⟨a,b⟩ := row_second_bound hg hb hn J m
  refine ⟨h,?_⟩
  rw [integral_prod _ (tame_int t)]
  refine (integral_mono (tame_int i) ((a.const_mul 4).div_const (l:ℝ))
    (fun g => batch_variance hg hb J g u v)).trans ?_
  rw [integral_div,integral_const_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) (Nat.cast_nonneg _)

theorem batch_error [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) (J : Sample n) :
    (trialReading Γ β J F l - exactReading Γ β J F)^2 ≤
      4 * Real.exp (2*(m:ℝ)^2*β^2) / l := by
  have := pair_before_prob hg hb J
  obtain ⟨d,e⟩ := batch_mse (l:=l) hg hb hn u v J
  have a := (sq_integral_le d _).trans e
  have t := tame_row (joint_successor_tame hg hb hn u v) J
  have k : Tame (fun z : (Fin n → ℝ) × BathDraw n m l => physicalBatch β z.1 F z.2) :=
    ⟨batch_meas β l u,1,fun z => batch_cap β z.1 u v z.2⟩
  rw [integral_sub (tame_int k) (tame_int (pair_tame (r:=@Prod.fst (Fin n → ℝ) (BathDraw n m l)) t measurable_fst)),
    integral_prod_symm _ (tame_int k),integral_fun_fst (fun g => jointSuccessor Γ β J g F),probReal_univ,one_smul] at a
  exact a

-- REPORTS
end SK
end
end
#check SK.successor_cap
#print axioms SK.successor_cap
#check SK.joint_successor_tame
#print axioms SK.joint_successor_tame
#check SK.batch_mse
#print axioms SK.batch_mse
#check SK.batch_error
#print axioms SK.batch_error
