module

public import Paper3.Uniform
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def dist (x y : Spin n) := #{i | x i ≠ y i}
def mass (x : Spin n) (u : ℝ) (y : Spin n) := ∏ i, if x i ≠ y i then u else 1-u

theorem dist_le (x y : Spin n) : dist x y ≤ n := by
  simpa [dist] using card_filter_le univ (fun i => x i ≠ y i)

theorem freq (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast hk)⟩

theorem agreement (hn : 0 < n) (x y : Spin n) : (1-overlap x y)/2 = (dist x y:ℝ)/n := by
  have e (i : Fin n) : spin x i * spin y i = 1-2*(if x i ≠ y i then 1 else 0 : ℝ) := by
    unfold spin
    cases x i <;> cases y i <;> norm_num
  simp only [overlap,e,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,dist]
  field_simp
  ring

theorem admissible (hn : 0 < n) (x y : Spin n) : |overlap x y| ∈ Set.Icc (0:ℝ) 1 := by
  have hh := freq hn (dist_le x y)
  rw [← agreement hn] at hh
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hh.2],by linarith [hh.1]⟩⟩

theorem mass_nn (x y : Spin n) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 ≤ mass x u y := by
  apply prod_nonneg
  intro i _
  split
  · exact hu.1
  exact sub_nonneg.mpr hu.2

theorem normalized (x : Spin n) (u : ℝ) : ∑ y, mass x u y = 1 := by
  have e (i : Fin n) : (∑ b : Bool, if x i ≠ b then u else 1-u) = 1 := by
    rw [Fintype.sum_bool]
    cases x i <;> simp
  have hh := Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun i b => if x i ≠ b then u else 1-u)
  simpa only [e,prod_const_one,mass,Spin] using hh.symm

theorem at_freq {k : ℕ} {v : ℝ} (hv : 0 ≤ v) (he : n*v = (k:ℝ)) :
    v^k = Real.exp (n*v*Real.log v) := by
  rw [he,Real.exp_nat_mul]
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv,mul_zero] at he
    have hk : k=0 := by exact_mod_cast he.symm
    rw [hk,pow_zero,pow_zero]
  rw [Real.exp_log hv]

theorem likelihood (hn : 0 < n) (x y : Spin n) :
    mass x ((dist x y:ℝ)/n) y = Real.exp (-(n*h ((dist x y:ℝ)/n))) := by
  let u := (dist x y:ℝ)/n
  have hu := freq hn (dist_le x y)
  have hu₁ : n*u=(dist x y:ℝ) := mul_div_cancel₀ _ (by positivity)
  have hc := card_filter_add_card_filter_not (s:=univ) (fun i => x i ≠ y i)
  rw [card_univ,Fintype.card_fin] at hc
  have hu₂ : n*(1-u) = ((#{i | ¬ (x i ≠ y i)}) : ℝ) := by
    have hh : (dist x y:ℝ)+((#{i | ¬ (x i ≠ y i)}) : ℝ) = n := by exact_mod_cast hc
    linarith
  change (∏ i, if x i ≠ y i then u else 1-u) = Real.exp (-(n*h u))
  change u ∈ Set.Icc (0:ℝ) 1 at hu
  unfold dist at hu₁
  rw [prod_ite,prod_const,prod_const,at_freq hu.1 hu₁,at_freq (sub_nonneg.mpr hu.2) hu₂,
    ← Real.exp_add]
  unfold h u
  congr 1
  ring
end Paper3.High
