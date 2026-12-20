module
public import SKLeftResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem bond_mgf (n : ℕ) (x : Cube n) {u : ℝ} (hu : |u| = 1) :
    (∫ J, Real.exp (-u * potential J x) ∂bondLaw n) =
      Real.exp (Fintype.card (Pair n) * (1/(n:ℝ))/2) := by
  let a := fun p : Pair n => u / Real.sqrt n * bond x p.val
  have r (J : Bonds n) : -u * potential J x = ∑ p, a p * J p := by
    rw [potential,← mul_assoc,mul_sum]
    exact sum_congr rfl (fun p _ => by unfold a;ring)
  have h (p : Pair n) : (∫ z : ℝ, Real.exp (a p*z) ∂gaussianReal 0 1) =
      Real.exp ((1/(n:ℝ))/2) := by
    have s : a p ^ 2 = 1/(n:ℝ) := by
      have e : bond x p.val ^ 2 = 1 := by simp only [bond,SK.s];split_ifs <;> norm_num
      unfold a
      rw [mul_pow,div_pow,e,← sq_abs u,hu,Real.sq_sqrt (Nat.cast_nonneg _),one_pow,mul_one]
    simpa [mgf,s] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a p)
  simp_rw [r,Real.exp_sum]
  rw [bondLaw,integral_fintype_prod_eq_prod (fun p (z : ℝ) => Real.exp (a p*z))]
  simp_rw [h]
  rw [prod_const,Finset.card_univ,← Real.exp_nat_mul,mul_div_assoc]

theorem bond_energy_tail (hn : 0 < n) (x : Cube n) {u : ℝ} (hu : |u|=1) :
    (bondLaw n).real {J | 3*n ≤ -u*potential J x} ≤ Real.exp (-(2*n)) := by
  have w := bond_mgf n x hu
  have i : Integrable (fun J => Real.exp (-u*potential J x)) (bondLaw n) := by
    by_contra v
    exact (Real.exp_pos _).ne' (w.symm.trans (integral_undef v))
  have r := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) i (Real.exp (3*n))
  simp only [Real.exp_le_exp] at r
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (3*n)),← Real.exp_add]
  refine r.trans (w.trans_le (Real.exp_le_exp.mpr ?_))
  have q : (Fintype.card (Pair n) : ℝ) ≤ (n:ℝ)*n := by
    exact_mod_cast (show Fintype.card (Pair n) ≤ n*n by
      simpa only [Bond,Fintype.card_prod,Fintype.card_fin] using
        Fintype.card_le_of_injective (fun p : Pair n => p.val) Subtype.val_injective)
  field_simp
  nlinarith

theorem bond_out_le (hn : 0 < n) :
    (bondLaw n).real (padBonds ⁻¹' energyOut n) ≤ 2*Real.exp (-(n:ℝ)) := by
  let F := fun x : Cube n => {g : Bonds n | 3*n ≤ -(1:ℝ)*potential g x} ∪
    {g | 3*n ≤ -(-1:ℝ)*potential g x}
  have b : padBonds ⁻¹' energyOut n ⊆ ⋃ x, F x := by
    rintro g ⟨x,h⟩
    rw [pad_energy] at h
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    simp only [F,Set.mem_union,Set.mem_ofPred_eq,neg_neg,one_mul,neg_mul]
    rw [abs_eq_max_neg,lt_max_iff] at h
    exact h.symm.imp le_of_lt le_of_lt
  refine (measureReal_mono b (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun x _ =>
      (measureReal_union_le _ _).trans (add_le_add (bond_energy_tail hn x (u:=1) (by norm_num))
        (bond_energy_tail hn x (u:=-1) (by norm_num))))).trans ?_))
  rw [sum_const,Finset.card_univ,nsmul_eq_mul,← two_mul,mul_left_comm]
  have a : (Fintype.card (Cube n):ℝ) ≤ Real.exp n := by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_eq ?_)
    (by norm_num)
  rw [← Real.exp_add,show (n:ℝ) + -(2*n) = -n by ring]

-- REPORTS
end SK
end
end
#check SK.bond_mgf
#print axioms SK.bond_mgf
#check SK.bond_energy_tail
#print axioms SK.bond_energy_tail
#check SK.bond_out_le
#print axioms SK.bond_out_le
