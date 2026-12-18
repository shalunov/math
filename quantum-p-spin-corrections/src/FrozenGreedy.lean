module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Paper3.FrozenUpper

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (w : I → ℝ) (v : I → E)

def centroid : E := ∑ i, w i • v i

theorem greedy_cost (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (C : ℝ) (hc : ∀ i, ‖v i‖^2 ≤ C) (e : E) :
    ∃ i, 0 < w i ∧ ‖e + (v i - centroid w v)‖^2 ≤ ‖e‖^2+C := by
  let m := centroid w v
  have hzero : ∑ i, w i • (v i - m) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← sum_smul,hs,one_smul]
    change m - m = 0
    exact sub_self _
  have hcross : ∑ i, w i * (inner ℝ e (v i - m)) = 0 := by
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum,hzero,inner_zero_right]
  have hvar : ∑ i, w i * ‖v i - m‖^2 = ∑ i, w i * ‖v i‖^2 - ‖m‖^2 := by
    simp_rw [norm_sub_sq_real, mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hs,
      one_mul,show ∀ i, w i * (2 * (inner ℝ (v i) m)) = 2 * (w i * (inner ℝ (v i) m)) from fun _ => by ring,
      ← mul_sum, ← real_inner_smul_left, ← sum_inner]
    change (∑ i,w i * ‖v i‖^2) - 2*(inner ℝ m m) + ‖m‖^2 = _
    rw [real_inner_self_eq_norm_sq]
    ring
  have hbd : ∑ i, w i * ‖v i‖^2 ≤ C := by
    calc _ ≤ ∑ i, w i*C := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i))
      _ = _ := by rw [← sum_mul,hs,one_mul]
  have hmean : (∑ i, w i * ‖e+(v i-m)‖^2) ≤ ‖e‖^2+C := by
    simp_rw [norm_add_sq_real e,mul_add,sum_add_distrib,
      show ∀ i, w i*(2*(inner ℝ e (v i-m)))=2*(w i*(inner ℝ e (v i-m))) from fun _ => by ring]
    rw [← sum_mul,hs,one_mul,← mul_sum,hcross,hvar]
    linarith [sq_nonneg ‖m‖]
  by_contra! hbad
  have hex : ∃ i, 0 < w i := by
    by_contra! hno
    have hz : ∀ i, w i=0 := fun i => le_antisymm (hno i) (hw i)
    simp [hz] at hs
  obtain ⟨i, hi⟩ := hex
  have hstrict : ∑ i, w i*(‖e‖^2+C) < ∑ i, w i*‖e+(v i-m)‖^2 := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : 0 < w j
      · exact mul_le_mul_of_nonneg_left (hbad j hj).le (hw j)
      · have hh : w j = 0 := le_antisymm (le_of_not_gt hj) (hw j)
        simp [hh]
    · exact ⟨i,mem_univ i,mul_lt_mul_of_pos_left (hbad i hi) hi⟩
  rw [← sum_mul,hs,one_mul] at hstrict
  exact (not_lt_of_ge hmean) hstrict

theorem greedy_discretize (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (C : ℝ) (hc : ∀ i, ‖v i‖^2 ≤ C) (k : ℕ) :
    ∃ u : Fin k → I, (∀ j, 0 < w (u j)) ∧
      ‖(∑ j, v (u j)) - (k:ℝ) • centroid w v‖^2 ≤ k*C := by
  induction k with
  | zero =>
    exact ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,by simp⟩
  | succ k ih =>
    obtain ⟨u,hus,hu⟩ := ih
    let m := centroid w v
    let e := (∑ j, v (u j)) - (k:ℝ) • m
    obtain ⟨i,his,hi⟩ := greedy_cost w v hw hs C hc e
    refine ⟨Fin.snoc (α:=fun _ => I) u i,?_,?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using his
      · simpa using hus j
    · have he : (∑ j, v ((Fin.snoc (α:=fun _ => I) u i) j)) - ((k+1:ℕ):ℝ) • m =
        e + (v i - m) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc,Fin.snoc_last,Nat.cast_succ,add_smul,one_smul,e]
        abel
      rw [he, Nat.cast_succ, add_mul,one_mul]
      exact hi.trans (add_le_add hu le_rfl)

theorem mean_discretize (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (C : ℝ) (hc : ∀ i, ‖v i‖^2 ≤ C) {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → I, (∀ j, 0 < w (u j)) ∧
      ‖(k:ℝ)⁻¹ • (∑ j, v (u j)) - centroid w v‖^2 ≤ C/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨u,hus,hu⟩ := greedy_discretize w v hw hs C hc k
  refine ⟨u,hus,?_⟩
  rw [show (k:ℝ)⁻¹ • (∑ j, v (u j)) - centroid w v =
      (k:ℝ)⁻¹ • ((∑ j, v (u j)) - (k:ℝ)•centroid w v) by
        rw [smul_sub,smul_smul,inv_mul_cancel₀ hk'.ne',one_smul],
    norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk'),mul_pow]
  calc _ ≤ ((k:ℝ)⁻¹)^2*(k*C) := mul_le_mul_of_nonneg_left hu (by positivity)
       _ = C/k := by field_simp [hk'.ne'] <;> ring

/-- Frozen feature and energy can be approximated by the same sampled k-tuple.
    The proof is a weighted greedy sum-of-squares argument, instead of a concentration axiom. -/
theorem joint_discretize (w : I → ℝ) (v : I → E) (energy : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) {A : ℝ} (hA : 0 < A) (henergy : ∀ i, |energy i| ≤ A)
    {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → I, (∀ j, 0 < w (u j)) ∧
      ‖(k:ℝ)⁻¹ • (∑ j, v (u j)) - centroid w v‖ ≤ 2/Real.sqrt k ∧
      |(k:ℝ)⁻¹ * (∑ j, energy (u j)) - ∑ i, w i * energy i| ≤ 2*A/Real.sqrt k := by
  let v' (i : I) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (v i,energy i/A)
  have hb (i : I) : ‖v' i‖^2 ≤ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖v i‖^2 + ‖energy i/A‖^2 ≤ 2
    have he : ‖energy i/A‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hA, div_le_one hA]
      exact henergy i
    nlinarith [norm_nonneg (v i),norm_nonneg (energy i/A),hv i,he]
  obtain ⟨u,hus,hu⟩ := mean_discretize w v' hw hs 2 hb hk
  let d : WithLp 2 (E × ℝ) := (k:ℝ)⁻¹ • (∑ j, v' (u j)) - centroid w v'
  change ‖d‖^2 ≤ 2/k at hu
  rw [WithLp.prod_norm_sq_eq_of_L2] at hu
  have hfst : d.fst = (k:ℝ)⁻¹ • (∑ j, v (u j)) - centroid w v := by
    change WithLp.fstₗ (𝕜:=ℝ) 2 E ℝ d = _
    simp only [d,centroid,map_sub,map_smul,map_sum,WithLp.fstₗ_apply,v',WithLp.toLp_fst]
  have hsnd : d.snd = ((k:ℝ)⁻¹ * (∑ j, energy (u j)) - ∑ i, w i * energy i)/A := by
    change WithLp.sndₗ (𝕜:=ℝ) 2 E ℝ d = _
    simp only [d,centroid,map_sub,map_smul,map_sum,WithLp.sndₗ_apply,v',WithLp.toLp_snd,
      smul_eq_mul]
    rw [← Finset.sum_div]
    have he : (∑ x, w x * (energy x / A)) = (∑ x, w x * energy x)/A := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    rw [he]
    ring
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr := Real.sqrt_pos.mpr hk'
  have hscale : 2/(k:ℝ) ≤ (2/Real.sqrt k)^2 := by
    rw [div_pow,Real.sq_sqrt hk'.le]
    apply div_le_div_of_nonneg_right (by norm_num) hk'.le
  refine ⟨u,hus,?_⟩
  have hd1 : ‖d.fst‖ ≤ 2/Real.sqrt k :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [sq_nonneg ‖d.snd‖])
  have hd2 : ‖d.snd‖ ≤ 2/Real.sqrt k :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [sq_nonneg ‖d.fst‖])
  rw [hfst] at hd1
  rw [hsnd,Real.norm_eq_abs,abs_div,abs_of_pos hA,div_le_iff₀ hA] at hd2
  refine ⟨hd1,hd2.trans_eq ?_⟩
  ring

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.mean_discretize
#print axioms Paper3.FrozenUpper.joint_discretize
