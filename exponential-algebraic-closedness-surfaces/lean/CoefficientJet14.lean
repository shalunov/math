module
public import BandJet14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo

/-- Rectangular jets of a uniformly weighted finite linear combination.
    Only the *output* must remain in the unit interval: the real coefficients
    can be arbitrarily signed, and may exceed one. -/
theorem real_sum_jet {I : Type} [Fintype I] {p r B M : ℕ}
    (c : I → ℝ) {f : I → Space p → ℝ} (hc : ∀ i, |c i| ≤ M)
    (hf : ∀ i, JetBound r B (f i))
    (hv : ∀ u, cube u → |∑ i, c i * f i u| ≤ 1) :
    JetBound r (Fintype.card I * (M*B)) (fun u => ∑ i, c i * f i u) := by
  choose _ D hd eD bd using hf
  let H : Data p := fun a u => ∑ i, c i * D i a u
  refine ⟨hv,H,?_,?_,?_⟩
  · intro a ha x y hx hy t ht
    have hs := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hd j a ha x y hx hy t ht).const_mul (c j))
    convert hs using 1
    simp only [H,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intros
    ring
  · funext u
    simp only [H,eD]
  intro a ha u hu
  unfold H
  push_cast
  apply sum_abs
  intro i
  rw [abs_mul]
  exact mul_le_mul (hc i) (bd i a ha u hu) (abs_nonneg _) (Nat.cast_nonneg _)

private theorem fall_estimate {d k : ℕ} (hk : k ≤ d) (m : ℕ) :
    |fall k m| ≤ (↑(d+1):ℝ)^m := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    rw [fall,abs_mul,Nat.abs_cast,pow_succ]
    exact mul_le_mul ih (by exact_mod_cast (Nat.sub_le _ _).trans (Nat.le_succ_of_le hk))
      (by positivity) (by positivity)

private theorem coord_power_jet {d k r : ℕ} (hk : k ≤ d) :
    JetBound r ((d+1)^r) (fun u : Space 1 => u 0 ^ k) := by
  let D : Data 1 := fun a u => fall k (a 0) * u 0 ^ (k - a 0)
  refine ⟨?_,D,?_,?_,?_⟩
  · intro u hu
    rw [abs_pow,abs_of_pos (hu 0).1]
    exact pow_le_one₀ (hu 0).1.le (hu 0).2.le
  · intro a ha x y hx hy t ht
    have H : HasDerivAt (fun s => mix x y s 0) (y 0-x 0) t := by
      simpa only [mix,one_mul] using (((hasDerivAt_id' t).mul_const (y 0-x 0)).const_add (x 0))
    have J := ((hasDerivAt_pow (k-a 0) (mix x y t 0)).comp t H).const_mul (fall k (a 0))
    simp [D,Fin.sum_univ_one,bump,fall]
    simp only [Function.comp_apply] at J
    convert J using 1
    rw [Nat.sub_sub]
    ring
  · funext u
    simp [D,fall]
  intro a ha u hu
  unfold D
  rw [abs_mul,abs_pow,abs_of_pos (hu 0).1,Nat.cast_pow]
  have H := pow_le_one₀ (hu 0).1.le (hu 0).2.le (n := k-a 0)
  have T := mul_le_mul (fall_estimate hk (a 0)) H (pow_nonneg (hu 0).1.le _) (by positivity)
  apply (T.trans_eq (mul_one _)).trans
  exact pow_le_pow_right₀ (by norm_cast; omega) (ha 0)

/-- Exact derivative bound for varying real coefficient arrays on a fixed
    bidegree box. No coefficient sign, smoothness, or derivative hypotheses. -/
theorem jet_of_coeff_bound (d r B : ℕ) :
    ∃ C : ℕ, ∀ c : Fin d → Fin d → ℝ, (∀ i j, |c i j| ≤ B) →
      (∀ u : Space 2, cube u → |∑ i, ∑ j, c i j * u 0 ^ i.val * u 1 ^ j.val| ≤ 1) →
      JetBound r C (fun u : Space 2 => ∑ i, ∑ j, c i j * u 0 ^ i.val * u 1 ^ j.val) := by
  let I := Fin d × Fin d
  let T := (d+1)^r
  refine ⟨Fintype.card I * (B*(T*T)),?_⟩
  intro c hc hv
  let f := fun (i : I) (u : Space 2) => u 0 ^ i.1.val * u 1 ^ i.2.val
  have hf (i : I) : JetBound r (T*T) (f i) :=
    tensor_jet (coord_power_jet (d := d) i.1.isLt.le) (coord_power_jet (d := d) i.2.isLt.le)
  have e (u : Space 2) : (∑ i : I, c i.1 i.2 * f i u) =
      ∑ i, ∑ j, c i j * u 0 ^ i.val * u 1 ^ j.val := by
    rw [Fintype.sum_prod_type]
    simp only [f,mul_assoc]
  simpa only [e] using real_sum_jet (fun i : I => c i.1 i.2) (fun i => hc _ _) hf
    (fun u hu => (e u).symm ▸ hv u hu)

end EAC.ResultI.Count.HP.Geo
end
