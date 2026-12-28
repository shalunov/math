import IU1077LiftNormalizer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {D : Type} [Group D]
theorem short_residue {q n : ℕ} (hq : 0 < q) (hn0 : 0 < n) {x y : D} (ox : orderOf x = n)
    (h : y ∈ zpowers x) :
    ∃ i j a b : ℕ, i ≠ j ∧ i ≤ q ∧ j ≤ q ∧ a ≤ n/q ∧ b ≤ n/q ∧
      y^i*(y^j)⁻¹ = x^a*(x^b)⁻¹ := by
  have fn : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,hn0,by rw [← ox,pow_orderOf_eq_one]⟩
  let k := n/q + 1
  have hn : n < k*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have ex (i : Fin (q+1)) : ∃ t : ℕ, t < n ∧ x^t = y^i.val := by
    obtain ⟨r,hr⟩ := fn.mem_powers_iff_mem_zpowers.mpr (pow_mem h i.val)
    exact ⟨r % orderOf x,ox ▸ Nat.mod_lt _ fn.orderOf_pos,(pow_mod_orderOf ..).trans hr⟩
  choose r hr er using ex
  let t (i : Fin (q+1)) : Fin q := ⟨r i/k,(Nat.div_lt_iff_lt_mul (show 0 < k from Nat.succ_pos _)).mpr
    (by rw [Nat.mul_comm]; exact (hr i).trans hn)⟩
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by simp)
  have e : r i / k = r j / k := congrArg Fin.val he
  refine ⟨i.val,j.val,r i%k,r j%k,mt Fin.ext ne,by omega,by omega,
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),?_⟩
  have l (v : Fin (q+1)) : y^v.val = x^(r v % k) * x^(k*(r v / k)) := by
    rw [← pow_add,Nat.mod_add_div,er]
  rw [l i,l j,e,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

end
end IU1077.Alphabet
