module
public import SKMBlocks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {m n k l : ℕ} {E H : Type} [DecidableEq E] [DecidableEq H]
variable {d q L t : ℝ}

theorem block_rekey {c : Fin m → E} {b : Fin m → H}
    (e : Fin m ≃ Fin m) {f : E → H} (hf : Function.Injective f)
    (p : ∀ i, b (e i) = f (c i))
    {M : E → ℕ → ℝ} {N : H → ℕ → ℝ} (h : ∀ a, M a = N (f a)) :
    blocks c M = blocks b N := by
  have r : used b = (used c).image f := by
    apply Finset.ext
    intro y
    simp only [used,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨e.symm i,rfl⟩,by rw [← p,e.apply_symm_apply]⟩
    rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,p i⟩
  unfold blocks
  rw [r,prod_image hf.injOn]
  refine prod_congr rfl fun a _ => ?_
  have z : copies c a = copies b (f a) := by
    unfold copies
    apply card_bij (fun i _ => e i)
    · intro i hi
      simp [p,(mem_filter.mp hi).2]
    · exact fun _ _ _ _ t => e.injective t
    intro j hj
    refine ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,hf ?_⟩,e.apply_symm_apply _⟩
    rw [← p,e.apply_symm_apply,(mem_filter.mp hj).2]
  rw [z,h]

theorem pin_rekey {c : Fin m → E} {b : Fin m → H}
    (e : Fin m ≃ Fin m) {f : E → H} (hf : Function.Injective f)
    (p : ∀ i, b (e i) = f (c i))
    {M D : E → ℕ → ℝ} {N F : H → ℕ → ℝ}
    (h : ∀ a, M a = N (f a)) (g : ∀ a, D a = F (f a)) (i : Fin m) :
    pinBlock c M D i = pinBlock b N F (e i) := by
  apply block_rekey e hf p
  intro a
  simp [p,h,g,hf.eq_iff]

theorem pin_norm (c : Fin m → E) {M D : E → ℕ → ℝ} (h : ∀ a r, 0 < r → |M a r| ≤ q^r)
    (g : ∀ a r, 0 < r → |D a r| ≤ L*q^(r-1)) (i : Fin m) :
    |pinBlock c M D i| ≤ L*q^(m-1) := by
  have p := copies_pos c (copy_mem c i)
  have w := prod_le_prod₀ (s:=(used c).erase (c i)) (f:=fun a => |M a (copies c a)|)
    (g:=fun a => q^(copies c a)) (fun _ _ => abs_nonneg _)
    (fun a ha => h _ _ (copies_pos c (mem_erase.mp ha).2))
  rw [block_one_out,abs_mul,Finset.abs_prod]
  refine (mul_le_mul w (g _ _ p) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans w)).trans_eq ?_
  rw [prod_pow_eq_pow_sum,mul_left_comm,← pow_add]
  have a := sum_erase_add _ (copies c) (copy_mem c i)
  rw [block_total] at a
  rw [show (∑ a ∈ (used c).erase (c i), copies c a) + (copies c (c i) - 1) = m-1 by omega]

-- REPORTS
end SK
end
end
#check SK.block_rekey
#print axioms SK.block_rekey
#check SK.pin_rekey
#print axioms SK.pin_rekey
#check SK.pin_norm
#print axioms SK.pin_norm
