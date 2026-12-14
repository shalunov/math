module

public import Lovasz

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma telescope (g : ℤ → ℝ) (a b : ℤ) (h : a ≤ b) :
    ∑ t ∈ Ico a b, (g (t-1) - g t) = g (a-1) - g (b-1) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have z := Finset.sum_range_sub (fun j : ℕ => g (a+(j:ℤ)-1)) (b-a).toNat
  have endeq : a+((b-a).toNat:ℤ)-1 = b-1 := by omega
  have seq (j : ℕ) : a+((j+1:ℕ):ℤ)-1 = a+(j:ℤ) := by omega
  simp only [seq, endeq, Nat.cast_zero, add_zero, Finset.sum_sub_distrib] at z
  rw [Finset.sum_sub_distrib]
  linarith

lemma lvl_step (x : ι → ℤ) (A : Finset ι) (t : ℤ) :
    lvl (x + disp basis A) t = lvl x t ∪ (A ∩ lvl x (t-1)) := by
  ext i
  simp only [mem_lvl, Pi.add_apply, coord, mem_union, mem_inter]
  by_cases hi : i ∈ A <;> simp only [hi, ↓reduceIte, true_and, false_and, or_false] <;> omega

lemma lvl_inter (x : ι → ℤ) (A : Finset ι) (t : ℤ) :
    lvl x t ∩ (A ∩ lvl x (t-1)) = A ∩ lvl x t := by
  ext i
  simp only [mem_lvl, mem_inter]
  constructor
  · exact fun h => ⟨h.2.1,h.1⟩
  · exact fun h => ⟨h.2,h.1,lt_trans (by omega) h.2⟩

lemma ext_step {f : Finset ι → ℝ} (h : Connectivity f) (x : ι → ℤ) (A : Finset ι) :
    extension f (x + disp basis A) ≤ extension f x + f A := by
  let k := width x + width (x + disp basis A) + 1
  have wx := width_nonneg x
  have wy := width_nonneg (x + disp basis A)
  have h₁ : lvl x (-k-1) = univ := by
    ext i
    simp only [mem_lvl,mem_univ,iff_true]
    have := (abs_le.mp (width_bound x i)).1
    unfold k; omega
  have h₂ : lvl x (k-1) = ∅ := by
    ext i
    simp only [mem_lvl,notMem_empty,iff_false]
    have := (abs_le.mp (width_bound x i)).2
    unfold k; omega
  let w : ℤ → ℝ := fun t => f (A ∩ lvl x t)
  have tel := telescope w (-k) k (by unfold k; omega)
  have hw : w (-k-1) - w (k-1) = f A := by simp [w,h₁,h₂,h.empty]
  rw [hw] at tel
  rw [ext_interval h _ k (by unfold k; omega), ext_interval h x k (by unfold k; omega)]
  apply (sub_le_iff_le_add'.mp)
  rw [← Finset.sum_sub_distrib, ← tel]
  apply Finset.sum_le_sum
  intro t _
  have hs := h.subm (lvl x t) (A ∩ lvl x (t-1))
  rw [← lvl_step,lvl_inter] at hs
  unfold w
  linarith

lemma ext_units {f : Finset ι → ℝ} (h : Connectivity f) (x : ι → ℤ) (A : Finset ι) (n : ℕ) :
    extension f (x + n • disp basis A) ≤ extension f x + f A * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
    linarith [ext_step h (x + n • disp basis A) A]

lemma ext_neg_eq (f : Finset ι → ℝ) (x : ι → ℤ) (A : Finset ι) (n : ℕ) :
    extension f (x + -(n • disp basis A)) = extension f (x + n • disp basis Aᶜ) := by
  have eq : (x + -(n • disp basis A)) + (fun _ => (n:ℤ)) = x + n • disp basis Aᶜ := by
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, coord, mem_compl]
    by_cases hi : i ∈ A <;> simp [hi,nsmul_eq_mul]
  rw [← eq, extension_shift]

lemma ext_limits {f : Finset ι → ℝ} (h : Connectivity f) (x : ι → ℤ) (A : Finset ι) (n : ℤ) :
    extension f (x+n • disp basis A) ≤ extension f x + f A * |(n:ℝ)| := by
  rcases le_total 0 n with hp|hn
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, n = (m:ℤ) := ⟨n.toNat,by omega⟩
    rw [hm, Int.cast_natCast, natCast_zsmul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ext_units h x A m
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, n = -(m:ℤ) := ⟨(-n).toNat,by omega⟩
    rw [hm, neg_smul, natCast_zsmul, ext_neg_eq, Int.cast_neg, abs_neg, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _), ← h.sym A]
    exact ext_units h x Aᶜ m

end CutBridge
