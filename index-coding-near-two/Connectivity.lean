module

public import Unit
public import Comparison

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : Finset ι → ℝ}

lemma ext_pos (h : Connectivity f) (A : Finset ι) (z : ℤ) (hz : 0 ≤ z) :
    extension f (z • disp basis A) = f A * |(z:ℝ)| := by
  have eq : extension f (z • disp basis A) =
      ∑ t ∈ Ico 0 z, f (lvl (z • disp basis A) t) := by
    apply finsum_eq_sum_of_support_subset
    intro t ht
    change f (lvl (z • disp basis A) t) ≠ 0 at ht
    rw [mem_coe,mem_Ico]
    constructor
    · by_contra! hn
      have eq : lvl (z • disp basis A) t = univ := by
        ext i
        simp only [mem_lvl,mem_univ,iff_true,Pi.smul_apply,coord]
        by_cases hi : i ∈ A <;> simp [hi,coord,zsmul_eq_mul] <;> omega
      rw [eq,h.total] at ht; contradiction
    · by_contra! hn
      have eq : lvl (z • disp basis A) t = ∅ := by
        ext i
        simp only [mem_lvl,notMem_empty,iff_false,Pi.smul_apply,coord]
        by_cases hi : i ∈ A <;> simp [hi,coord,zsmul_eq_mul] <;> omega
      rw [eq,h.empty] at ht; contradiction
  have lv (t : ℤ) (ht : t ∈ Ico 0 z) : lvl (z • disp basis A) t = A := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    ext i
    simp only [mem_lvl,Pi.smul_apply,coord]
    by_cases hi : i ∈ A <;> simp [hi,coord,zsmul_eq_mul] <;> omega
  rw [eq, Finset.sum_congr rfl (show ∀ t ∈ Ico 0 z, f (lvl (z • disp basis A) t) = f A from
        fun t ht => congrArg f (lv t ht)), Finset.sum_const, Int.card_Ico, sub_zero,
        nsmul_eq_mul, abs_of_nonneg (show 0 ≤ (z:ℝ) by exact_mod_cast hz), mul_comm]
  have hz' : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [hz']

lemma potential_gauge (h : Connectivity f) : Gauge (potential f) basis f := by
  refine ⟨fun _ x A z => ext_limits h x A z, ?_⟩
  intro m A z
  rcases le_total 0 z with hp|hn
  · exact ext_pos h A z hp
  · obtain ⟨n,hn'⟩ : ∃ n : ℕ, z = -(n:ℤ) := ⟨(-z).toNat,by omega⟩
    have eq := ext_neg_eq f 0 A n
    simp only [zero_add] at eq
    rw [hn',neg_smul,natCast_zsmul,potential,eq,Int.cast_neg, abs_neg,← h.sym A]
    simpa only [natCast_zsmul] using ext_pos h Aᶜ (n:ℤ) (by omega)

lemma potential_flat (h : Connectivity f) : Flat (potential f) := by
  apply gen_flat (basis_full (ι := ι))
  intro u hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  apply cl_zero.mpr
  refine ⟨f {i},?_⟩
  intro m x
  have hu := ext_limits h x {i} 1
  have hl := ext_limits h (x+basis i) {i} (-1)
  simp [disp,add_assoc] at hu hl
  simp only [diff_eval,potential]
  exact abs_le.mpr (by constructor <;> linarith)

lemma potential_mixed (h : Connectivity f) : Mixed (potential f) basis := by
  intro i j hij m x
  let k := width (x+basis i+basis j) + width (x+basis i) + width (x+basis j) + width x
  have w₁ := width_nonneg (x+basis i+basis j)
  have w₂ := width_nonneg (x+basis i)
  have w₃ := width_nonneg (x+basis j)
  have w₄ := width_nonneg x
  simp only [diff_eval,potential]
  rw [ext_interval h _ k (by unfold k; omega), ext_interval h _ k (by unfold k; omega),
      ext_interval h _ k (by unfold k; omega), ext_interval h _ k (by unfold k; omega)]
  rw [sub_nonpos, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro t _
  have h₁ : lvl (x+basis i) t ∪ lvl (x+basis j) t = lvl (x+basis i+basis j) t := by
    ext r
    simp only [mem_lvl,mem_union,Pi.add_apply,basis]
    by_cases hi : i = r
    · have hj : j ≠ r := by intro z; exact hij (hi.trans z.symm)
      simp [hi,hj]; omega
    · simp [hi]; split_ifs <;> omega
  have h₂ : lvl (x+basis i) t ∩ lvl (x+basis j) t = lvl x t := by
    ext r
    simp only [mem_lvl,mem_inter,Pi.add_apply,basis]
    by_cases hi : i = r
    · have hj : j ≠ r := by intro z; exact hij (hi.trans z.symm)
      simp [hi,hj]; omega
    · simp [hi]; split_ifs <;> omega
  have hs := h.subm (lvl (x+basis i) t) (lvl (x+basis j) t)
  rw [h₁,h₂] at hs
  linarith

/-- Discrete proof of the submodular cut comparison inequality, with sharp constant one. -/
theorem compare_cuts (h : Connectivity f) (l : List (Finset ι)) (B : Finset ι)
    {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ i j, i ≠ j → q * sep B i j ≤ crossings l i j) :
    Real.sqrt q * f B ≤ (l.map f).sum :=
  compare_gauge (potential_flat h) (potential_trans f) (potential_mixed h)
    (generators ι) basis_full (potential_gauge h) l B (h.nn B) hq hc

end CutBridge
