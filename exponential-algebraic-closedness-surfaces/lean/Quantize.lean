module
public import JetEstimate
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {ι A : Type} [Fintype ι] [Fintype A] {L : ℕ}

def dot (L : ℕ) (c : ι → ℤ) (v : ι → ℝ) : ℝ := ∑ i, ((L:ℝ) * (c i : ℝ)) * v i

theorem dot_bound (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) (c : ι → ℤ) (hc : ∀ i, |c i| ≤ L) :
    |dot L c v| ≤ (Fintype.card ι:ℝ) * L^2 := by
  apply sum_abs
  intro i
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),sq]
  exact (mul_le_of_le_one_right (by positivity) (hv i)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc i) (by positivity))

theorem same_bin {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hx := Int.lt_floor_add_one x
  have hx' := Int.floor_le x
  rw [h] at hx hx'
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y],by linarith [Int.floor_le y]⟩

theorem bin_mem {x : ℝ} {b : ℕ} (h : |x| ≤ (b:ℝ)) :
    ⌊x⌋ ∈ Finset.Icc (-(b:ℤ)) (b:ℤ) := by
  obtain ⟨a,c⟩ := abs_le.mp h
  exact Finset.mem_Icc.mpr ⟨by rw [Int.le_floor]; simpa using a,
    by simpa using Int.floor_le_floor c⟩

theorem small_coeff {x y : Fin L} : |(x.val:ℤ)-y.val| ≤ L := by
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- Pigeonhole all low derivatives at once. The resulting coefficients
are integral and the bound is uniform in the real matrix. -/
theorem quantize (v : A → ι → ℝ) (hv : ∀ a i, |v a i| ≤ 1)
    (hs : 3 * Fintype.card A < Fintype.card ι) (hL : 1 < L)
    (hl : 2*Fintype.card ι + 1 ≤ L) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ L) ∧ ∀ a, |dot L c (v a)| ≤ 1 := by
  classical
  let B := Fintype.card ι * L^2
  let bins := Finset.Icc (-(B:ℤ)) (B:ℤ)
  let z : (ι → Fin L) → ι → ℤ := fun w i => (w i).val
  have has (w : ι → Fin L) (a : A) : ⌊dot L (z w) (v a)⌋ ∈ bins := by
    apply bin_mem (b := B)
    simpa [B] using dot_bound (L := L) (v a) (hv a) (z w)
      (fun i => by simp only [z,abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast (w i).isLt.le)
  let color : (ι → Fin L) → A → ↥bins := fun w a => ⟨_,has w a⟩
  have hsize : Fintype.card ↥bins ≤ L^3 := by
    have h : 2*B+1 ≤ L^3 := by
      have hh := Nat.mul_le_mul_right (L^2) hl
      unfold B
      nlinarith [show 1 ≤ L^2 by nlinarith]
    rw [Fintype.card_coe,Int.card_Icc]
    omega
  have hno : ¬Function.Injective color := by
    intro hin
    have hh := Fintype.card_le_of_injective color hin
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin] at hh
    have he := hh.trans (Nat.pow_le_pow_left hsize _)
    rw [← pow_mul] at he
    exact (Nat.pow_lt_pow_right hL hs).not_ge he
  unfold Function.Injective at hno
  push Not at hno
  obtain ⟨u,w,he,hne⟩ := hno
  refine ⟨fun i => z u i - z w i,?_,fun i => small_coeff,fun a => ?_⟩
  · intro h
    apply hne
    funext i
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp (congrFun h i)))
  · have h := same_bin (x := dot L (z u) (v a)) (y := dot L (z w) (v a))
      (congrArg Subtype.val (congrFun he a))
    simpa only [dot,Int.cast_sub,mul_sub,sub_mul,Finset.sum_sub_distrib] using h

end EAC.ResultI.Count.HP
end
