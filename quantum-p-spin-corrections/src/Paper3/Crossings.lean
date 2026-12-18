module

public import Verified3
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
variable {k m : ℕ}
local notation "d" => High.dist

theorem d_self (x : Spin n) : d x x = 0 := by simp [High.dist]
theorem d_sym (x y : Spin n) : d x y = d y x := by
  unfold High.dist
  congr 1
  ext i; simp only [mem_filter,ne_comm (a:=x i)]
theorem triangle (x y z : Spin n) : d x z ≤ d x y + d y z := by
  unfold High.dist
  simp only [card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> first | omega | grind
theorem d_zero {x y : Spin n} (h : d x y = 0) : x = y := by
  funext i
  by_contra hh
  have h' : 0 < d x y := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  omega

def high (g : Couplings n p) (t : ℝ) (x : Spin n) := n*t ≤ U g x
def conflict (A : Spin n → Prop) (x y : Spin n) :=
  A x ∧ A y ∧ x ≠ y ∧ d x y ≤ 2

theorem conflict_sym {A : Spin n → Prop} {x y} (h : conflict A x y) : conflict A y x :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,by rw [d_sym]; exact h.2.2.2⟩

theorem hit_radius (f : ℕ → Spin n) (L b : ℕ)
    (hs : ∀ j, j < L → d (f j) (f (j+1)) ≤ 2) (he : b ≤ d (f 0) (f L)) :
    ∃ j, j ≤ L ∧ b ≤ d (f 0) (f j) ∧ d (f 0) (f j) ≤ b+1 ∧
      ∀ i, b ≤ d (f 0) (f i) → j ≤ i := by
  have h : ∃ j, b ≤ d (f 0) (f j) := ⟨L,he⟩
  have hj := Nat.find_min' h he
  refine ⟨Nat.find h,hj,Nat.find_spec h,?_,fun _ h' => Nat.find_min' h h'⟩
  by_cases hz : Nat.find h = 0
  · rw [hz,d_self]; omega
  have ht := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  have hu := hs (Nat.find h-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)] at hu
  have hv := triangle (f 0) (f (Nat.find h - 1)) (f (Nat.find h))
  omega

theorem crossings (n p k m : ℕ) (t : ℝ) (g : Couplings n p) (L : ℕ) (f : ℕ → Spin n)
    (hk : 1 ≤ k) (hm : 2 ≤ m)
    (ha : ∀ j, j ≤ L → n*t ≤ U g (f j))
    (hs : ∀ j, j < L → d (f j) (f (j+1)) ≤ 2)
    (he : (k-1)*m ≤ d (f 0) (f L)) :
    ∃ j : Fin k → ℕ,
      (∀ i, j i ≤ L ∧ n*t ≤ U g (f (j i)) ∧
        i.val*m ≤ d (f 0) (f (j i)) ∧ d (f 0) (f (j i)) ≤ i.val*m+1) ∧
      (∀ i, i.val = 0 → j i = 0) ∧
      (∀ i l, i < l → j i < j l ∧ (l.val-i.val)*m-1 ≤ d (f (j i)) (f (j l)) ∧
         d (f (j i)) (f (j l)) ≤ 2*k*m) := by
  choose j hj hlo hhi hmin using fun i : Fin k => hit_radius f L (i.val*m) hs
    (le_trans (Nat.mul_le_mul_right m (by omega : i.val ≤ k-1)) he)
  refine ⟨j,fun i => ⟨hj i,ha _ (hj i),hlo i,hhi i⟩,fun i hi => ?_,?_⟩
  · exact Nat.eq_zero_of_le_zero (hmin i 0 (by rw [hi,zero_mul];omega))
  intro i l hil
  have h₁ := hhi i
  have h₂ := hlo l
  have h₃ := hhi l
  have h₄ := hmin i (j l) ((Nat.mul_le_mul_right m hil.le).trans h₂)
  have h₅ := Nat.mul_le_mul_right m (show i.val+1 ≤ l.val from hil)
  have h₆ := Nat.mul_le_mul_right m (show l.val+1 ≤ k from l.isLt)
  rw [Nat.add_mul,one_mul] at h₅ h₆
  refine ⟨lt_of_le_of_ne h₄ (fun h => ?_),?_,?_⟩
  · rw [h] at h₁; omega
  · rw [Nat.sub_mul]
    have := triangle (f 0) (f (j i)) (f (j l))
    omega
  rw [Nat.mul_assoc]
  have hh := triangle (f (j i)) (f 0) (f (j l))
  rw [d_sym (f (j i)) (f 0)] at hh
  omega
end Paper3.Cut
