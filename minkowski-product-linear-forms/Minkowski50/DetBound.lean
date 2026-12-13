module

public import Minkowski50.Corners

@[expose] public section

open Finset Equiv Equiv.Perm
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def DetTerm (H : Mat n) (σ : Perm (Fin n)) : ℝ :=
  σ.sign • (∏ i, (1+H) (σ i) i)

lemma det_term_eq (H : Mat n) (hz : ∀ i, H i i = 0) (σ : Perm (Fin n)) :
    DetTerm H σ = σ.sign • (∏ i ∈ σ.support, H (σ i) i) := by
  unfold DetTerm
  rw [← prod_subset (subset_univ σ.support) (f := fun i => (1+H) (σ i) i)
    (fun i _ hi => by
      have hi' := not_ne_iff.mp (mt mem_support.mpr hi)
      simp [hi',hz])]
  have hx : (∏ i ∈ σ.support, (1+H) (σ i) i) = ∏ i ∈ σ.support, H (σ i) i := by
    apply prod_congr rfl
    intro i hi
    simp [mem_support.mp hi]
  rw [hx]

lemma det_term_one (H : Mat n) (hz : ∀ i, H i i = 0) : DetTerm H 1 = 1 := by
  rw [det_term_eq H hz]
  simp

lemma det_term_swap (H : Mat n) (hz : ∀ i, H i i = 0) {i j : Fin n} (hij : i ≠ j) :
    DetTerm H (swap i j) = -(H i j * H j i) := by
  rw [det_term_eq H hz, support_swap hij, prod_pair hij, swap_apply_left, swap_apply_right,
    sign_swap hij]
  simp [mul_comm]

lemma det_term_big (H : Mat n) (hz : ∀ i, H i i = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hbound : ∀ i j, |H i j| ≤ t)
    (σ : Perm (Fin n)) (hσ : 3 ≤ σ.support.card) : -(t^3) ≤ DetTerm H σ := by
  have hprod : |∏ i ∈ σ.support, H (σ i) i| ≤ t^3 := by
    rw [abs_prod]
    calc
      _ ≤ ∏ _ ∈ σ.support, t := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hbound _ _)
      _ ≤ t^3 := by rw [prod_const]; exact pow_le_pow_of_le_one ht ht1 hσ
  rw [det_term_eq H hz]
  rcases Int.units_eq_one_or σ.sign with hh|hh
  · rw [hh, one_smul]; exact (abs_le.mp hprod).1
  · rw [hh]; simpa using neg_le_neg (abs_le.mp hprod).2

lemma swap_bound (H : Mat n) (hz : ∀ i, H i i = 0)
    {t S : ℝ} (ht : 0 ≤ t) (_hS : 0 < S) (hbound : ∀ i j, |H i j| ≤ t)
    (hsym : ∀ i j, i ≠ j → |H i j + H j i| ≤ 2*S)
    {i j : Fin n} (hij : i ≠ j) :
    H i j ^2 - 2*t*S ≤ DetTerm H (swap i j) := by
  rw [det_term_swap H hz hij]
  have h := mul_le_mul (hbound i j) (hsym i j hij) (abs_nonneg _) ht
  rw [← abs_mul] at h
  nlinarith [(le_abs_self _).trans h]

def permCount (n : ℕ) : ℝ := Fintype.card (Perm (Fin n))

lemma det_obstruction (H : Mat n) (hz : ∀ i, H i i = 0)
    (hsmall : ∀ i j, 4 * permCount n * |H i j| ≤ 1)
    (hd : 0 < 1 - (1+H).det)
    (hsym : ∀ i j, i ≠ j → |H i j + H j i| ≤ 2*(1-(1+H).det)) : False := by
  let S := 1 - (1+H).det
  let N := permCount n
  have hn : 1 ≤ N := by
    change (1:ℝ) ≤ ↑(Fintype.card (Perm (Fin n)))
    exact_mod_cast Fintype.card_pos (α := Perm (Fin n))
  have hS : 0 < S := hd
  have hne : H ≠ 0 := by
    intro h
    simp [h] at hd
  have hpair : ∃ i j, H i j ≠ 0 := by
    by_contra! hf
    exact hne (Matrix.ext (fun i j => hf i j))
  obtain ⟨a,b,hab⟩ := hpair
  let : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨⟨i,j⟩, _, hm⟩ := exists_max_image univ (fun p : Fin n × Fin n => |H p.1 p.2|)
    univ_nonempty
  let t := |H i j|
  have hbound : ∀ i j, |H i j| ≤ t := fun i j => hm (i,j) (mem_univ _)
  have ht : 0 < t := (abs_pos.mpr hab).trans_le (hbound a b)
  have hij : i ≠ j := by
    intro h
    have hz' : H i j = 0 := by rw [h, hz]
    exact (abs_pos.mp ht) hz'
  have htN : 4*N*t ≤ 1 := hsmall i j
  have ht1 : t ≤ 1 := by nlinarith
  let e := 2*t*S + t^3
  have he : 0 ≤ e := by unfold e; positivity
  have hnn : ∀ σ : Perm (Fin n), 0 ≤ DetTerm H σ + e := by
    intro σ
    by_cases hs : σ = 1
    · rw [hs, det_term_one H hz]; linarith
    have hc := two_le_card_support_of_ne_one hs
    by_cases hc' : σ.support.card = 2
    · obtain ⟨k,l,hkl,rfl⟩ := card_support_eq_two.mp hc'
      have hh := swap_bound H hz ht.le hS hbound hsym hkl
      change 0 ≤ _ + (2*t*S + t^3)
      nlinarith [sq_nonneg (H k l), show 0 < t^3 by positivity]
    · have hh := det_term_big H hz ht.le ht1 hbound σ (by omega)
      unfold e
      nlinarith
  have hp : (swap i j : Perm (Fin n)) ≠ 1 := by
    intro h
    have h' := DFunLike.congr_fun h i
    simp [hij.symm] at h'
  have hh := sum_le_sum_of_subset_of_nonneg (s := {1,swap i j}) (t := univ)
    (f := fun σ => DetTerm H σ + e) (subset_univ _) (fun σ _ _ => hnn σ)
  rw [sum_pair hp.symm, det_term_one H hz, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul] at hh
  have hdet : (∑ σ, DetTerm H σ) = (1+H).det := (Matrix.det_apply _).symm
  rw [hdet] at hh
  have hsw : t^2 - 2*t*S ≤ DetTerm H (swap i j) := by
    rw [show t^2 = H i j ^ 2 by exact sq_abs _]
    exact swap_bound H hz ht.le hS hbound hsym hij
  have hsum : 1 + t^2 ≤ (1+H).det + N*e := by
    change 1 + e + (DetTerm H (swap i j) + e) ≤ (1+H).det + N*e at hh
    have hx : 2*t*S ≤ e := le_add_of_nonneg_right (by positivity)
    linarith
  have hupper : N * e ≤ S/2 + t^2/4 := by
    unfold e
    nlinarith [mul_le_mul_of_nonneg_right htN hS.le, mul_le_mul_of_nonneg_right htN (sq_nonneg t)]
  have heq : (1+H).det = 1-S := by unfold S; ring
  nlinarith

end
end Inhomogeneous
