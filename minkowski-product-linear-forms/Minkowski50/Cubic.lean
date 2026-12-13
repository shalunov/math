module

public import Minkowski50.Coordinates

@[expose] public section

open Filter Topology Finset Matrix
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def Half (n : ℕ) : Vec n := fun _ => 1/2

lemma ortho_sq (O : Mat n) (hO : Oᵀ * O = 1) (x : Vec n) :
    (∑ i, (O *ᵥ x) i ^ 2) = ∑ i, x i ^ 2 := by
  have h : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
  simpa only [dotProduct, pow_two] using h

lemma sq_quarter {x : Vec n} (h : ∀ i, |x i| = 1/2) :
    (∑ i, x i ^ 2) = (n:ℝ)/4 := by
  have hh : ∀ i, x i ^ 2 = (1/2:ℝ)^2 := fun i => by rw [← sq_abs (x i), h i]
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma half_diff {a b : ℝ} (ha : |a| = 1/2) (hb : |b| = 1/2) : ∃ z : ℤ, a - b = z := by
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1/2)] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨0,by norm_num [ha,hb]⟩
  · exact ⟨1,by norm_num [ha,hb]⟩
  · exact ⟨-1,by norm_num [ha,hb]⟩
  · exact ⟨0,by norm_num [ha,hb]⟩

lemma far_center (O : Mat n) (c : Vec n) (hO : Oᵀ * O = 1) (hf : Far O c) :
    ∃ z, ZVec z ∧ c - O *ᵥ z = O *ᵥ Half n := by
  let p := Oᵀ *ᵥ c
  let z : Vec n := fun i => round (p i)
  have hz : ZVec z := fun i => ⟨round (p i),rfl⟩
  have hq : O *ᵥ p = c := by
    unfold p
    rw [mulVec_mulVec, mul_eq_one_comm.mp hO, one_mulVec]
  have he : O *ᵥ (p - z) = c - O *ᵥ z := by rw [mulVec_sub, hq]
  have hs : (n : ℝ)/4 ≤ ∑ i, (p-z) i ^ 2 := by
    by_contra! h
    rw [← ortho_sq O hO, he] at h
    exact (product_lt_of_sq_lt _ h).not_ge (hf z hz)
  have hl : ∀ i ∈ (univ : Finset (Fin n)), (p-z) i ^ 2 ≤ (1/2:ℝ)^2 := by
    intro i _
    rw [sq_le_sq, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact abs_sub_round _
  have hh : ∀ i, |(p-z) i| = 1/2 := by
    have hq' : (∑ _ : Fin n, (1/2:ℝ)^2) = (n:ℝ)/4 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have heq := (sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) (hq'.trans_le hs))
    intro i
    apply (sq_eq_sq₀ (abs_nonneg ((p-z) i)) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [sq_abs, heq i (mem_univ i)]
  have hint : ZVec (p-z-Half n) := fun i =>
    half_diff (hh i) (show |Half n i| = 1/2 by norm_num [Half])
  refine ⟨z + (p-z-Half n), hz.add hint, ?_⟩
  rw [show z + (p-z-Half n) = p-Half n by abel, mulVec_sub, hq, sub_sub_cancel]

lemma far_rotated (O : Mat n) (hO : Oᵀ * O = 1) (hf : Far O (O *ᵥ Half n)) :
    ZMat O ∧ ZVec (O *ᵥ Half n - Half n) := by
  have hbase : ∀ i, |(O *ᵥ Half n) i| = 1/2 := by
    have hq := (ortho_sq O hO (Half n)).trans (sq_quarter (fun i => by norm_num [Half]))
    apply closest_rigid _ hq.le
    simpa [ProdErr] using hf 0 (fun i => ⟨0,by simp⟩)
  refine ⟨?_,fun i => half_diff (hbase i) (show |Half n i| = 1/2 by norm_num [Half])⟩
  intro i j
  let e : Vec n := Pi.single j (1:ℝ)
  have he : ZVec e := by
    intro k
    by_cases h : k=j
    · exact ⟨1,by simp [e, Pi.single_apply, h]⟩
    · exact ⟨0,by simp [e, Pi.single_apply, h]⟩
  have hh : ∀ k, |(Half n - e) k| = 1/2 := by
    intro k
    by_cases h : k=j <;> norm_num [Half,e,Pi.single_apply,h]
  have hs := (ortho_sq O hO (Half n - e)).trans (sq_quarter hh)
  rw [mulVec_sub] at hs
  have hx := closest_rigid _ hs.le (hf e he) i
  obtain ⟨z,hz⟩ := half_diff (hbase i) hx
  use z
  simpa [e, Matrix.mulVec_single_one, Matrix.col] using hz

lemma cubic_forces_witness {A : ℕ → Mat n} {c : ℕ → Vec n} {B : Mat n} {b : Vec n}
    (ha : MLim A B) (hc : VLim c b) (hdet : ∀ k, |(A k).det| = 1)
    (hcu : Cubic B) : ∃ k, Hit (A k) (c k) := by
  by_contra! hf
  obtain ⟨U,hu,hd,hO⟩ := hcu
  let O := B*U
  have hfar : Far O b := (far_limit ha hc hdet hf).change hu
  obtain ⟨z,hz,he⟩ := far_center O b hO hfar
  have hf' := hfar.translate hz
  rw [he] at hf'
  obtain ⟨ho,hq⟩ := far_rotated O hO hf'
  have hOt : ZMat Oᵀ := fun i j => ho j i
  have hdt : |Oᵀ.det| = 1 := by
    have hh : Oᵀ * O = 1 := hO
    have he' := congrArg Matrix.det hh
    rw [det_mul, det_transpose, det_one] at he'
    rw [det_transpose]
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, pow_two, he', one_pow]
  have ha' := (ha.mulConst U).mulConst Oᵀ
  rw [show B * U * Oᵀ = 1 from mul_eq_one_comm.mp hO] at ha'
  have hc' := (hc.sub ((ha.mulConst U).actConst z)).sub (ha'.actConst (O *ᵥ Half n - Half n))
  change VLim _ (b - O *ᵥ z - (1:Mat n) *ᵥ (O *ᵥ Half n - Half n)) at hc'
  rw [he,one_mulVec,sub_sub_cancel] at hc'
  obtain ⟨k,hk⟩ := (eventual_hit ha' hc').exists
  exact hf k (hit_move _ _ _ hu hd (hit_translate _ _ _ hz
    (hit_move _ _ _ hOt hdt (hit_translate _ _ _ hq hk))))

end
end Inhomogeneous
