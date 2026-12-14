module

public import CodeCells

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

structure Resource {I : Type*} [DecidableEq I] (G : Graph I) (R : ℝ) where
  val : Finset I → ℝ
  zero : val ∅ = 0
  mono : ∀ {s u}, s ⊆ u → val s ≤ val u
  subm : ∀ s u, val (s ∪ u) + val (s ∩ u) ≤ val s + val u
  isolated : ∀ {i s}, i ∉ s → (∀ j ∈ s, ¬ G.knows i j) → val (insert i s) = val s + 1
  cost : ∀ s, val s ≤ R

open Code in
lemma polymatroid [Fintype I] {t ℓ : ℕ} (ht : 0 < t) (h : Binary G t ℓ) :
    Nonempty (Resource G ((ℓ:ℝ)/t)) := by
  obtain ⟨C,hC⟩ := h
  let N : ℝ := Fintype.card (I → Bits t)
  let D := N * log 2
  have hd : 0 < D := mul_pos (by unfold N;positivity) (Real.log_pos (by norm_num))
  have he : amount I (Bits t) = t * D := by
    have hh : Fintype.card (Bits t) = 2^t := by simp [Bits,Fintype.card_fun,ZMod.card]
    unfold amount D N
    rw [hh,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    ring
  have hp : 0 < (t:ℝ)*D := by positivity
  refine ⟨⟨fun s => info C s / (t*D), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Code.empty,zero_div]
  · intro s u hsu
    exact div_le_div_of_nonneg_right (Code.monotone C hsu) hp.le
  · intro s u
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (submodular C s u) hp.le
  · intro i s hi hh
    rw [Code.isolated C hC hi hh,he,add_div,div_self hp.ne']
  · intro s
    have hc := Code.cost C s
    have hh : Fintype.card (Bits ℓ) = 2^ℓ := by simp [Bits,Fintype.card_fun,ZMod.card]
    rw [hh,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hc
    apply (div_le_iff₀ hp).mpr
    refine hc.trans (le_of_eq ?_)
    unfold D N
    have : (t:ℝ) ≠ 0 := by positivity
    field_simp

namespace Resource
variable (h : Resource G R)

lemma singleton (i : I) : h.val {i} = 1 := by
  simpa only [insert_empty_eq,h.zero,zero_add] using h.isolated (notMem_empty i) (by simp)

lemma pair {i j : I} (hne : i ≠ j) (hu : ¬ G.knows i j) :
    h.val {i,j} = 2 := by
  rw [h.isolated (by simpa using hne) (by simpa using hu),h.singleton]
  norm_num

lemma slide (i : I) {s u : Finset I} (hs : s ⊆ u) :
    h.val (insert i u) + h.val s ≤ h.val (insert i s) + h.val u := by
  have hh := h.subm (insert i s) u
  rw [insert_union,union_eq_right.mpr hs] at hh
  exact (add_le_add le_rfl (h.mono (subset_inter (subset_insert _ _) hs))).trans hh

end Resource
end Index
