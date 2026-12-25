import Solution.Labels
import Solution.Learning

noncomputable section
open Finset Cube.Stat
namespace Cube.Labels
variable {V I Y : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [Fintype V]
  [Fintype Y] {A : I → Finset V} {d r b L m : ℕ} {α : ℝ}

def label (d r : ℕ) (J : Finset I) (i : I) := if i ∈ J then r else d
def rankLabel (A : I → Finset V) (M : Matroid V) (i : I) := (M.eRk (A i : Set V)).toNat

omit [Fintype I] in
theorem realized (e : Expansion A d r b L) (J : Finset I) :
    ∃ M : Matroid V, M.E = Set.univ ∧ rankLabel A M = label d r J := by
  obtain ⟨M,hM,hj⟩ := independent_labels e J
  refine ⟨M,hM,funext fun i => ?_⟩
  rw [rankLabel,hj]
  by_cases h : i ∈ J <;> simp [label,h]

def correct (α : ℝ) (u : ℕ) (v : ℝ) := v ≤ u ∧ (u:ℝ) ≤ α*v

lemma separate (ha : 0 ≤ α) (h : α * r < d) (v : ℝ) :
    ¬ (correct α r v ∧ correct α d v) := by
  rintro ⟨hr,hd⟩
  exact h.not_ge (hd.2.trans (mul_le_mul_of_nonneg_left hr.1 ha))

/-- A pointwise sketch requires at least as many messages as labelings. -/
theorem sketch_lower (e : Expansion A d r b L) (ha : 0 ≤ α) (h : α*r < d)
    (C : Type) [Fintype C] (decode : C → I → ℝ)
    (possible : ∀ M : Matroid V, M.E = Set.univ →
      ∃ c, ∀ i, correct α (rankLabel A M i) (decode c i)) :
    2 ^ Fintype.card I ≤ Fintype.card C := by
  have rep (J : Finset I) : ∃ c, ∀ i, correct α (label d r J i) (decode c i) := by
    obtain ⟨M,hm,he⟩ := realized e J
    rw [← he]
    exact possible M hm
  choose code hc using rep
  rw [← Fintype.card_finset]
  apply Fintype.card_le_of_injective code
  intro J K he
  ext i
  have l := hc J i
  rw [he] at l
  have u := hc K i
  by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [label,hj,hk] at l u ⊢
  · exact separate ha h _ ⟨l,u⟩
  · exact separate ha h _ ⟨u,l⟩

def toggle (i : I) (J : Finset I) := if i ∈ J then J.erase i else insert i J
omit [Fintype I] in
lemma twice (i : I) (J : Finset I) : toggle i (toggle i J) = J := by
  by_cases h : i ∈ J <;> simp [toggle,h]

def errors (α : ℝ) (u : I → ℕ) (g : I → ℝ) := ∑ i, bit (¬correct α (u i) (g i))

omit [Fintype I] in
lemma paired (ha : 0 ≤ α) (h : α*r < d) (i : I) (J : Finset I) (v : ℝ) :
    1 ≤ bit (¬correct α (label d r J i) v) + bit (¬correct α (label d r (toggle i J) i) v) := by
  have bad : 1 ≤ bit (¬correct α r v) + bit (¬correct α d v) := by
    by_cases hr : correct α r v
    · have hd : ¬ correct α d v := fun hv => separate ha h v ⟨hr,hv⟩
      simp [bit,hr,hd]
    · rw [yes hr];exact le_add_of_nonneg_right (bit_nn _)
  by_cases hi : i ∈ J
  · simpa [label,toggle,hi] using bad
  · simpa [label,toggle,hi,add_comm] using bad

lemma half_unseen (ha : 0 ≤ α) (h : α*r < d) (z : Fin m → I)
    (run : (Fin m → ℕ) → I → ℝ) (i : I) (hi : i ∉ univ.image z) :
    (Fintype.card (Finset I) : ℝ) ≤ 2 * ∑ J : Finset I,
      bit (¬ correct α (label d r J i) (run (label d r J ∘ z) i)) := by
  let F := fun J : Finset I => bit (¬ correct α (label d r J i) (run (label d r J ∘ z) i))
  let T : Equiv (Finset I) (Finset I) := ⟨toggle i,toggle i,twice i,twice i⟩
  have he : ∑ J, F (toggle i J) = ∑ J, F J := Equiv.sum_comp T F
  have one (J) : 1 ≤ F J + F (toggle i J) := by
    have l : label d r (toggle i J) ∘ z = label d r J ∘ z := by
      funext j
      have n : z j ≠ i := by intro e;exact hi (mem_image.mpr ⟨j,mem_univ _,e⟩)
      by_cases h : i ∈ J <;> simp [Function.comp_apply,label,toggle,h,n]
    dsimp [F]
    rw [l]
    exact paired ha h i J _
  have e := sum_le_sum (s := univ) fun J _ => one J
  rw [sum_add_distrib,he,← two_mul] at e
  simpa using e

lemma training_lower (ha : 0 ≤ α) (h : α*r < d) (z : Fin m → I)
    (run : (Fin m → ℕ) → I → ℝ) (hn0 : 0 < Fintype.card I) (hm : 4*m ≤ Fintype.card I) :
    (Fintype.card (Finset I) : ℝ) / 8 ≤
      ∑ J : Finset I, bit ((Fintype.card I:ℝ) / 4 <
        errors α (label d r J) (run (label d r J ∘ z))) := by
  let n : ℝ := Fintype.card I
  let N : ℝ := Fintype.card (Finset I)
  let E := fun (J : Finset I) i => bit (¬correct α (label d r J i) (run (label d r J ∘ z) i))
  let H := fun J => ∑ i, E J i
  let S := univ \ univ.image z
  have size : 3*n ≤ 4*S.card := by
    have he := card_sdiff_add_card_eq_card (subset_univ (univ.image z))
    have hl : (univ.image z).card ≤ m := by simpa using (card_image_le (s := univ) (f := z))
    unfold n S
    rw [card_univ] at he
    exact_mod_cast (show 3*Fintype.card I ≤ 4*(univ \ univ.image z).card by omega)
  have lower : S.card * N ≤ 2 * ∑ J, H J := by
    simp only [H]
    rw [sum_comm,mul_sum]
    have eq : S.card * N = ∑ _i ∈ S, N := by simp
    rw [eq]
    apply (sum_le_sum fun i hi => half_unseen ha h z run i (mem_sdiff.mp hi).2).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
      mul_nonneg (by norm_num) (sum_nonneg fun J _ => bit_nn _)
  have h0 : 0 < n := by unfold n;exact_mod_cast hn0
  have upper (J) : H J ≤ n/4 + n*bit (n/4 < H J) := by
    by_cases e : n/4 < H J
    · have hn : H J ≤ n :=
        (sum_le_sum (s := univ) (fun i _ => bit_le (¬correct α (label d r J i)
          (run (label d r J ∘ z) i)))).trans (by simp [n])
      rw [yes e]
      linarith
    · simpa [no e] using le_of_not_gt e
  have u := sum_le_sum (s := univ) fun J _ => upper J
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ,nsmul_eq_mul] at u
  change N/8 ≤ ∑ J, bit (n/4 < H J)
  apply le_of_mul_le_mul_left _ h0
  change (∑ J, H J) ≤ N * (n/4) + n * ∑ J, bit (n/4 < H J) at u
  linarith only [u,lower,mul_le_mul_of_nonneg_right size (show 0 ≤ N by unfold N;positivity)]

/-- The probability space may include both sample indices and private randomness.
    Predictions may use this entire seed and all observed ranks. -/
theorem sample_lower (e : Expansion A d r b L) (ha : 0 ≤ α) (h : α*r < d)
    (hn : 0 < Fintype.card I) (hm : 4*m ≤ Fintype.card I)
    (ν : Law Y) (z : Y → Fin m → I) (run : Y → (Fin m → ℕ) → I → ℝ) :
    ∃ M : Matroid V, M.E = Set.univ ∧ 1/8 ≤ ν.mean (fun y =>
      bit ((Fintype.card I:ℝ)/4 < errors α (rankLabel A M) (run y (rankLabel A M ∘ z y)))) := by
  let loss := fun y J => bit ((Fintype.card I:ℝ)/4 <
      errors α (label d r J) (run y (label d r J ∘ z y)))
  have t := ν.mono (fun y => training_lower ha h (z y) (run y) hn hm)
  rw [Law.const,Law.mean_sum] at t
  by_contra! hn'
  have bad (J : Finset I) : ν.mean (fun y => loss y J) < 1/8 := by
    obtain ⟨M,hM,e'⟩ := realized e J
    specialize hn' M hM
    rw [e'] at hn'
    exact hn'
  have g := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Finset I)).Nonempty)
    fun J _ => bad J
  rw [sum_const,card_univ,nsmul_eq_mul] at g
  change (Fintype.card (Finset I):ℝ)/8 ≤ ∑ J, ν.mean (fun y => loss y J) at t
  linarith only [t,g]

end Cube.Labels
