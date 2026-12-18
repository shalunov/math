module

public import Paper3.Decouple
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Distinct
open Interp Thermo
variable {n p : ℕ} {L Γ : ℝ}
abbrev Good (n p : ℕ) := {i : Word n p // Function.Injective i}
abbrev Bad (n p : ℕ) := {i : Word n p // ¬ Function.Injective i}
abbrev Groups (n p : ℕ) := {s : Finset (Fin n) // s.card = p}
def bucket (i : Good n p) : Groups n p :=
  ⟨univ.image i.val, by rw [card_image_of_injective _ i.property,card_univ,Fintype.card_fin]⟩

theorem multiplicity (s : Groups n p) :
    Fintype.card {i : Good n p // bucket i = s} = p.factorial := by
  let h (e : Fin p ≃ s.val) : Good n p :=
    ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective⟩
  have hh (e : Fin p ≃ s.val) : bucket (h e) = s := by
    apply Subtype.ext
    ext j
    change j ∈ univ.image (fun a => (e a).val) ↔ j ∈ s.val
    rw [mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩; exact (e a).property
    · intro hj
      exact ⟨e.symm ⟨j,hj⟩,mem_univ _,by simp⟩
  let F (e : Fin p ≃ s.val) : {i : Good n p // bucket i = s} := ⟨h e,hh e⟩
  have hf : Function.Bijective F := by
    constructor
    · intro e d hd
      apply Equiv.ext
      intro j
      apply Subtype.ext
      exact congrFun (congrArg (fun i => i.val.val) hd) j
    · rintro ⟨i,hi⟩
      have hr : univ.image i.val = s.val := congrArg Subtype.val hi
      let f (j : Fin p) : s.val := ⟨i.val j,by rw [← hr]; exact mem_image_of_mem _ (mem_univ _)⟩
      have he : Function.Bijective f := by
        constructor
        · exact fun _ _ h => i.property (congrArg Subtype.val h)
        · rintro ⟨j,hj⟩
          rw [← hr,mem_image] at hj
          obtain ⟨a,_,ha⟩ := hj
          exact ⟨a,Subtype.ext ha⟩
      exact ⟨Equiv.ofBijective f he,Subtype.ext (Subtype.ext rfl)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F hf),
    Fintype.card_equiv (equivFinOfCardEq s.property).symm,Fintype.card_fin]

theorem grouped_sum (f : Groups n p → ℝ) :
    ∑ i : Good n p, f (bucket i) = ∑ s, (p.factorial:ℝ)*f s := by
  rw [← Fintype.sum_fiberwise bucket (fun i => f (bucket i))]
  apply sum_congr rfl
  intro s _
  have h (i : {i : Good n p // bucket i = s}) : f (bucket i.val) = f s := congrArg f i.property
  simp only [h,sum_const,card_univ,multiplicity,nsmul_eq_mul]

theorem bad_card (n p : ℕ) : Fintype.card (Bad n p) = n^p - n.descFactorial p := by
  unfold Bad
  rw [Fintype.card_subtype_compl,Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding
    (Fin p) (Fin n)),Fintype.card_embedding_eq]
  simp [Word]

theorem birthday (n p : ℕ) :
    2 * n * ((n:ℝ)^p - n.descFactorial p) ≤ (n:ℝ)^p*p*((p:ℝ)-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ha : (n:ℝ) - p ≤ ((n-p:ℕ):ℝ) := by
      by_cases hp : p ≤ n
      · rw [Nat.cast_sub hp]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp),Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hp))
    have hb : (n.descFactorial p:ℝ) ≤ (n:ℝ)^p := by exact_mod_cast Nat.descFactorial_le_pow n p
    have hl := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (n.descFactorial p) : (0:ℝ) ≤ _)
    have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
end Paper3.Distinct
