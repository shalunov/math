import RR.Walsh
open Finset MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (wordExtension)
open InvariantsUniversality.InvariantChoice.FiniteHead
namespace RR.Fourier
noncomputable section

def tag (B : Set Tape) (x : Tape) : ℝ := if x ∈ B then 1 else 0

theorem kernel (n : ℕ) (y x : Tape) :
    (∑ A ∈ (range n).powerset, char A y * char A x) =
      if (∀ i < n, y i = x i) then (2:ℝ)^n else 0 := by
  simp only [char,← prod_mul_distrib,← prod_one_add]
  split
  · rename_i h
    have e (i : ℕ) (hi : i ∈ range n) : 1 + bit y i * bit x i = 2 := by
      unfold bit
      rw [h i (mem_range.mp hi)]
      split <;> norm_num
    rw [prod_congr rfl e,prod_const,card_range]
  rename_i h
  push Not at h
  obtain ⟨i,u,l⟩ := h
  apply prod_eq_zero (mem_range.mpr u)
  cases a : y i <;> cases b : x i <;> simp_all [bit]

def coef (n : ℕ) (B : Set Tape) (A : Finset ℕ) :=
  ∑ w : Fin n → Bool, (tag B (wordExtension w) / 2^n) * char A (wordExtension w)

theorem expansion {n : ℕ} {B : Set Tape} (h : PrefixDetermined n B) (x : Tape) :
    poly (range n).powerset id (coef n B) x = tag B x := by
  let a := fun i : Fin n => x i
  have e (w : Fin n → Bool) : (∀ i < n, wordExtension w i = x i) ↔ w = a := by
    constructor
    · intro l
      funext i
      simpa [wordExtension,i.isLt] using l i i.isLt
    rintro rfl i hi
    simp [a,wordExtension,hi]
  simp only [poly,id_eq,coef,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,kernel,e,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [div_mul_cancel₀ _ (by positivity)]
  simp only [tag,h _ _ ((e a).mpr rfl)]

theorem center {n : ℕ} {B : Set Tape} (h : PrefixDetermined n B) :
    ∃ (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ), (∀ A ∈ D, A.Nonempty) ∧
      ∀ x, tag B x - fairHaar.real B = poly D id c x := by
  let W := (range n).powerset
  have a : (∅ : Finset ℕ) ∈ W := by simp [W]
  have g : (∫ x, tag B x ∂fairHaar) = fairHaar.real B :=
    integral_indicator_one (prefixDetermined_open h).measurableSet
  have p : fairHaar.real B = coef n B ∅ := by
    rw [← g]
    simp_rw [← expansion h]
    unfold poly
    rw [integral_finsetSum (f:=fun i x => coef n B i * char (id i) x) (range n).powerset (fun i _ => integr (continuous_const.mul (cont (id i)))),
      sum_eq_single_of_mem ∅ a]
    · simp [char]
    intro j _ l
    have u := orth (A:=j) (B:=∅) l
    have v : (∫ x, char j x ∂fairHaar) = 0 := by simpa [char] using u
    rw [id_eq,integral_const_mul,v,mul_zero]
  refine ⟨W.erase ∅,coef n B,fun A t => nonempty_iff_ne_empty.mpr (mem_erase.mp t).1,fun x => ?_⟩
  rw [← expansion h,p]
  unfold poly
  rw [sum_erase_eq_sub a]
  simp [char,W]

theorem tag_cont {n : ℕ} {B : Set Tape} (h : PrefixDetermined n B) : Continuous (tag B) := by
  rw [← funext (expansion h)]
  exact poly_cont _ _ _

theorem energy {n : ℕ} {B : Set Tape} (h : PrefixDetermined n B) :
    (∫ x, (tag B x - fairHaar.real B)^2 ∂fairHaar) ≤ fairHaar.real B := by
  let m := fairHaar.real B
  have g : (∫ x, tag B x ∂fairHaar) = m :=
    integral_indicator_one (prefixDetermined_open h).measurableSet
  have e (x : Tape) : (tag B x - fairHaar.real B)^2 = (1-2*m) * tag B x + m^2 := by
    unfold tag m
    split <;> ring
  simp_rw [e]
  rw [integral_add ((integr (tag_cont h)).const_mul _) (integrable_const _),
    integral_const_mul,g,integral_const,probReal_univ,one_smul]
  change _ ≤ m
  nlinarith [sq_nonneg m]
end
end RR.Fourier
