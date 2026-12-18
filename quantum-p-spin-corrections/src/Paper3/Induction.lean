module

public import Paper3.Remove
public import Paper3.Walk
@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem empty_endpoint [IsEmpty ι] (V : Spin n → ℝ) (c : ι → Fin n) (y x : Spin n)
    {L : ℝ} (hL : 0 ≤ L) :
    endpoint V c y x L = if y=x then Real.exp (L*V x) else 0 := by
  have he : finalSpin c y = y := by
    funext i; simp [finalSpin,parity,multiplicity]
  unfold endpoint
  rw [he]
  by_cases hy : y=x
  · subst x
    have hw (u : ι → ℝ) : work V c y L u = L*V y := by
      have hh (t : ℝ) : atTime c y u t = y :=
        (at_end c y u t fun a => isEmptyElim a).trans he
      simp [work,hh,Real.volume_real_Icc,hL]
    simp [reward,hw,Latest.rect,Measure.real]
  · simp [hy]

theorem slot_sum (c : ι → Fin n) (F : Fin n → ℝ) :
    ∑ a, factorials (dec (multiplicity c) (c a)) * F (c a) =
      factorials (multiplicity c) * ∑ i, if multiplicity c i = 0 then 0 else F i := by
  rw [group_slots c (fun i => factorials (dec (multiplicity c) i) * F i),mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : multiplicity c i = 0
  · simp [h]
  · have he := factorials_inc (dec (multiplicity c) i) i
    rw [inc_dec _ _ h] at he
    rw [if_neg h,← mul_assoc,← he]

theorem by_profile (V : Spin n → ℝ) (y : Spin n) (k : ℕ)
    [LinearOrder ι] (c : ι → Fin n) (hk : Fintype.card ι = k)
    (x : Spin n) {L : ℝ} (hL : 0 ≤ L) :
    endpoint V c y x L = factorials (multiplicity c) * walk V y k (multiplicity c) x L := by
  induction k generalizing ι x L with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    have hf : factorials (multiplicity c) = 1 := by simp [factorials,multiplicity]
    rw [empty_endpoint _ _ _ _ hL,hf,one_mul,walk]
  | succ k ih =>
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rw [endpoint_step _ _ _ _ hL,walk,← slot_sum]
    apply sum_congr rfl
    intro a _
    have hcard : Fintype.card (LeftOver a) = k := by
      change Fintype.card {j : ι // ¬j=a} = k
      rw [Fintype.card_subtype_compl, hk]
      simp
    rw [convolve,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hL] at hs
    dsimp only
    rw [ih (fewer a c) hcard _ hs.1,multiplicity_dec]
    ring
end Paper3.Labels
