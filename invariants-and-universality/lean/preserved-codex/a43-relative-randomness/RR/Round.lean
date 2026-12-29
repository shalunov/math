import RR.Select
import RR.Stack
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open Set RR.Mass RR.Laws
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
open Filter
open scoped Topology
namespace RR.Round
noncomputable section

def q (p : ℕ) : Point := fun i =>
  if i < p.unpair.1 + 1 then clip (approxCoord p.unpair.1 p.unpair.2 i) else clip 0

theorem q_close {z : Point} {n d : ℕ} (h : window (cuts z) n d) :
    distance z (q (Nat.pair n d)) ≤ width n := by
  apply ciSup_le
  intro i
  by_cases l : i < n+1
  · apply (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
    simp only [q,Nat.unpair_pair,l,ite_true,clip,abs_sub_comm _ (z i).val]
    have a : 0 ≤ approxCoord n d i := by unfold approxCoord; positivity
    have e := coord_error h l
    rw [max_eq_right (le_min zero_le_one a)]
    by_cases b : approxCoord n d i ≤ 1
    · rwa [min_eq_right b]
    rw [min_eq_left (le_of_not_ge b)]
    rw [abs_of_nonpos (sub_nonpos.mpr (z i).property.2)]
    linarith [(abs_le.mp e).1]
  exact (piece_bound z _ i).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show n ≤ i by omega)))

def fits (G : Record → Record) (X : Record) (p : ℕ) :=
  code p.unpair.1 (2^p.unpair.2.unpair.1) 1 0 0 ∈ G X ∧
  window X p.unpair.2.unpair.1 p.unpair.2.unpair.2

theorem fits_test {G : Record → Record} (h : Operator G) : Test (fits G) := by
  unfold fits window
  have b : Test (fun X i => i ∈ G X) := h
  apply Test.and (b.sub fun _ => .pair .left (.pair (twoPow (projL .right))
    (.pair (.const 1) (.pair (.const 0) (.const 0)))))
  apply test_all (fun _ => .sum (projL .right) (.const 1))
  have t := seq_num (fun _ => projR (projR .left)) (fun _ => .right)
  exact (test_mem fun O => .pair .right (.pair (twoPow (projL (projR .left)))
    (.pair (t O) (.pair (.const 1) (.const 0))))).and
    (test_mem fun O => .pair .right (.pair (twoPow (projL (projR .left)))
    (.pair (.sum (t O) (.const 1)) (.pair (.const 0) (.const 1)))))

theorem rounding {z : Point} {δ : ℕ → ℝ} (p : Reduces (realCuts δ) (cuts z))
    (a : ∀ i, 0 < δ i) :
    ∃ (k : Tape → ℕ → ℕ) (F : Record → Record), Measurable k ∧ Operator F ∧
      (∀ t i, distance z (q (k t i)) ≤ δ i) ∧
      ∀ᵐ t ∂fairHaar, F (columns (cuts z) (graph t)) = indexed (k t) := by
  obtain ⟨G,h,r⟩ := p
  have u (i n d : ℕ) : fits G (cuts z) (Nat.pair i (Nat.pair n d)) ↔
      width n < δ i ∧ window (cuts z) n d := by
    simp only [fits,r,Nat.unpair_pair,real_low,width,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_zero,add_zero,div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n),mul_comm (δ i)]
  have t (i) : ∃ j, fits G (cuts z) (Nat.pair i j) := by
    have b : Tendsto width atTop (𝓝 0) := by
      unfold width
      simp only [one_div,← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n,v⟩ := (b.eventually (gt_mem_nhds (a i))).exists
    obtain ⟨d,y⟩ := windows z n
    exact ⟨_,(u i n d).mpr ⟨v,y⟩⟩
  obtain ⟨k,F,m,w,b,e⟩ := uniform_choice (fits_test h) z t
  refine ⟨k,F,m,w,fun x i => ?_,e⟩
  obtain ⟨n,d,l⟩ : ∃ n d, k x i = Nat.pair n d := ⟨_,_,(Nat.pair_unpair _).symm⟩
  have v := b x i
  rw [l,u] at v
  rw [l]
  exact (q_close v.2).trans v.1.le
end
end RR.Round
