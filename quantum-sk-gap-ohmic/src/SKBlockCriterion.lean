module
public import SKStrongSelection
public import Mathlib.Analysis.Subadditive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem wick_upper (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) :
    correctedPressure n Γ β l 0 ≤ 0 := by
  let a := -(l^2*β^2/4)
  have m : Integrable (markedW Γ β l 0) (disorder n) := volume_int hn hg hb l a 0
  have t : (∫ g, Real.log (markedW Γ β l 0 g) ∂disorder n) ≤ 0 := by
    have j : Integrable (fun g => Real.log (markedW Γ β l 0 g)) (disorder n) :=
      log_volume_int hg hb n l a 0
    refine (integral_mono j (m.sub (integrable_const (1:ℝ))) fun g =>
      Real.log_le_sub_one_of_pos (volume_pos hg hb l a 0 g)).trans_eq ?_
    simp only [Pi.sub_apply,integral_sub m (integrable_const _),corrected_normalized hn hg hb,
      integral_const,probReal_univ,one_smul,sub_self]
  change (∫ g, Real.log (markedW Γ β l 0 g) / n ∂disorder n) ≤ 0
  rw [integral_div]
  exact div_nonpos_of_nonpos_of_nonneg t (Nat.cast_nonneg _)

theorem correction_ceiling (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) (K : Kern) :
    correctedPressure n Γ β l K ≤ ‖K‖ := by
  have q := (quenched_lip hn hg hb l (-(l^2*β^2/4))).dist_le_mul K 0
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_zero_right] at q
  exact le_trans (sub_le_iff_le_add.mp (abs_le.mp q).2)
    (add_le_of_nonpos_right (wick_upper hg hb hn l))

def totalW (Γ β : ℝ) (K : Kern) (n : ℕ) :=
  (n : ℝ)*correctedPressure n Γ β 1 K

def BlockComparison (Γ β : ℝ) :=
  ∀ K : Kern, ∀ m n : ℕ, 0 < m → 0 < n →
    totalW Γ β K m + totalW Γ β K n ≤ totalW Γ β K (m+n)

theorem corrected_existence (hg : 0 ≤ Γ) (hb : 0 < β) (s : BlockComparison Γ β) :
    ∃ F, CorrectedLimit Γ β F := by
  have sub (K : Kern) : Subadditive (fun n => -totalW Γ β K n) := by
    intro m n
    rcases m.eq_zero_or_pos with e|hm
    · simp [e,totalW]
    rcases n.eq_zero_or_pos with e|hn
    · simp [e,totalW]
    rw [← neg_add]
    exact neg_le_neg (s K m n hm hn)
  refine ⟨fun K => -(sub K).lim,fun K => ?_⟩
  have a (n : ℕ) (hn : 0 < n) :
      -totalW Γ β K n / (n:ℝ) = -correctedPressure n Γ β 1 K := by
    rw [totalW,neg_div,mul_div_cancel_left₀ _ (by positivity)]
  have b : BddBelow (Set.range fun n => -totalW Γ β K n / (n:ℝ)) := by
    refine ⟨-‖K‖,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases n.eq_zero_or_pos with hn|hn
    · simp [hn]
    dsimp only
    rw [a n hn]
    exact neg_le_neg (correction_ceiling hg hb hn 1 K)
  apply ((sub K).tendsto_lim b).neg.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (congrArg Neg.neg (a n hn)).trans (neg_neg _)

theorem block_covariance_deficit {m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (β : ℝ) (A B : Kern) :
    m*(β^2/2)*‖A‖^2 + n*(β^2/2)*‖B‖^2 -
      ((m:ℝ)+n)*(β^2/2)*‖(1/((m:ℝ)+n)) • ((m:ℝ) • A + (n:ℝ) • B)‖^2 =
      β^2/2 * (m*n/((m:ℝ)+n)) * ‖A-B‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow _ ‖(m:ℝ) • A + (n:ℝ) • B‖,norm_add_sq_real,
    norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp
  ring

-- REPORTS
end SK
end
end
#check SK.wick_upper
#print axioms SK.wick_upper
#check SK.correction_ceiling
#print axioms SK.correction_ceiling
#check SK.corrected_existence
#print axioms SK.corrected_existence
#check SK.block_covariance_deficit
#print axioms SK.block_covariance_deficit
