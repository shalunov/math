module

public import Minkowski50.FlagWeights

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false
variable {d k : ℕ}

variable (A : Blocker ι E d) (U : Finset ι)

def field (G : Picks A d) (x : E) : E :=
  ∑ s ∈ faces U, weight A U s x • G.b s

lemma field_cont (G : Picks A d) : Continuous (field A U G) :=
  continuous_finsetSum _ (fun s _ => (weight_cont A U s).smul continuous_const)

lemma live_field (G : Picks A d) (x : E) :
    field A U G x = ∑ s ∈ live A U x, weight A U s x • G.b s := by
  symm
  apply Finset.sum_filter_of_ne
  intro s _ h
  exact lt_of_le_of_ne (weight_nn A U s x) (fun e => h (by rw [←e,zero_smul]))

lemma field_bounds (G : Picks A d) (K : ℝ) (hk : 0 ≤ K)
    (hw : ∀ S : Finset E, S ⊆ G.P → Positive S →
      ∃ w : E, ‖w‖ ≤ K ∧ ∀ p ∈ S, (1:ℝ) ≤ ⟪w,p⟫)
    {x : E} (h : ∃ i ∈ U, x ∈ A.cut i) :
    0 < ‖field A U G x‖ ∧ -(G.C*K)*‖field A U G x‖ ≤ ⟪x,field A U G x⟫ := by
  let V := live A U x
  have ha : ∀ s ∈ V, s.Nonempty ∧ s.card ≤ d ∧ active A s x := by
    intro s hs
    obtain ⟨hn,_,hc,_⟩ := (live_iff A U s x).mp hs
    exact ⟨hn,A.width s ⟨x,hc⟩,hc⟩
  have hb : ∀ s ∈ V, G.b s ∈ G.P ∧ -G.C ≤ ⟪x,G.b s⟫ := by
    intro s hs
    obtain ⟨hn,hk',hx⟩ := ha s hs
    exact G.bounds _ hn hk' x hx
  obtain ⟨w,hK,hW⟩ := hw _ (Finset.image_subset_iff.mpr (fun s hs => (hb s hs).1))
    (G.good V (live_inj A U x) x ha)
  let L := ∑ s ∈ V, weight A U s x
  have hl : 0 < L := Finset.sum_pos (fun s hs => (Finset.mem_filter.mp hs).2)
    (live_nonempty A U h)
  have hw' : L ≤ ⟪w,field A U G x⟫ := by
    rw [live_field,inner_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [real_inner_smul_right]
    exact le_mul_of_one_le_right (weight_nn _ _ _ _) (hW _ (Finset.mem_image_of_mem G.b hs))
  have hbound : L ≤ K*‖field A U G x‖ :=
    hw'.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))))
  refine ⟨pos_of_mul_pos_right (hl.trans_le hbound) hk, ?_⟩
  have hinner : -G.C * L ≤ ⟪x,field A U G x⟫ := by
    rw [live_field,inner_sum]
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [real_inner_smul_right,mul_comm]
    exact mul_le_mul_of_nonneg_left (hb s hs).2 (weight_nn _ _ _ _)
  exact le_trans (by rw [neg_mul_eq_neg_mul, mul_assoc]
                     exact mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr G.c0)) hinner

end Inhomogeneous.Flags
end
