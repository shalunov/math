module
public import SKCloneDynamicField

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n m d : ℕ} {I : Type} [Fintype I]

theorem clone_clock_rank_inner (a b u v : ClockVector) :
    inner ℝ (clockRank a b) (clockRank u v) = inner ℝ a u * inner ℝ b v := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [(separated_mem a b).coeFn_toLp,(separated_mem u v).coeFn_toLp] with z ha hu
  simp only [clockRank,ha,hu,separableTest,Real.inner_apply]
  ring

theorem clone_dynamic_finite_inner (u : I→ClockVector) (a b : ClockVector) (A : Kern) :
    inner ℝ (clockRank a b) (cloneDynamicFiniteKernel u A) =
      ∑ i,∑ j, cloneDynamicClockMatrix u A i j * (inner ℝ a (u i)*inner ℝ b (u j)) := by
  simp only [cloneDynamicFiniteKernel,inner_sum,real_inner_smul_right,clone_clock_rank_inner]

theorem clone_dynamic_finite_kernel_positive (u : I→ClockVector) {A : Kern} (hA : positiveClock A) :
    positiveClock (cloneDynamicFiniteKernel u A) := by
  have hg := clone_dynamic_clock_matrix_positive u hA
  constructor
  · intro a b
    rw [clone_dynamic_finite_inner,clone_dynamic_finite_inner,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have ha := hA.1 (u j) (u i)
    unfold cloneDynamicClockMatrix
    rw [ha]
    ring
  · intro a
    have q := hg.dotProduct_mulVec_nonneg (fun i=>inner ℝ a (u i))
    rw [clone_dynamic_finite_inner]
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum] at q
    refine q.trans_eq (Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_)
    ring

def cloneFiniteTerminalCenter {β : ℝ} (hβ : 0<β) (T : ℝ) (u : I→ClockVector) (A : Kern) :=
  T • probeMark hβ 0 + cloneDynamicFiniteKernel u A

theorem clone_finite_center_norm {β T : ℝ} (hβ : 0<β) (u : I→ClockVector)
    {A : Kern} (hA : positiveClock A) : T≤‖cloneFiniteTerminalCenter hβ T u A‖ := by
  apply clone_static_terminal_norm_floor hβ
  change positiveClock (T • probeMark hβ 0 + cloneDynamicFiniteKernel u A - T • probeMark hβ 0)
  rw [add_sub_cancel_left]
  exact clone_dynamic_finite_kernel_positive u hA

/-- Finite Gaussian fields for the full physical marked group:
    same common/private static fields plus independent dynamic
    positive residual projections exactly on the terminal leaf
    class/clone diagonal. Off-diagonal full overlap blocks still
    enter the comparison unaltered. -/
theorem clone_original_finite_full_field (hn : 0<n) {β s : ℝ} (hβ : 0<β) (hs : 0≤s)
    (k : ℕ) (c : LeafCode m) (t : ℕ→ℝ) (ht : t 0=0) (hm : Monotone t)
    (hT : s≤t k) (hL : t (k+1)=t k) (u : I→ClockVector) (B : Matrix I I ℝ)
    (A : Kern) (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j)
    (x y : (Fin d→History n)×Fin m) :
    let Z := trialLoad k c (fun j=>β^2*min s (t j))
    let W := trialLoad k c (fun j=>β^2*(t j-min s (t j)))
    let D := fun l l' => if trialDepth k c l l'≤k then
        cloneGroupPath d (probeMark hβ 0) s (t (trialDepth k c l l'))
      else cloneGroupTerminal d (probeMark hβ 0) (cloneFiniteTerminalCenter hβ (t k) u A) s
    cloneGaussianCov (Sum.elim (cloneStaticField β Z W) (cloneDynamicField β u B c k)) x y =
      (n:ℝ)*β^2*∑ ab,inner ℝ (D x.2 y.2 ab) (cloneCrossBlocks β x.1 y.1 ab) := by
  intro Z W D
  have he : cloneGaussianCov (Sum.elim (cloneStaticField β Z W) (cloneDynamicField β u B c k)) x y =
    cloneGaussianCov (cloneStaticField β Z W) x y+cloneGaussianCov (cloneDynamicField β u B c k) x y := by
    simp only [cloneGaussianCov,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [he,clone_original_static_fields_realized hn hβ hs k c t ht hm x y,
    clone_dynamic_field_dot hn β u B A hB]
  let j := trialDepth k c x.2 y.2
  have hj : j≤k+1 := Nat.findGreatest_le _
  by_cases h : j≤k
  · have h' : j≠k+1 := by omega
    simp only [D,show trialDepth k c x.2 y.2 = j from rfl,h,h',if_true,if_false,add_zero,cloneGroupPath]
  · have hf : j=k+1 := by omega
    have hnot : ¬k+1≤k := by omega
    simp only [D,show trialDepth k c x.2 y.2 = j from rfl,hf,hnot,if_true,if_false,hL,min_eq_left hT]
    rw [← mul_add]
    congr 1
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hsum : (∑ b : Fin d,if a=b then
        inner ℝ (cloneDynamicFiniteKernel u A) (Rblock β (x.1 a) (y.1 a)) else 0) =
        inner ℝ (cloneDynamicFiniteKernel u A) (Rblock β (x.1 a) (y.1 a)) := by
      simp [Finset.sum_ite_eq]
    rw [← hsum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : a=b
    · subst b
      simp [cloneGroupTerminal,cloneFiniteTerminalCenter,cloneCrossBlocks,inner_add_left]
    · simp [cloneGroupTerminal,cloneCrossBlocks,hb]

end SK
end
end
#print axioms SK.clone_dynamic_finite_kernel_positive
#print axioms SK.clone_original_finite_full_field
