module

public import MultiMatrix
public import MultiCount
public import PhysicalEvent
public import PhysicalGradedChain
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset Matrix
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels Paper3.Cut
variable {n : ℕ}

def consecutiveGrade (p : ℕ) (V : Spin n → ℝ) (Γ δ α η : ℝ) (m j : ℕ) :
    Matrix (Spin n) (Spin n) ℝ :=
  ∑ q ∈ allCounts n j, consecutiveMatrix p V Γ δ α η m q

theorem consecutiveGrade_zero (p : ℕ) (V : Spin n → ℝ) (Γ δ α η : ℝ) (j : ℕ) :
    consecutiveGrade p V Γ δ α η 0 j = physicalOpenGrade p V Γ δ α η j := by
  simp [consecutiveGrade,physicalOpenGrade,consecutiveMatrix_zero]

theorem consecutiveGrade_succ (p : ℕ) (V : Spin n → ℝ) (Γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (α η : ℝ) (m j : ℕ) :
    consecutiveGrade p V Γ δ α η (m+1) j =
      ∑ ab ∈ Finset.antidiagonal j, physicalOpenGrade p V Γ δ α η ab.1 *
        consecutiveGrade p V Γ δ α η m ab.2 := by
  simp only [consecutiveGrade,consecutiveMatrix_succ p V Γ hδ α η,physicalOpenGrade]
  simp_rw [sum_mul,mul_sum]
  classical
  have h (z : OneSplit n j) :
      physicalOpenMatrix p V Γ δ α η z.2.val *
        consecutiveMatrix p V Γ δ α η m (fun i => z.1.val i-z.2.val i) =
      physicalOpenMatrix p V Γ δ α η ((onePairSplitEquiv n j z).2.1.val) *
        consecutiveMatrix p V Γ δ α η m ((onePairSplitEquiv n j z).2.2.val) := rfl
  rw [← Finset.sum_attach,Finset.attach_eq_univ,← Fintype.sum_sigma
    (f:=fun z : OneSplit n j => physicalOpenMatrix p V Γ δ α η z.2.val *
      consecutiveMatrix p V Γ δ α η m (fun i => z.1.val i-z.2.val i))]
  simp_rw [h]
  rw [Equiv.sum_comp (onePairSplitEquiv n j) (fun z : PairSplit n j =>
    physicalOpenMatrix p V Γ δ α η z.2.1.val * consecutiveMatrix p V Γ δ α η m z.2.2.val),
    Fintype.sum_sigma]
  conv_rhs => rw [← Finset.sum_attach,Finset.attach_eq_univ]
  apply sum_congr rfl
  intro ab _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach,Finset.attach_eq_univ]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [← Finset.sum_attach,Finset.attach_eq_univ]

theorem consecutiveGrade_chain (p : ℕ) (V : Spin n → ℝ) (Γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (α η : ℝ) (m j : ℕ) :
    consecutiveGrade p V Γ δ α η m j = gradedBlockChain (physicalOpenGrade p V Γ δ α η) (m+1) j := by
  induction m generalizing j with
  | zero =>
    rw [consecutiveGrade_zero]
    simp only [gradedBlockChain]
    rw [sum_eq_single (j,0)]
    · simp
    · intro ab hab hne
      have hp := mem_antidiagonal.mp hab
      have hn : ab.2 ≠ 0 := by intro h0; apply hne; exact Prod.ext (by omega) h0
      simp [hn]
    · simp
  | succ m hm =>
    rw [consecutiveGrade_succ p V Γ hδ α η]
    simp_rw [hm]
    rfl

def frozenManyEvent (p : ℕ) (δ α η : ℝ) (m : ℕ) : Set (Paths n) :=
  ⋃ a : Spin n × Profile n,
    cell a.1 a.2 ∩ rawSlots a.2 ⁻¹' consecutiveMask p δ α η m (twice a.2) a.1 a.1

theorem frozenMany_meas (p : ℕ) (δ α η : ℝ) (m : ℕ) :
    MeasurableSet (frozenManyEvent (n:=n) p δ α η m) :=
  MeasurableSet.iUnion fun a => (cell_meas a.1 a.2).inter
    ((consecutiveMask_meas p δ α η m (twice a.2) a.1 a.1).preimage (rawSlots_meas a.2))

theorem pack_mem_frozenMany (q : Profile n) (x : Spin n) (w : Slots q → ℝ)
    (p : ℕ) (δ α η : ℝ) (m : ℕ) :
    pack x q (nest q w) ∈ frozenManyEvent p δ α η m ↔
       w ∈ consecutiveMask p δ α η m (twice q) x x := by
  unfold frozenManyEvent
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨y,r⟩,ha,hb⟩
    obtain ⟨rfl,rfl⟩ := (pack_cell_unique w).mp ha
    simpa [rawSlots_pack] using hb
  · intro hw
    exact ⟨(x,q),(pack_cell_unique w).mpr ⟨rfl,rfl⟩,by simpa [rawSlots_pack] using hw⟩

theorem actualMany_cell (p : ℕ) (δ α η : ℝ) (m : ℕ) (V : Spin n → ℝ)
    (q : Profile n) (x : Spin n) :
    (∫ u, loopMaskedReward (((m:ℝ)+1)*δ) V (frozenManyEvent p δ α η m) (pack x q u)
      ∂boxes (((m:ℝ)+1)*δ) q) =
    consecutiveReward p V δ α η m (twice q) x x := by
  let T := ((m:ℝ)+1)*δ
  let F (w : Slots q → ℝ) := loopMaskedReward T V (frozenManyEvent p δ α η m) (pack x q (nest q w))
  have hm : Measurable F :=
    (loopMasked_meas _ _ (frozenMany_meas _ _ _ _ _)).comp ((pack_meas _ _).comp (nest_meas _))
  change (∫ u, F (flatten q u) ∂boxes T q) = _
  rw [← integral_map (flat_meas _).aemeasurable hm.aestronglyMeasurable,flat_law]
  unfold consecutiveReward
  rw [← integral_indicator (consecutiveMask_meas p δ α η m (twice q) x x)]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  have hm' := pack_mem_frozenMany q x w p δ α η m
  have hw : actionV T V (pack x q (nest q w)) = work V (site (twice q)) x T w := by
    unfold actionV work
    simp_rw [actual_pack_state]
    rfl
  by_cases h : w ∈ consecutiveMask p δ α η m (twice q) x x <;>
    simp [F,loopMaskedReward,hm',h,hw,T]

theorem consecutive_trace_sector (p : ℕ) (V : Spin n → ℝ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 ≤ δ) (α η : ℝ) (m j : ℕ) :
    maskedOriginalTerm (((m:ℝ)+1)*δ) Γ V (frozenManyEvent p δ α η m) j =
       (consecutiveGrade p V Γ δ α η m j).trace / (2:ℝ)^n := by
  rw [masked_original_term_exact V (by positivity) hΓ (frozenMany_meas _ _ _ _ _)]
  simp_rw [actualMany_cell,sum_product]
  unfold consecutiveGrade Matrix.trace
  simp only [Matrix.diag_apply,Matrix.sum_apply]
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [sum_div]
  have hz (q : Profile n) : finalSpin (site (twice q)) x = x := by
     rw [finalSpin,site_count,closed_iff]
     intro i
     simp [twice]
  rw [← sum_filter_add_sum_filter_not (s:=allCounts n j)
    (p:=fun d => finalSpin (site d) x=x) (f:=fun d => consecutiveMatrix p V Γ δ α η m d x x/(2:ℝ)^n)]
  have hzero : (∑ d ∈ (allCounts n j).filter (fun d => ¬ finalSpin (site d) x=x),
      consecutiveMatrix p V Γ δ α η m d x x/(2:ℝ)^n) = 0 := by
    apply sum_eq_zero
    intro d hd
    simp [consecutiveMatrix,(mem_filter.mp hd).2]
  rw [hzero,add_zero]
  apply sum_bij (fun q _ => twice q)
  · intro q hq
    exact mem_filter.mpr ⟨doubled hq,hz q⟩
  · intro q _ r _ he
    funext i
    have hi := congrFun he i
    unfold twice at hi
    omega
  · intro d hd
    obtain ⟨hk,hc⟩ := mem_filter.mp hd
    rw [finalSpin,site_count,closed_iff] at hc
    let q : Profile n := fun i => d i/2
    have hq : twice q=d := by
      funext i
      change 2*(d i/2)=d i
      have hi := hc i
      omega
    refine ⟨q,mem_profiles.mpr ?_,hq⟩
    rw [mul_sum]
    exact (congrArg (fun z : Profile n => ∑ i,z i) hq).trans (mem_counts.mp hk)
  · intro q hq
    simp only [consecutiveMatrix,Matrix.of_apply,hz q,if_true,profileFactor,symmetryFactor,twice]
    rw [← mul_sum]
    ring

theorem original_many_capped_trace (p : ℕ) (V : Spin n → ℝ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 ≤ δ) (α η : ℝ) (m K : ℕ) :
    (∑ j ∈ range K, maskedOriginalTerm (((m:ℝ)+1)*δ) Γ V (frozenManyEvent p δ α η m) j) =
       (∑ x : Spin n, ∑ j ∈ range K, gradedBlockChain (physicalOpenGrade p V Γ δ α η) (m+1) j x x) /
         (2:ℝ)^n := by
  simp_rw [consecutive_trace_sector p V hΓ hδ,consecutiveGrade_chain p V Γ hδ]
  rw [← sum_div]
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  exact sum_comm

#print axioms consecutiveGrade_chain
#print axioms original_many_capped_trace
end Paper3.OpenGlue

