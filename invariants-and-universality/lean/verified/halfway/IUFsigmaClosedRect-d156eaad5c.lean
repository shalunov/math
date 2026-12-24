import IUFsigmaFusionGeom
import IUPrintedEgglestonSplittingSelfRectangleStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

namespace ClosedNullFusion
variable {F : Set (Cantor×Cantor)} {budget : ℕ→ℝ≥0∞} (B : ClosedNullFusion F budget)

def edgeLoss (n : ℕ) (k : ClosedNullLevel (n+1)) : Set Cantor :=
  SDiff.sdiff (dyadicVerticalSection F (B.rooms n k.1).anchor)
    (dyadicVerticalSection F (B.rooms (n+1) k).anchor)

theorem edgeLoss_bound (n : ℕ) (k : ClosedNullLevel (n+1)) :
    fairHaar (B.edgeLoss n k)≤budget n := by
  rcases k with ⟨w,b⟩
  exact (B.rooms n w).tight _ (B.rooms n w).anchor_mem _
    (B.bag_down n w b (B.rooms (n+1) (w,b)).anchor_mem)

def lost : Set Cantor := ⋃ n,⋃ k : ClosedNullLevel (n+1), B.edgeLoss n k

theorem lost_mass :
    fairHaar B.lost≤∑' n,(2:ℝ≥0∞)^(n+1)*budget n := by
  have stage (n : ℕ) : fairHaar (⋃ k : ClosedNullLevel (n+1),B.edgeLoss n k)≤
      (2:ℝ≥0∞)^(n+1)*budget n := by
    apply (measure_iUnion_le (B.edgeLoss n)).trans
    rw [tsum_fintype]
    calc
      ∑ k : ClosedNullLevel (n+1),fairHaar (B.edgeLoss n k)
          ≤ ∑ _k : ClosedNullLevel (n+1),budget n := Finset.sum_le_sum fun k _=>B.edgeLoss_bound n k
      _ = (2:ℝ≥0∞)^(n+1)*budget n := by
        simp only [Finset.sum_const,Finset.card_univ,closedNullLevel_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (measure_iUnion_le (fun n=>⋃ k : ClosedNullLevel (n+1),B.edgeLoss n k)).trans
    (ENNReal.tsum_le_tsum stage)

theorem root_subset_core_union_lost :
    dyadicVerticalSection F (B.rooms 0 PUnit.unit).anchor⊆B.core∪B.lost := by
  intro y hy
  by_cases hl : y∈B.lost
  · exact Or.inr hl
  apply Or.inl
  have keep (n : ℕ) : ∀ k,y∈dyadicVerticalSection F (B.rooms n k).anchor := by
    induction n with
    | zero => rintro ⟨⟩; exact hy
    | succ n ih =>
      intro k
      by_contra hn
      exact hl (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨k,ih k.1,hn⟩⟩)
  exact mem_iInter.2 fun n=>mem_iInter.2 (keep n)

theorem core_pos (ε : ℝ≥0∞)
    (rootMass : ε≤fairHaar (dyadicVerticalSection F (B.rooms 0 PUnit.unit).anchor))
    (small : (∑' n,(2:ℝ≥0∞)^(n+1)*budget n)<ε) :
    0<fairHaar B.core := by
  by_contra! nonpos
  have zero : fairHaar B.core=0 := nonpos.antisymm zero_le
  have sum := measure_union_le (μ:=fairHaar) B.core B.lost
  rw [zero,zero_add] at sum
  exact small.not_ge (rootMass.trans
    ((measure_mono B.root_subset_core_union_lost).trans (sum.trans B.lost_mass)))

end ClosedNullFusion

def closedNullEdgeBudget (ε : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ε*((2:ℝ≥0∞)⁻¹)^(2*n+3)

theorem closedNullEdgeBudget_pos {ε : ℝ≥0∞} (hε : 0<ε) (n : ℕ) :
    0<closedNullEdgeBudget ε n :=
  ENNReal.mul_pos hε.ne' (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by norm_num))) 

theorem closedNullEdgeBudget_sum_lt {ε : ℝ≥0∞} (hε : 0<ε) (fin : ε≠∞) :
    (∑' n,(2:ℝ≥0∞)^(n+1)*closedNullEdgeBudget ε n)<ε := by
  let p := (2:ℝ≥0∞)⁻¹
  have pair (n : ℕ) : (2:ℝ≥0∞)^(n+1)*p^(n+1)=1 := by
    dsimp [p]
    rw [←ENNReal.inv_pow,ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
  have one (n : ℕ) : (2:ℝ≥0∞)^(n+1)*closedNullEdgeBudget ε n = (ε*p^2)*p^n := by
    have hpow : p^(2*n+3)=p^(n+1)*p^(n+2) := by
      rw [← pow_add]
      congr 1
      omega
    change (2:ℝ≥0∞)^(n+1)*(ε*p^(2*n+3))=(ε*p^2)*p^n
    rw [hpow,pow_add p n 2]
    calc
      (2:ℝ≥0∞)^(n+1)*(ε*(p^(n+1)*(p^n*p^2))) =
          ((2:ℝ≥0∞)^(n+1)*p^(n+1))*((ε*p^2)*p^n) := by ac_rfl
      _ = (ε*p^2)*p^n := by rw [pair,one_mul]
  simp only [one,ENNReal.tsum_mul_left,p,ENNReal.tsum_geometric_two]
  have cancel : p*2=1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have quarter : p^2*2=p := by rw [pow_two,mul_assoc,cancel,mul_one]
  change (ε*p^2)*2<ε
  rw [mul_assoc,quarter,mul_comm]
  simpa only [one_mul] using (ENNReal.mul_lt_mul_iff_left hε.ne' fin).2 (ENNReal.inv_lt_one.2 (show (1:ℝ≥0∞)<2 by norm_num))

theorem closedNull_closed_rect_of_uncountable_positive
    {F : Set (Cantor×Cantor)} (hF : IsClosed F)
    (unc : ¬{x | 0<fairHaar (dyadicVerticalSection F x)}.Countable) :
    ∃ A B : Set Cantor,Perfect A ∧ A.Nonempty ∧ IsClosed B ∧ 0<fairHaar B ∧ A×ˢB⊆F := by
  let Q (n : ℕ) := {x : Cantor | dyadicBudget n≤fairHaar.real (dyadicVerticalSection F x)}
  have cover : {x | 0<fairHaar (dyadicVerticalSection F x)}⊆⋃ n,Q n := by
    intro x hx
    have p : 0<fairHaar.real (dyadicVerticalSection F x) :=
      ENNReal.toReal_pos (ne_of_gt hx) (measure_ne_top _ _)
    obtain ⟨n,hn⟩ := (dyadicBudget_tendsto.eventually (Iio_mem_nhds p)).exists
    exact mem_iUnion.2 ⟨n,hn.le⟩
  have big : ∃ n,¬(Q n).Countable := by
    by_contra! h
    exact unc ((Set.countable_iUnion h).mono cover)
  obtain ⟨n,hn⟩ := big
  let ε := ENNReal.ofReal (dyadicBudget n)
  have pε : 0<ε := ENNReal.ofReal_pos.2 (dyadicBudget_pos n)
  have fε : ε≠∞ := ENNReal.ofReal_ne_top
  let d := closedNullEdgeBudget ε
  have hp (m : ℕ) : 0<d m := closedNullEdgeBudget_pos pε m
  obtain ⟨R,hR⟩ := closedNull_room_root hF (Q n) hn (hp 0)
  obtain ⟨G,hG⟩ := closedNull_build_fusion hF d hp R
  have hr : ε≤fairHaar (dyadicVerticalSection F (G.rooms 0 PUnit.unit).anchor) := by
    rw [hG]
    have hh := ENNReal.ofReal_le_ofReal (show dyadicBudget n≤fairHaar.real (dyadicVerticalSection F R.anchor) from hR R.anchor_mem)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  exact ⟨G.limit,G.core,G.limit_perfect,G.limit_nonempty,G.core_closed hF,
    G.core_pos ε hr (closedNullEdgeBudget_sum_lt pε fε),G.limit_core_rect hF⟩

/-- Literal section ideal ctbl ⊗ E: the parameters whose sections are
outside the sigma ideal generated by compact null sets form a
countable set. -/
def InCountableCompactNullProductIdeal (G : Set (Cantor×Cantor)) : Prop :=
  {x | ¬InCompactNullSigmaIdeal (dyadicVerticalSection G x)}.Countable

def IsCantorPlaneFσ (G : Set (Cantor×Cantor)) : Prop :=
  ∃ C : ℕ→Set (Cantor×Cantor), (∀ n,IsClosed (C n)) ∧ G=⋃ n,C n

theorem closedNull_Fsigma_outside_product_ideal
    {G : Set (Cantor×Cantor)} (hG : IsCantorPlaneFσ G) (outside : ¬InCountableCompactNullProductIdeal G) :
    ∃ A B : Set Cantor,Perfect A ∧ A.Nonempty ∧ MeasurableSet A ∧ MeasurableSet B ∧
      0<fairHaar B ∧ A×ˢB⊆G := by
  obtain ⟨C,hC,eq⟩ := hG
  let P (n : ℕ) := {x | 0<fairHaar (dyadicVerticalSection (C n) x)}
  have big : ∃ n,¬(P n).Countable := by
    by_contra! all
    apply outside
    apply (Set.countable_iUnion all).mono
    intro x hx
    by_contra hn
    apply hx
    refine ⟨fun n=>dyadicVerticalSection (C n) x,fun n=>⟨(closedNull_vertical_closed (hC n) x).isCompact,?_⟩,?_⟩
    · have zz : ¬x∈P n := fun h=>hn (mem_iUnion.2 ⟨n,h⟩)
      exact le_antisymm (le_of_not_gt zz) zero_le
    · intro y hy
      change (x,y)∈G at hy
      rw [eq] at hy
      obtain ⟨n,hy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨n,hy⟩
  obtain ⟨n,hn⟩ := big
  obtain ⟨A,B,hA,ne,hB,hp,inside⟩ := closedNull_closed_rect_of_uncountable_positive (hC n) hn
  exact ⟨A,B,hA,ne,hA.closed.measurableSet,hB.measurableSet,hp,
    inside.trans (eq.symm ▸ subset_iUnion C n)⟩

#print axioms closedNullEdgeBudget_sum_lt
#print axioms closedNull_closed_rect_of_uncountable_positive
#print axioms closedNull_Fsigma_outside_product_ideal
end
end InvariantsUniversality.Chapter4.Eggleston
