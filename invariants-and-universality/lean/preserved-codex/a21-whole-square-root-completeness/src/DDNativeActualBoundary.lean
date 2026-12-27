import DDNativeAdjacentLabel
import DDNativeBoundaryUnion
open ToralAbC MeasureTheory Set
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
noncomputable def tileOuter (p s : Pos) (i : Fin p.val × Fin s.val) : Set Torus :=
  torusCoordinates ⁻¹' (Ioc ((i.1.val : ℝ)/p.val) (((i.1.val : ℝ)+1)/p.val) ×ˢ
                         Ioc ((i.2.val : ℝ)/s.val) (((i.2.val : ℝ)+1)/s.val))
noncomputable def tileInner (p s : Pos) (ε : ℝ) (i : Fin p.val × Fin s.val) : Set Torus :=
  torusCoordinates ⁻¹' (Icc (((i.1.val : ℝ)+ε)/p.val) (((i.1.val : ℝ)+1-ε)/p.val) ×ˢ
                         Icc (((i.2.val : ℝ)+ε)/s.val) (((i.2.val : ℝ)+1-ε)/s.val))
theorem tileOuter_iff (p s : Pos) (i : Fin p.val × Fin s.val) (x : Torus) :
    x ∈ tileOuter p s i ↔ (coordinateIndex p x.1,coordinateIndex s x.2) = i := by
  change (_ < _ ∧ _ ≤ _) ∧ (_ < _ ∧ _ ≤ _) ↔ _
  rw [Prod.mk.injEq,coordinateIndex_iff,coordinateIndex_iff]
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (0:ℝ) < s.val := Nat.cast_pos.mpr s.property
  simp only [torusCoordinates,mem_Ioc,div_lt_iff₀ hp,div_lt_iff₀ hs,
    le_div_iff₀ hp,le_div_iff₀ hs]
  rfl
theorem tileOuter_pairwise (p s : Pos) :
    Pairwise (Function.onFun Disjoint (tileOuter p s)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  exact hab (((tileOuter_iff p s a x).mp ha).symm.trans ((tileOuter_iff p s b x).mp hb))
theorem full_tile_boundary (p s : Pos) (ε : ℝ) (he : 0 < ε) (hle : ε ≤ 1/4) :
    area (⋃ i, tileOuter p s i \ tileInner p s ε i) ≤ ENNReal.ofReal (4*ε) := by
  apply total_boundary_bound _ _ ε he.le
  · intro i
    exact (measurableSet_Ioc.prod measurableSet_Ioc).preimage torusCoordinates_mp.measurable
  · exact tileOuter_pairwise p s
  · intro i
    have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
    have hs : (0:ℝ) < s.val := Nat.cast_pos.mpr s.property
    have hi : (i.1.val : ℝ)+1 ≤ p.val := by exact_mod_cast i.1.isLt
    have hj : (i.2.val : ℝ)+1 ≤ s.val := by exact_mod_cast i.2.isLt
    have hpx : (i.1.val : ℝ)/p.val + 1/p.val ≤ 1 := by rw [←add_div,div_le_one hp]; exact hi
    have hsy : (i.2.val : ℝ)/s.val + 1/s.val ≤ 1 := by rw [←add_div,div_le_one hs]; exact hj
    have h := torus_area_inner ((i.1.val : ℝ)/p.val) ((i.2.val : ℝ)/s.val)
      (1/p.val) (1/s.val) ε (by positivity) (by positivity) he hle
      (by positivity) (by positivity) hpx hsy
    simp only [tileOuter,tileInner,area]
    rw [show (i.1.val : ℝ)/p.val+ε*(1/p.val) = ((i.1.val : ℝ)+ε)/p.val by ring,
      show (i.1.val : ℝ)/p.val+(1-ε)*(1/p.val) = ((i.1.val : ℝ)+1-ε)/p.val by ring,
      show (i.2.val : ℝ)/s.val+ε*(1/s.val) = ((i.2.val : ℝ)+ε)/s.val by ring,
      show (i.2.val : ℝ)/s.val+(1-ε)*(1/s.val) = ((i.2.val : ℝ)+1-ε)/s.val by ring,
      ← add_div, ← add_div] at h
    exact h
noncomputable def actualBoundary (T : Trees) (e : Tolerances) (n : ℕ) : Set Torus :=
  let G := (entryAt T e n).instruction.grid e
  let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
  physicalChart T e (n+1) ⁻¹' (⋃ i, tileOuter p G.s i \ tileInner p G.s G.ε i)
theorem actualBoundary_measure_le (T : Trees) (e : Tolerances) (n : ℕ) :
    area (actualBoundary T e n) ≤ ENNReal.ofReal (4 * e.ε n) := by
  let G := (entryAt T e n).instruction.grid e
  let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
  let U := ⋃ i, tileOuter p G.s i \ tileInner p G.s G.ε i
  have hU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    exact ((measurableSet_Ioc.prod measurableSet_Ioc).preimage
      torusCoordinates_mp.measurable).diff ((measurableSet_Icc.prod
        measurableSet_Icc).preimage torusCoordinates_mp.measurable)
  change area (physicalChart T e (n+1) ⁻¹' U) ≤ _
  rw [(physicalChart_mp T e (n+1)).measure_preimage hU.nullMeasurableSet]
  exact (full_tile_boundary p G.s G.ε G.pos (min_le_right _ _)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
#print axioms actualBoundary_measure_le
#print axioms full_tile_boundary
end ToralAbC.Nested.DualGauge.Native

