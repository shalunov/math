import DDNativeChartCoordinates
import DDNativeChartVanishing
import DDNativeOldChart

set_option warningAsError true
open ToralAbC Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration

theorem chart_difference_succ_eq (T : Trees) (e : Tolerances) (n : ℕ)
    (x y : Torus) (hx : x ∉ actualBoundary T e n) (hy : y ∉ actualBoundary T e n)
    (hg : actualGridAddress T e (n+1) x = actualGridAddress T e (n+1) y) :
    physicalChart T e (n+1) x - physicalChart T e (n+1) y =
      physicalChart T e n x - physicalChart T e n y := by
  let G := (entryAt T e n).instruction.grid e
  let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
  let c := coordinateIndex p (physicalChart T e (n+1) x).1
  let r := coordinateIndex G.s (physicalChart T e (n+1) x).2
  let z : G.Box := (⟨c.val % G.k.val, Nat.mod_lt _ G.k.property⟩,r)
  let sheet := c.val/G.k.val
  let H := (phaseAt T e (n+1)).H (cut (bits T) (n+1))
  obtain ⟨u,v,hu,hv,hrx⟩ := coarse_chart_core_rep T e n x hx
  obtain ⟨U,V',hU,hV,hry⟩ := coarse_chart_core_rep T e n y hy
  have hc := physicalChart_succ_coarse_eq T e n x y hg
  have hc₁ := congrArg Prod.fst hc
  have hc₂ := congrArg Prod.snd hc
  change πT ⟨((c.val:ℝ)+u)/p.val,((r.val:ℝ)+v)/G.s.val⟩ =
    physicalChart T e (n+1) x at hrx
  change c = coordinateIndex p (physicalChart T e (n+1) y).1 at hc₁
  change r = coordinateIndex G.s (physicalChart T e (n+1) y).2 at hc₂
  rw [← hc₁, ← hc₂] at hry
  have he : (p.val : ℝ) = (G.k.val:ℝ)*G.a.q := Nat.cast_mul _ _
  rw [he] at hrx hry
  have hX : πT (shift ((sheet:ℝ)/G.a.q) (G.point z u v)) =
      physicalChart T e (n+1) x := (shifted_grid_of_packed G c r u v).symm.trans hrx
  have hY : πT (shift ((sheet:ℝ)/G.a.q) (G.point z U V')) =
      physicalChart T e (n+1) y := (shifted_grid_of_packed G c r U V').symm.trans hry
  have hXX := oldChart_next_chart_core T e n sheet z u v hu hv
  have hYY := oldChart_next_chart_core T e n sheet z U V' hU hV
  let zNew := (entryAt T e n).instruction.perm (cut (bits T) (n+1)) z
  let col := sheet + Twist.offset n G.a.q (z.1.val / (entryAt T e n).c.val)
  change physicalChart T e n (H.torus (πT (shift ((sheet:ℝ)/G.a.q) (G.point z u v)))) =
    πT (shift ((col:ℝ)/G.a.q) (G.point zNew u v)) at hXX
  change physicalChart T e n (H.torus (πT (shift ((sheet:ℝ)/G.a.q) (G.point z U V')))) =
    πT (shift ((col:ℝ)/G.a.q) (G.point zNew U V')) at hYY
  rw [hX,show H.torus (physicalChart T e (n+1) x) = x from H.torus.apply_symm_apply x] at hXX
  rw [hY,show H.torus (physicalChart T e (n+1) y) = y from H.torus.apply_symm_apply y] at hYY
  rw [← hX, ← hY,hXX,hYY]
  exact shifted_grid_pair_difference G _ _ _ _ _ _ _ _

theorem eq_of_eventually_same_chart_grid (T : Trees) (e : Tolerances) (x y : Torus)
    (hx : ∀ᶠ n in atTop, x ∉ actualBoundary T e n)
    (hy : ∀ᶠ n in atTop, y ∉ actualBoundary T e n)
    (hgrid : ∀ᶠ n in atTop, actualGridAddress T e n x = actualGridAddress T e n y) : x = y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.and (hy.and hgrid))
  let D (n : ℕ) := physicalChart T e n x - physicalChart T e n y
  have hc (n : ℕ) (hn : N ≤ n) : D n = D N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact (chart_difference_succ_eq T e n x y (hN n hn).1 (hN n hn).2.1
        (hN (n+1) (by omega)).2.2).trans ih
  have hh : Tendsto D atTop (𝓝 (D N)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hc n hn).symm
  have hz : D N = 0 := tendsto_nhds_unique hh (chart_difference_vanishes T e x y hgrid)
  exact ((phaseAt T e N).H (cut (bits T) N)).torus.symm.injective (sub_eq_zero.mp hz)

theorem actual_itinerary_injective_on_conull (T : Trees) (e : Tolerances) :
    ∃ S : Set Torus, MeasurableSet S ∧ (∀ᵐ x ∂area, x ∈ S) ∧
      Set.InjOn (torusItinerary T e) S := by
  obtain ⟨A,hA,hfull,hdec⟩ := actual_decoder_conull_grid_coincidence T e
  let B := ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, (actualBoundary T e n.val)ᶜ
  have hB (n : ℕ) : MeasurableSet (actualBoundary T e n) := by
    apply (MeasurableSet.iUnion fun i => ?_).preimage (physicalChart_mp T e (n+1)).measurable
    exact ((measurableSet_Ioc.prod measurableSet_Ioc).preimage
      torusCoordinates_mp.measurable).diff ((measurableSet_Icc.prod
      measurableSet_Icc).preimage torusCoordinates_mp.measurable)
  have hsum : (∑' n, area (actualBoundary T e n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (actualBoundary_measure_le T e))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (e.pos n).le)
      (e.sum.mul_left 4)]
    exact ENNReal.ofReal_ne_top
  have hEquiv (x : Torus) : x ∈ B ↔ ∀ᶠ n in atTop, x ∉ actualBoundary T e n := by
    rw [eventually_atTop]
    simp [B]
  refine ⟨A ∩ B,hA.inter (MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n : {n : ℕ // N ≤ n} => (hB n.val).compl),?_,?_⟩
  · filter_upwards [hfull, ae_eventually_notMem hsum] with x h₁ h₂
    exact ⟨h₁,(hEquiv x).mpr h₂⟩
  · intro x hx y hy h
    exact eq_of_eventually_same_chart_grid T e x y ((hEquiv x).mp hx.2)
      ((hEquiv y).mp hy.2) (hdec x hx.1 y hy.1 h)

#print axioms actual_itinerary_injective_on_conull
end ToralAbC.Nested.DualGauge.Native
