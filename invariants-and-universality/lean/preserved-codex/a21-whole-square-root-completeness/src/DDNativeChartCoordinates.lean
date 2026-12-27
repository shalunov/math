import DDNativeGridCoarsen
import DDNativeLongMargin
set_option warningAsError true
open ToralAbC Set
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration

theorem circle_index_rep (p : Pos) (x : Circle) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      (((((coordinateIndex p x).val : ℝ)+u)/p.val : ℝ) : Circle) = x := by
  let c := coordinateIndex p x
  let u := circleCoordinate x*p.val-c.val
  have h := (coordinateIndex_iff p x c).mp rfl
  refine ⟨u,sub_pos.mpr h.1,sub_le_iff_le_add.mpr (by simpa only [add_comm] using h.2),?_⟩
  have he : ((c.val : ℝ)+u)/p.val = circleCoordinate x := by
    dsimp only [u]
    field_simp [show (p.val : ℝ) ≠ 0 by exact_mod_cast p.property.ne']
    ring
  rw [he]
  exact AddCircle.coe_equivIoc

theorem coarse_chart_core_rep (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus)
    (hx : x ∉ actualBoundary T e n) :
    let G := (entryAt T e n).instruction.grid e
    let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
    let c := coordinateIndex p (physicalChart T e (n+1) x).1
    let r := coordinateIndex G.s (physicalChart T e (n+1) x).2
    ∃ u v : ℝ, G.inner u ∧ G.inner v ∧
      πT ⟨((c.val : ℝ)+u)/p.val,((r.val : ℝ)+v)/G.s.val⟩ = physicalChart T e (n+1) x := by
  intro G p c r
  obtain ⟨u,hu,hu',hU⟩ := circle_index_rep p (physicalChart T e (n+1) x).1
  obtain ⟨v,hv,hv',hV⟩ := circle_index_rep G.s (physicalChart T e (n+1) x).2
  have hraw : πT ⟨((c.val : ℝ)+u)/p.val,((r.val : ℝ)+v)/G.s.val⟩ =
      physicalChart T e (n+1) x := Prod.ext hU hV
  let H := (phaseAt T e (n+1)).H (cut (bits T) (n+1))
  have hrep : H.torus (πT ⟨((c.val : ℝ)+u)/p.val,((r.val : ℝ)+v)/G.s.val⟩) = x := by
    rw [hraw]
    exact H.torus.apply_symm_apply x
  have hB : x ∉ longBoundary T e n G.ε := hx
  rw [← hrep] at hB
  exact ⟨u,v,(longBoundary_core T e n G.ε c r u v hu hu' hv hv' hB).1,
    (longBoundary_core T e n G.ε c r u v hu hu' hv hv' hB).2, hraw⟩

theorem shifted_grid_of_packed (G : Grid) (c : Fin (G.k.val*G.a.q))
    (r : Fin G.s.val) (u v : ℝ) :
    let z : G.Box := (⟨c.val % G.k.val, Nat.mod_lt _ G.k.property⟩,r)
    πT ⟨((c.val : ℝ)+u)/(G.k.val*G.a.q),((r.val : ℝ)+v)/G.s.val⟩ =
      πT (shift (((c.val/G.k.val : ℕ) : ℝ)/G.a.q) (G.point z u v)) := by
  intro z
  apply Prod.ext
  · simp only [πT,shift,Grid.point,Grid.pt,Prod.fst_add,Grid.width]
    congr 1
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.div_add_mod c.val G.k.val)
    push_cast at h
    change ((c.val : ℝ)+u)/((G.k.val:ℝ)*G.a.q) =
      ((((c.val % G.k.val : ℕ) : ℝ)+u)/((G.k.val:ℝ)*G.a.q))+
        (((c.val/G.k.val : ℕ) : ℝ)/G.a.q)
    field_simp [show (G.k.val:ℝ) ≠ 0 by exact_mod_cast G.k.property.ne',
      show (G.a.q:ℝ) ≠ 0 by exact_mod_cast G.a.pos.ne']
    nlinarith
  · simp [πT,shift,Grid.point,Grid.pt,z]

theorem shifted_grid_pair_difference (G : Grid)
    (z z' : G.Box) (a b u v U V' : ℝ) :
    πT (shift a (G.point z u v)) - πT (shift a (G.point z U V')) =
      πT (shift b (G.point z' u v)) - πT (shift b (G.point z' U V')) := by
  apply Prod.ext
  · simp only [Prod.fst_sub,πT,shift,Grid.point,Grid.pt,Prod.fst_add,← AddCircle.coe_sub]
    congr 1
    ring
  · simp only [Prod.snd_sub,πT,shift,Grid.point,Grid.pt,Prod.snd_add,add_zero,← AddCircle.coe_sub]
    congr 1
    ring

#print axioms shifted_grid_pair_difference
end ToralAbC.Nested.DualGauge.Native
