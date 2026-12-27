import DDNativePhysicalGridReadout
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift

theorem old_stage_orbit_in_next_chart (T : Trees) (e : Tolerances) (n : ℕ) (i : ℤ) (x : V) :
    let H := ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
    ((stageLift T e n).torus ^ i) (H (πT x)) =
      H (πT (shift ((i : ℝ)*(angleAt T e n).val) x)) := by
  intro H
  have he : (stageLift T e n).torus =
      (conjugate ((phaseAt T e (n+1)).H (cut (bits T) (n+1))) (angleAt T e n).val).torus := by
    apply Homeomorph.ext
    intro y
    obtain ⟨v,rfl⟩ := quotientT.surjective y
    rw [phase_next_H]
    let h := ((route T e).step e n).h (cut (bits T) (n+1))
    let g := (phaseAt T e n).H (cut (bits T) n)
    change down (conjugate g (angleAt T e n).val).up (πT v) =
      down (conjugate (g.comp h) (angleAt T e n).val).up (πT v)
    exact congrArg (fun f : V → V => down f (πT v))
      (conjugate_eq g h _ (((alternate T).kernels e n _).1.1)).1.symm
  have hs : SemiconjBy H (rotation (angleAt T e n).val).torus (stageLift T e n).torus := by
    have hstage : (stageLift T e n).torus = H * ((rotation (angleAt T e n).val).torus * H⁻¹) := by
      apply Homeomorph.ext
      intro y
      rw [he,conjugate,lift_torus_comp,lift_torus_comp]
      rfl
    rw [hstage]
    show _ = _
    group
  have hd := congrArg (fun f : Torus ≃ₜ Torus => f (πT x)) (hs.zpow_right i).eq
  simp only [Homeomorph.mul_apply] at hd
  rw [← hd,torus_rotation_zpow]

theorem grid_drift_projection (G : Grid) (c : ℕ) (z : G.Box) (u v δ : ℝ) (i : ℤ) :
    πT (shift ((i : ℝ)*(G.a.val+δ))
        (shift ((c:ℝ)/G.a.q) (G.point z u v))) =
      πT (shift ((turnColumn G.a c i : ℝ)/G.a.q)
        (G.point z (u + (i : ℝ)*δ*G.width) v)) := by
  have hG : G.width ≠ 0 := G.width_pos.ne'
  have hop : G.point z (u + (i : ℝ)*δ*G.width) v = shift ((i : ℝ)*δ) (G.point z u v) := by
    apply Prod.ext
    · simp only [Grid.point,Grid.pt,shift,Prod.fst_add]
      field_simp
      ring
    · simp [Grid.point,Grid.pt,shift]
  rw [hop]
  have hr := shift_grid_projection G.a c i 0 (0:ℝ)
  have hh := congrArg Prod.fst hr
  simp only [πT,shift,Prod.fst_add,add_zero] at hh
  apply Prod.ext
  · simp only [πT,shift,Prod.fst_add]
    repeat rw [AddCircle.coe_add]
    rw [show (i:ℝ)*(G.a.val+δ) = (i:ℝ)*G.a.val+i*δ by ring,AddCircle.coe_add]
    rw [AddCircle.coe_add] at hh
    convert congrArg (fun y : C => ((G.point z u v).1 : C) + (↑((i : ℝ)*δ) + y)) hh using 1 <;> abel
  · simp [πT,shift]

theorem old_label_next_chart_core (T : Trees) (e : Tolerances) (n c : ℕ)
    (z : ((entryAt T e n).instruction.grid e).Box) (u v : ℝ)
    (hu : ((entryAt T e n).instruction.grid e).inner u)
    (hv : ((entryAt T e n).instruction.grid e).inner v) :
    let G := (entryAt T e n).instruction.grid e
    let q := (angleAt T e n).q
    let z' := (entryAt T e n).instruction.perm (cut (bits T) (n+1)) z
    let col := c+Twist.offset n q (z.1.val / (entryAt T e n).c.val)
    let oldC : Fin q := ⟨col%q,Nat.mod_lt _ (angleAt T e n).pos⟩
    let oldR : Fin (phaseAt T e n).s.val := rowLabel (d:=(entryAt T e n).ratio.val) z'
    physicalLabel T e n (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
        (πT (shift ((c:ℝ)/q) (G.point z u v)))) =
      labelFromGrid T e n oldC oldR := by
  intro G q z' col oldC oldR
  rw [phase_next_H,lift_torus_comp]
  have hc := (((alternate T).kernels e n (cut (bits T) (n+1))).1.2 c z u v hu hv)
  change (((route T e).step e n).h (cut (bits T) (n+1))).torus
    (πT (shift ((c : ℝ)/q) (G.point z u v))) =
      πT (shift (((c : ℝ)+Twist.offset n q (z.1.val/(entryAt T e n).c.val))/q) (G.point z' u v)) at hc
  rw [hc,← Nat.cast_add]
  have hp := G.pos
  have hU : 0 < u := lt_of_lt_of_le hp hu.1
  have hU' : u ≤ 1 := hu.2.trans (by linarith)
  have hV : 0 < v := lt_of_lt_of_le hp hv.1
  have hV' : v ≤ 1 := hv.2.trans (by linarith)
  exact physicalLabel_shifted_inner T e n col z' u v hU hU' hV hV'

theorem actual_adjacent_label_same_for_drift_core (T : Trees) (e : Tolerances) (n c : ℕ)
    (z : ((entryAt T e n).instruction.grid e).Box) (u v : ℝ) (i : ℤ)
    (hu : ((entryAt T e n).instruction.grid e).inner u)
    (hv : ((entryAt T e n).instruction.grid e).inner v)
    (hd : ((entryAt T e n).instruction.grid e).inner
      (u+(i : ℝ)*((angleAt T e (n+1)).val-(angleAt T e n).val)*
        ((entryAt T e n).instruction.grid e).width)) :
    let G := (entryAt T e n).instruction.grid e
    let H := ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
    let x := H (πT (shift ((c : ℝ)/(angleAt T e n).q) (G.point z u v)))
    physicalLabel T e n (((stageLift T e n).torus^i) x) =
      physicalLabel T e n (((stageLift T e (n+1)).torus^i) x) := by
  intro G H x
  dsimp only [x]
  rw [old_stage_orbit_in_next_chart,stage_orbit_on_plane]
  have h0 := grid_drift_projection G c z u v 0 i
  simp only [add_zero,mul_zero,zero_mul] at h0
  have h1 := grid_drift_projection G c z u v ((angleAt T e (n+1)).val-(angleAt T e n).val) i
  have hA : G.a.val = (angleAt T e n).val := rfl
  have hQ : G.a.q = (angleAt T e n).q := rfl
  rw [hA,hQ] at h0 h1
  rw [show (angleAt T e n).val + ((angleAt T e (n+1)).val - (angleAt T e n).val) =
    (angleAt T e (n+1)).val by ring] at h1
  rw [h0,h1]
  exact (old_label_next_chart_core T e n (turnColumn G.a c i) z u v hu hv).trans
    (old_label_next_chart_core T e n (turnColumn G.a c i) z _ v hd hv).symm

theorem actual_drift_normalized (T : Trees) (e : Tolerances) (n : ℕ) (i : ℤ) :
    (i : ℝ)*((angleAt T e (n+1)).val-(angleAt T e n).val)*
        ((entryAt T e n).instruction.grid e).width =
      (i : ℝ)/((copies T e n : ℝ)*(angleAt T e n).q) := by
  have h := (route T e).rational_update e n
  change (angleAt T e (n+1)).val = (angleAt T e n).val +
    1/((((route T e).step e n).k.val : ℝ)*copies T e n*(angleAt T e n).q^2) at h
  rw [h]
  have hW : ((entryAt T e n).instruction.grid e).width =
      (((route T e).step e n).k.val : ℝ)*(angleAt T e n).q := rfl
  rw [hW]
  have hk : (((route T e).step e n).k.val : ℝ) ≠ 0 := by exact_mod_cast ((route T e).step e n).k.property.ne'
  have hq : ((angleAt T e n).q : ℝ) ≠ 0 := by exact_mod_cast (angleAt T e n).pos.ne'
  have hl : (copies T e n : ℝ) ≠ 0 := by
    exact_mod_cast ((route T e).ell e n).property.ne'
  field_simp
  ring

theorem actual_adjacent_label_uniform_window (T : Trees) (e : Tolerances) (n c K : ℕ)
    (z : ((entryAt T e n).instruction.grid e).Box) (u v : ℝ)
    (hx₀ : ((entryAt T e n).instruction.grid e).ε +
      (K : ℝ)/((copies T e n : ℝ)*(angleAt T e n).q) ≤ u)
    (hx₁ : u ≤ 1-((entryAt T e n).instruction.grid e).ε -
      (K : ℝ)/((copies T e n : ℝ)*(angleAt T e n).q))
    (hv : ((entryAt T e n).instruction.grid e).inner v) :
    let G := (entryAt T e n).instruction.grid e
    let H := ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
    let x := H (πT (shift ((c : ℝ)/(angleAt T e n).q) (G.point z u v)))
    ∀ i : ℤ, i.natAbs ≤ K →
    physicalLabel T e n (((stageLift T e n).torus^i) x) =
      physicalLabel T e n (((stageLift T e (n+1)).torus^i) x) := by
  intro G H x i hi
  have hl : (0:ℝ) < copies T e n := by exact_mod_cast ((route T e).ell e n).property
  have hq : (0:ℝ) < (angleAt T e n).q := by exact_mod_cast (angleAt T e n).pos
  let D : ℝ := (copies T e n : ℝ)*(angleAt T e n).q
  have hD : 0 < D := mul_pos hl hq
  have hK : (0:ℝ) ≤ K/D := div_nonneg (by positivity) hD.le
  have hi₀ : -(K : ℝ) ≤ i := by exact_mod_cast (show -(K : ℤ) ≤ i by omega)
  have hi₁ : (i : ℝ) ≤ K := by exact_mod_cast (show i ≤ (K : ℤ) by omega)
  have hlow := div_le_div_of_nonneg_right hi₀ hD.le
  have hup := div_le_div_of_nonneg_right hi₁ hD.le
  rw [neg_div] at hlow
  apply actual_adjacent_label_same_for_drift_core
  · exact ⟨by linarith,by linarith⟩
  · exact hv
  · unfold Grid.inner
    rw [actual_drift_normalized]
    dsimp only [D] at hlow hup
    exact ⟨by linarith,by linarith⟩

#print axioms actual_adjacent_label_uniform_window
end ToralAbC.Nested.DualGauge.Native
