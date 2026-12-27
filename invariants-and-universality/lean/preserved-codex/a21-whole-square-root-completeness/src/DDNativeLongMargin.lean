import DDNativeLongSpacer
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift
open ToralAbC.Nested.Descent.Shift.Paired.Native
noncomputable def longBoundary (T : Trees) (e : Tolerances) (n : ℕ) (η : ℝ) : Set Torus :=
  let G := (entryAt T e n).instruction.grid e
  let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
  physicalChart T e (n+1) ⁻¹' (⋃ i, tileOuter p G.s i \ tileInner p G.s η i)
theorem longBoundary_measure_le (T : Trees) (e : Tolerances) (n : ℕ) (η : ℝ) (hη : 0 < η) :
    area (longBoundary T e n η) ≤ ENNReal.ofReal (4 * η) := by
  let G := (entryAt T e n).instruction.grid e
  let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
  let U := ⋃ i, tileOuter p G.s i \ tileInner p G.s η i
  have hU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    exact ((measurableSet_Ioc.prod measurableSet_Ioc).preimage
      torusCoordinates_mp.measurable).diff ((measurableSet_Icc.prod
        measurableSet_Icc).preimage torusCoordinates_mp.measurable)
  change area (physicalChart T e (n+1) ⁻¹' U) ≤ _
  rw [(physicalChart_mp T e (n+1)).measure_preimage hU.nullMeasurableSet]
  by_cases hle : η ≤ 1/4
  · exact full_tile_boundary p G.s η hη hle
  · have hu : area U ≤ 1 := (measure_mono (subset_univ U)).trans (by simp)
    exact hu.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))

theorem longBoundary_core (T : Trees) (e : Tolerances) (n : ℕ) (η : ℝ) :
    let G := (entryAt T e n).instruction.grid e
    let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
    ∀ (c : Fin p.val) (r : Fin G.s.val) (u v : ℝ)
      (_ : 0 < u) (_ : u ≤ 1) (_ : 0 < v) (_ : v ≤ 1),
      let raw := πT ⟨((c.val : ℝ)+u)/p.val,((r.val : ℝ)+v)/G.s.val⟩
      let x := (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus raw)
      x ∉ longBoundary T e n η → (η ≤ u ∧ u ≤ 1-η) ∧ (η ≤ v ∧ v ≤ 1-η) := by
  intro G p c r u v hu hu' hv hv' raw x hx
  have ht : physicalChart T e (n+1) x = raw :=
    ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus.symm_apply_apply raw
  have hco : raw ∈ tileOuter p G.s (c,r) := by
    rw [tileOuter_iff]
    dsimp only [raw,πT]
    rw [coordinateIndex_of_grid p c u hu hu',coordinateIndex_of_grid G.s r v hv hv']
  have hci : raw ∈ tileInner p G.s η (c,r) := by
    by_contra hn
    apply hx
    change physicalChart T e (n+1) x ∈ ⋃ i, tileOuter p G.s i \ tileInner p G.s η i
    rw [ht]
    exact mem_iUnion.mpr ⟨(c,r),hco,hn⟩
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (0:ℝ) < G.s.val := Nat.cast_pos.mpr G.s.property
  change (((c.val : ℝ)+η)/p.val ≤ circleCoordinate (↑(((c.val : ℝ)+u)/p.val) : Circle) ∧
    circleCoordinate (↑(((c.val : ℝ)+u)/p.val) : Circle) ≤ ((c.val : ℝ)+1-η)/p.val) ∧
    (((r.val : ℝ)+η)/G.s.val ≤ circleCoordinate (↑(((r.val : ℝ)+v)/G.s.val) : Circle) ∧
    circleCoordinate (↑(((r.val : ℝ)+v)/G.s.val) : Circle) ≤ ((r.val : ℝ)+1-η)/G.s.val) at hci
  rw [circleCoordinate_of_grid p c u hu hu',circleCoordinate_of_grid G.s r v hv hv'] at hci
  simp only [div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hs] at hci
  exact ⟨⟨by linarith [hci.1.1],by linarith [hci.1.2]⟩,⟨by linarith [hci.2.1],by linarith [hci.2.2]⟩⟩

theorem privateNextOrbit_longCore (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ) (η : ℝ)
    (ht : t < copies T e n*(angleAt T e n).q) (u v : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hx : privateNextOrbit T e n z j i t u v ∉ longBoundary T e n η) :
    (η ≤ ((t+u)/(copies T e n*(angleAt T e n).q)) ∧
      ((t+u)/(copies T e n*(angleAt T e n).q)) ≤ 1-η) ∧ (η ≤ v ∧ v ≤ 1-η) := by
  let G := (entryAt T e n).instruction.grid e
  let a := angleAt T e n
  let k := G.k.val
  let W := copies T e n*a.q
  let P := a.p*(k*W)+1
  let Q := k*W*a.q
  let z' := (atSite T e n z).val
  let m := k*W*i+z'*W+t
  let sheet := (m*a.p+i)%a.q
  let p : Pos := ⟨k*a.q,Nat.mul_pos G.k.property a.pos⟩
  have hz : z' < k := (atSite T e n z).isLt
  have hm : sheet < a.q := Nat.mod_lt _ a.pos
  let c : Fin p.val := ⟨sheet*k+z',by
    have hb := digit_bound hm hz
    simpa only [p,Nat.mul_comm k a.q] using hb⟩
  let u' : ℝ := (t+u)/W
  have hW : (0:ℝ) < W := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  have hU : 0 < u' := div_pos (by positivity) hW
  have hU' : u' ≤ 1 := by
    have ht' : (t:ℝ)+1 ≤ W := by exact_mod_cast ht
    dsimp only [u']
    rw [div_le_one hW]
    linarith
  have hr := torus_horizontal_address k (copies T e n) a.q a.p i z' t hz ht a.pos u
  have he : πT (⟨(m : ℝ)*(P/Q)+u/Q, ((atRow T e n j).val+v)/G.s.val⟩ : V) =
      πT ⟨((c.val : ℝ)+u')/p.val,((atRow T e n j).val+v)/G.s.val⟩ := by
    apply Prod.ext
    · simp only [πT]
      change (((m : ℝ)*((P : ℝ)/Q)+u/Q : ℝ) : AddCircle (1:ℝ)) = _ at hr
      rw [hr]
      congr 1
      change (sheet : ℝ)/a.q+((z' : ℝ)+u')/(k*a.q) =
        ((((sheet*k+z' : ℕ) : ℝ)+u')/((k*a.q : ℕ) : ℝ))
      push_cast
      have hq : (a.q : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
      have hk : (k : ℝ) ≠ 0 := by exact_mod_cast G.k.property.ne'
      field_simp
      rw [add_assoc]
    · rfl
  rw [privateNextOrbit_in_chart] at hx
  rw [he] at hx
  have h := longBoundary_core T e n η c (atRow T e n j) u' v hU hU' hv hv' hx
  simpa only [u',W,Nat.cast_mul] using h

theorem exists_long_address (T : Trees) (e : Tolerances) (n K : ℕ) (x : Torus)
    (hx : x ∉ longSpacer T e n K) :
    ∃ (i : Fin (angleAt T e n).q) (d : Fin (Twist.blocks n (angleAt T e n).q))
      (b : Fin (actual T e n).c.val) (j : Row T (n+1))
      (t : ℕ) (u v : ℝ),
      0 < u ∧ u ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧
      (angleAt T e n).q+K ≤ t ∧ t+((angleAt T e n).q+K) < copies T e n*(angleAt T e n).q ∧
      privateNextOrbit T e n (finCongr (actual T e n).columns (finProdFinEquiv (d,b)))
        j i.val t u v = x := by
  let G := (entryAt T e n).instruction.grid e
  let a := angleAt T e n
  let A := angleAt T e (n+1)
  let B := actual T e n
  let l := copies T e n
  let W := l*a.q
  let raw := physicalChart T e (n+1) x
  let c := coordinateIndex ⟨A.q,A.pos⟩ raw.1
  let r := coordinateIndex (phaseAt T e (n+1)).s raw.2
  let u : ℝ := circleCoordinate raw.1*A.q-c.val
  let v : ℝ := circleCoordinate raw.2*(phaseAt T e (n+1)).s.val-r.val
  have hu0 := (coordinateIndex_iff ⟨A.q,A.pos⟩ raw.1 c).mp rfl
  have hv0 := (coordinateIndex_iff (phaseAt T e (n+1)).s raw.2 r).mp rfl
  have hu : 0 < u := sub_pos.mpr hu0.1
  have hu' : u ≤ 1 := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hu0.2)
  have hv : 0 < v := sub_pos.mpr hv0.1
  have hv' : v ≤ 1 := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hv0.2)
  let m := Decoration.j A c.val
  have hm := (j_spec A c.val).1
  have hrot : (A.p*m)%A.q = c.val := by
    have hh : (A.p*m)%A.q = c.val%A.q := (j_spec A c.val).2
    exact hh.trans (Nat.mod_eq_of_lt c.isLt)
  obtain ⟨hQ,hP⟩ := phase_next_qp T e n
  have hC : (entryAt T e n).c.val = B.c.val := congrArg (fun D => D.c.val) (actual_entry T e n)
  have hK : G.k.val = Twist.blocks n a.q * B.c.val := by
    change Twist.blocks n a.q*(entryAt T e n).c.val = _
    rw [hC]
  have hm' : m < a.q*(Twist.blocks n a.q*(B.c.val*W)) := by
    have hq : A.q = (G.k.val*W)*a.q := hQ
    rw [hK] at hq
    rw [show a.q*(Twist.blocks n a.q*(B.c.val*W)) = A.q by rw [hq]; ring]
    exact hm
  obtain ⟨i,d,b,t,ht⟩ := unpack_time hm'
  let z := finCongr B.columns (finProdFinEquiv (d,b))
  let j := (atRow T e n).symm ((finCongr (phase_next_rows T e n)) r)
  have hZ : (atSite T e n z).val = d.val*B.c.val+b.val := by
    change (finProdFinEquiv (d,b)).val = _
    rw [finProdFinEquiv_apply_val]
    ac_rfl
  have hJ : (atRow T e n j).val = r.val := by
    exact congrArg Fin.val ((atRow T e n).apply_symm_apply ((finCongr (phase_next_rows T e n)) r))
  have hM : m = G.k.val*W*i.val+(atSite T e n z).val*W+t.val := by rw [ht,hK,hZ]
  have hcell : m = cellBase a.q l i d b+t.val := by
    rw [ht,cellBase_expand]
    unfold W
    ring
  have hraw : πT ⟨(m : ℝ)*((A.p : ℝ)/A.q)+u/A.q,
      ((atRow T e n j).val+v)/G.s.val⟩ = raw := by
    apply Prod.ext
    · simp only [πT]
      rw [rotate_frac A.p A.q m A.pos u,AddCircle.coe_add,addCircle_natural_eq_zero,zero_add,
        Nat.mul_comm m A.p,hrot]
      have hf : ((c.val : ℝ)+u)/A.q = circleCoordinate raw.1 := by
        dsimp only [u]
        field_simp [show (A.q : ℝ) ≠ 0 by exact_mod_cast A.pos.ne']
        ring
      rw [hf]
      exact AddCircle.coe_equivIoc
    · simp only [πT]
      rw [hJ]
      have hG : (G.s.val : ℝ) = (phaseAt T e (n+1)).s.val := by
        exact_mod_cast (phase_next_rows T e n).symm
      rw [hG]
      have hf : ((r.val : ℝ)+v)/(phaseAt T e (n+1)).s.val = circleCoordinate raw.2 := by
        dsimp only [v]
        field_simp [show ((phaseAt T e (n+1)).s.val : ℝ) ≠ 0 by
          exact_mod_cast (phaseAt T e (n+1)).s.property.ne']
        ring
      rw [hf]
      exact AddCircle.coe_equivIoc
  have horbit : privateNextOrbit T e n z j i.val t.val u v = x := by
    rw [privateNextOrbit_in_chart]
    rw [←hM,←hP,←hQ,hraw]
    exact ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus.apply_symm_apply x

  have hg : ¬ (t.val < a.q+K ∨ W ≤ t.val+(a.q+K)) := by
    intro hh
    obtain ⟨side,s,hs⟩ := endSegment_covers t.isLt hh
    apply hx
    change c ∈ longBadColumns T e n K
    apply Finset.mem_image.mpr
    refine ⟨(i,d,b,side,s),Finset.mem_univ _,?_⟩
    apply Fin.ext
    change ((cellBase a.q l i d b + endSegment W (a.q+K) side s.val)*A.p)%A.q = c.val
    rw [hs,←hcell,Nat.mul_comm m A.p,hrot]
  refine ⟨i,d,b,j,t.val,u,v,hu,hu',hv,hv',?_,?_,horbit⟩
  · change a.q+K ≤ t.val
    omega
  · change t.val+(a.q+K) < W
    omega

end ToralAbC.Nested.DualGauge.Native
