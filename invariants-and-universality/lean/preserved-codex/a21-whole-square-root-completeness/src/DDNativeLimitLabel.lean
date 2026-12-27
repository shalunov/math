import DDNativeActualSpacer
open ToralAbC MeasureTheory Set Equiv
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
open Variable Symbolic Decoration ToralAbC.Nested.Descent.Shift.Paired.Native
theorem unpack_time {Q B C W m : ℕ} (hm : m < Q*(B*(C*W))) :
    ∃ (i : Fin Q) (d : Fin B) (b : Fin C) (t : Fin W),
      m = (B*C)*W*i.val + (d.val*C+b.val)*W + t.val := by
  let M : Fin (Q*(B*(C*W))) := ⟨m,hm⟩
  let X := (finProdFinEquiv (m:=Q) (n:=B*(C*W))).symm M
  let Y := (finProdFinEquiv (m:=B) (n:=C*W)).symm X.2
  let Z := (finProdFinEquiv (m:=C) (n:=W)).symm Y.2
  have h₁ := congrArg Fin.val ((finProdFinEquiv (m:=Q) (n:=B*(C*W))).apply_symm_apply M)
  have h₂ := congrArg Fin.val ((finProdFinEquiv (m:=B) (n:=C*W)).apply_symm_apply X.2)
  have h₃ := congrArg Fin.val ((finProdFinEquiv (m:=C) (n:=W)).apply_symm_apply Y.2)
  change (finProdFinEquiv X).val = m at h₁
  change (finProdFinEquiv Y).val = X.2.val at h₂
  change (finProdFinEquiv Z).val = Y.2.val at h₃
  rw [finProdFinEquiv_apply_val] at h₁ h₂ h₃
  refine ⟨X.1,Y.1,Z.1,Z.2,?_⟩
  rw [←h₁,←h₂,←h₃]
  ring
theorem outside_middle_is_spacer {q l ρ t : ℕ} (hρ : ρ ≤ q) (hl : 1 ≤ l)
    (ht : t < l*q) (hbad : ¬ (q-ρ ≤ t ∧ t < l*q-ρ)) :
    ∃ s : Fin q, spacerTime q l ρ s.val = t := by
  have hq : (l-1)*q+q = l*q := by rw [←Nat.succ_mul]; congr 1; omega
  by_cases hfirst : t < q-ρ
  · have htq : t < q := by omega
    exact ⟨⟨t,htq⟩, ite_eq_left hfirst⟩
  · let s : Fin q := ⟨t-(l-1)*q,by omega⟩
    refine ⟨s,?_⟩
    unfold spacerTime
    rw [ite_eq_right (by dsimp only [s]; omega)]
    dsimp only [s]
    omega
theorem inside_middle_copy {q l ρ t : ℕ} (hq : 0 < q) (hρ : ρ ≤ q) (hl : 1 ≤ l)
    (h₁ : q-ρ ≤ t) (h₂ : t < l*q-ρ) :
    ∃ (v : Fin (l-1)) (r : Fin q), t = q-ρ+v.val*q+r.val := by
  have he : (l-1)*q+q = l*q := by rw [←Nat.succ_mul]; congr 1; omega
  have ht : t-(q-ρ) < (l-1)*q := by omega
  refine ⟨⟨(t-(q-ρ))/q,(Nat.div_lt_iff_lt_mul hq).mpr ht⟩,
    ⟨(t-(q-ρ))%q,Nat.mod_lt _ hq⟩,?_⟩
  have ha := Nat.div_add_mod (t-(q-ρ)) q
  rw [Nat.mul_comm] at ha
  change t = q-ρ+(t-(q-ρ))/q*q+(t-(q-ρ))%q
  omega
theorem circleCoordinate_of_grid (p : Pos) (i : Fin p.val) (u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) :
    circleCoordinate (↑(((i.val : ℝ)+u)/p.val) : Circle) = ((i.val : ℝ)+u)/p.val := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hi : (i.val : ℝ) + 1 ≤ p.val := by exact_mod_cast i.isLt
  have hmem : ((i.val : ℝ)+u)/p.val ∈ Ioc (0 : ℝ) (0+1) := by
    refine ⟨div_pos (by positivity) hp,?_⟩
    rw [zero_add, div_le_one hp]
    linarith
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
theorem actualBoundary_core (T : Trees) (e : Tolerances) (n : ℕ) :
    let G := (entryAt T e n).instruction.grid e
    let p : Pos := ⟨G.k.val*G.a.q, Nat.mul_pos G.k.property G.a.pos⟩
    ∀ (c : Fin p.val) (r : Fin G.s.val) (u v : ℝ)
      (_ : 0 < u) (_ : u ≤ 1) (_ : 0 < v) (_ : v ≤ 1),
      let raw := πT ⟨((c.val : ℝ)+u)/p.val,((r.val : ℝ)+v)/G.s.val⟩
      let x := (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus raw)
      x ∉ actualBoundary T e n → G.inner u ∧ G.inner v := by
  intro G p c r u v hu hu' hv hv' raw x hx
  have ht : physicalChart T e (n+1) x = raw :=
    ((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus.symm_apply_apply raw
  have hco : raw ∈ tileOuter p G.s (c,r) := by
    rw [tileOuter_iff]
    dsimp only [raw,πT]
    rw [coordinateIndex_of_grid p c u hu hu',coordinateIndex_of_grid G.s r v hv hv']
  have hci : raw ∈ tileInner p G.s G.ε (c,r) := by
    by_contra hn
    apply hx
    change physicalChart T e (n+1) x ∈ ⋃ i, tileOuter p G.s i \ tileInner p G.s G.ε i
    rw [ht]
    exact mem_iUnion.mpr ⟨(c,r),hco,hn⟩
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (0:ℝ) < G.s.val := Nat.cast_pos.mpr G.s.property
  change (((c.val : ℝ)+G.ε)/p.val ≤ circleCoordinate (↑(((c.val : ℝ)+u)/p.val) : Circle) ∧
    circleCoordinate (↑(((c.val : ℝ)+u)/p.val) : Circle) ≤ ((c.val : ℝ)+1-G.ε)/p.val) ∧
    (((r.val : ℝ)+G.ε)/G.s.val ≤ circleCoordinate (↑(((r.val : ℝ)+v)/G.s.val) : Circle) ∧
    circleCoordinate (↑(((r.val : ℝ)+v)/G.s.val) : Circle) ≤ ((r.val : ℝ)+1-G.ε)/G.s.val) at hci
  rw [circleCoordinate_of_grid p c u hu hu',circleCoordinate_of_grid G.s r v hv hv'] at hci
  simp only [div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hs] at hci
  exact ⟨⟨by linarith [hci.1.1],by linarith [hci.1.2]⟩,⟨by linarith [hci.2.1],by linarith [hci.2.2]⟩⟩
theorem privateNextOrbit_in_chart (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ) (u v : ℝ) :
    let G := (entryAt T e n).instruction.grid e
    let a := angleAt T e n
    let W := copies T e n*a.q
    let P := a.p*(G.k.val*W)+1
    let Q := G.k.val*W*a.q
    let m := G.k.val*W*i+(atSite T e n z).val*W+t
    privateNextOrbit T e n z j i t u v =
      (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
        (πT ⟨(m : ℝ)*(P/Q)+u/Q, ((atRow T e n j).val+v)/G.s.val⟩)) := by
  intro G a W P Q m
  rw [phase_next_H,lift_torus_comp]
  rfl
theorem privateNextOrbit_core (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ)
    (ht : t < copies T e n*(angleAt T e n).q) (u v : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hx : privateNextOrbit T e n z j i t u v ∉ actualBoundary T e n) :
    let G := (entryAt T e n).instruction.grid e
    G.inner ((t+u)/(copies T e n*(angleAt T e n).q)) ∧ G.inner v := by
  intro G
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
  have h := actualBoundary_core T e n c (atRow T e n j) u' v hU hU' hv hv' hx
  simpa only [u',W,Nat.cast_mul] using h
theorem adjacent_outside_exceptions (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus)
    (hB : x ∉ actualBoundary T e n) (hS : x ∉ actualSpacer T e n) :
    physicalLabel T e n x = physicalLabel T e (n+1) x := by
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
  let ρ := residue n a i.val d.val
  have hrho : ρ ≤ a.q := Nat.le_of_lt (Nat.mod_lt _ a.pos)
  have hl : 1 ≤ l := (route T e).ell e n |>.property
  have hmid : a.q-ρ ≤ t.val ∧ t.val < l*a.q-ρ := by
    by_contra hbad
    obtain ⟨s,hs⟩ := outside_middle_is_spacer hrho hl t.isLt hbad
    apply hS
    change c ∈ spacerColumns T e n
    apply Finset.mem_image.mpr
    refine ⟨(i,d,b,s),Finset.mem_univ _,?_⟩
    apply Fin.ext
    change ((cellBase a.q l i d b+spacerTime a.q l ρ s.val)*A.p)%A.q = c.val
    rw [hs,←hcell,Nat.mul_comm m A.p,hrot]
  obtain ⟨copy,μ,hcopy⟩ := inside_middle_copy a.pos hrho hl hmid.1 hmid.2
  have hx := privateNextOrbit_core T e n z j i.val t.val t.isLt u v hu hu' hv hv'
    (horbit ▸ hB)
  rw [hcopy] at hx
  have h := adjacent_physicalLabel_on_copy T e n j i d b copy μ u v hu hu' hv hv' hx.1 hx.2
  change physicalLabel T e n (privateNextOrbit T e n z j i.val (a.q-ρ+copy.val*a.q+μ.val) u v) = _ at h
  rw [← hcopy,horbit] at h
  exact h
theorem adjacent_disagreement_measure (T : Trees) (e : Tolerances) (n : ℕ) :
    area {x | physicalLabel T e n x ≠ physicalLabel T e (n+1) x} ≤
      ENNReal.ofReal (4*e.ε n + 1/(copies T e n : ℝ)) := by
  classical
  have hs : {x | physicalLabel T e n x ≠ physicalLabel T e (n+1) x} ⊆
      actualBoundary T e n ∪ actualSpacer T e n := by
    intro x hx
    by_contra hh
    exact hx (adjacent_outside_exceptions T e n x
      (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h)))
  have hm : area (actualSpacer T e n) ≤ ENNReal.ofReal (1/(copies T e n : ℝ)) := by
    have hh := ENNReal.ofReal_le_ofReal (actualSpacer_measure_le T e n)
    rw [ENNReal.ofReal_toReal (measure_ne_top area _)] at hh
    exact hh
  rw [ENNReal.ofReal_add (by linarith [e.pos n]) (by positivity)]
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add (actualBoundary_measure_le T e n) hm))

theorem adjacent_disagreement_summable (T : Trees) (e : Tolerances) :
    (∑' n, area {x | physicalLabel T e n x ≠ physicalLabel T e (n+1) x}) ≠ ⊤ := by
  have hs : Summable (fun n => 4*e.ε n + 1/(copies T e n : ℝ)) :=
    (e.sum.mul_left 4).add ((route T e).summable_reciprocals e)
  have hn : ∀ n, 0 ≤ 4*e.ε n + 1/(copies T e n : ℝ) := fun n =>
    add_nonneg (mul_nonneg (by norm_num) (e.pos n).le) (by positivity)
  exact ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]; exact ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum (adjacent_disagreement_measure T e))

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
noncomputable def limitingPhysicalLabel (T : Trees) (e : Tolerances) : Torus → Letter :=
  limitColor (physicalLabel T e) beginMark
theorem limitingPhysicalLabel_measurable (T : Trees) (e : Tolerances) :
    Measurable (limitingPhysicalLabel T e) :=
  measurable_limitColor (physicalLabel_measurable T e) beginMark
theorem ae_eventual_limitingPhysicalLabel (T : Trees) (e : Tolerances) :
    ∀ᵐ x ∂area, ∀ᶠ n : ℕ in Filter.atTop, physicalLabel T e n x = limitingPhysicalLabel T e x :=
  ae_eventual_limitColor beginMark (adjacent_disagreement_summable T e)
#print axioms ae_eventual_limitingPhysicalLabel
#print axioms limitingPhysicalLabel_measurable
#print axioms adjacent_disagreement_measure
#print axioms adjacent_outside_exceptions
#print axioms privateNextOrbit_core
#print axioms actualBoundary_core
#print axioms unpack_time
#print axioms outside_middle_is_spacer
#print axioms inside_middle_copy
end ToralAbC.Nested.DualGauge.Native

