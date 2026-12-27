import DDNativePhysicalLabel
import DDNativeClock
import DDNativeTorusGrid
import DDNativeCopies
open ToralAbC Equiv
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
open Variable Symbolic Decoration
theorem atRow_val (T : Trees) (e : Tolerances) (n : ℕ) (j : Row T (n+1)) :
    (atRow T e n j).val = j.val := by
  change ((actual T e n).F.newCode.symm (code T (n+1) j)).val = _
  change ((code T (n+1)).symm (code T (n+1) j)).val = _
  rw [symm_apply_apply]
theorem physicalRow_cell (T : Trees) (e : Tolerances) (n : ℕ) (r : Fin (phaseAt T e n).s.val) :
    physicalRow T e n r = finCongr (actual_size T e n) r := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Fin.ext
    let x := finCongr (phase_next_rows T e n) r
    change ((atRow T e n).symm x).val = r.val
    have h := atRow_val T e n ((atRow T e n).symm x)
    exact h.symm.trans (congrArg Fin.val ((atRow T e n).apply_symm_apply x))
theorem j_mul_reduced (a : Angle) (m : ℕ) : Decoration.j a ((a.p*m)%a.q) = m%a.q := by
  have h := (j_spec a ((a.p*m)%a.q)).2.trans (Nat.mod_modEq _ _)
  have hh := Nat.ModEq.cancel_left_of_coprime a.reduced.symm h
  exact (Nat.mod_eq_of_lt (j_spec a _).1).symm.trans hh
theorem reblock_vertical (r d s : ℕ) (hd : 0 < d) (hs : 0 < s) (v : ℝ) :
    ((r : ℝ)+v)/(s*d) = (((r/d : ℕ) : ℝ)+(((r%d : ℕ) : ℝ)+v)/d)/s := by
  have he := congrArg (fun m : ℕ => (m : ℝ)) (Nat.div_add_mod r d)
  push_cast at he
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  linarith
theorem reblock_horizontal (z k q m : ℕ) (hk : 0 < k) (hq : 0 < q) (u : ℝ) :
    (((((z : ℝ)+u)/(k*q)+(m : ℝ)/q) : ℝ) : AddCircle (1 : ℝ)) =
      (((((m%q : ℕ) : ℝ)+((z : ℝ)+u)/k)/q : ℝ) : AddCircle (1 : ℝ)) := by
  have he := congrArg (fun m : ℕ => (m : ℝ)) (Nat.div_add_mod m q)
  push_cast at he
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh : ((z : ℝ)+u)/(k*q)+(m : ℝ)/q =
      (((m%q : ℕ) : ℝ)+((z : ℝ)+u)/k)/q + (((m/q : ℕ) : ℝ)) := by
    field_simp
    have hmul := congrArg (fun r : ℝ => r*(k : ℝ)) he
    linarith
  rw [hh, AddCircle.coe_add, addCircle_natural_eq_zero, add_zero]
theorem physicalLabel_shifted_inner (T : Trees) (e : Tolerances) (n m : ℕ)
    (z : ((entryAt T e n).instruction.grid e).Box) (u v : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1) :
    let G := (entryAt T e n).instruction.grid e
    let q := (angleAt T e n).q
    let oldC : Fin q := ⟨m%q,Nat.mod_lt _ (angleAt T e n).pos⟩
    let oldR : Fin (phaseAt T e n).s.val := rowLabel (d:=(entryAt T e n).ratio.val) z
    physicalLabel T e n (((phaseAt T e n).H (cut (bits T) n)).torus
      (πT (shift ((m : ℝ)/q) (G.point z u v)))) = labelFromGrid T e n oldC oldR := by
  intro G q oldC oldR
  let k := G.k.val
  let d := (entryAt T e n).ratio.val
  let s := (phaseAt T e n).s.val
  let u' : ℝ := (z.1.val+u)/k
  let v' : ℝ := (((z.2.val % d : ℕ) : ℝ)+v)/d
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr G.k.property
  have hd := (entryAt T e n).ratio.property
  have hdr : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hU : 0 < u' := div_pos (by positivity) hk
  have hU' : u' ≤ 1 := by
    have hz : (z.1.val : ℝ)+1 ≤ k := by exact_mod_cast z.1.isLt
    dsimp [u']
    rw [div_le_one hk]
    linarith
  have hV : 0 < v' := div_pos (by positivity) hdr
  have hV' : v' ≤ 1 := by
    have hz : ((z.2.val%d : ℕ) : ℝ)+1 ≤ d := by exact_mod_cast Nat.mod_lt z.2.val hd
    dsimp [v']
    rw [div_le_one hdr]
    linarith
  have hpoint : πT (shift ((m : ℝ)/q) (G.point z u v)) =
      πT ⟨((oldC.val : ℝ)+u')/q, ((oldR.val : ℝ)+v')/s⟩ := by
    apply Prod.ext
    · exact reblock_horizontal z.1.val k q m G.k.property (angleAt T e n).pos u
    · have hR : oldR.val = z.2.val/d := rfl
      simp only [πT,shift,Grid.point,Grid.pt,Prod.snd_add,add_zero,Int.cast_natCast]
      rw [hR]
      change ((((z.2.val : ℝ)+v)/((s*d : ℕ) : ℝ) : ℝ) : C) =
        (((((z.2.val/d : ℕ) : ℝ)+v')/s : ℝ) : C)
      simpa only [← Nat.cast_mul] using congrArg (fun a : ℝ => (a : Circle))
        (reblock_vertical z.2.val d s hd (phaseAt T e n).s.property v)
  rw [hpoint]
  exact physicalLabel_on_grid T e n oldC oldR u' v' hU hU' hV hV'
theorem old_phase_after_private_twist (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (i t : ℕ) :
    let a := angleAt T e n
    let D := entryAt T e n
    let q := a.q
    let l := copies T e n
    let k := (D.instruction.grid e).k.val
    let Z := atSite T e n z
    let d := Z.val / D.c.val
    let m := k*(l*q)*i+Z.val*(l*q)+t
    let sheet := (m*a.p+i)%q
    Decoration.j a ((sheet+Twist.offset n q d)%q) =
      (t+Decoration.residue n a i d)%q := by
  intro a D q l k Z d m sheet
  let off := Twist.offset n q d
  let r := Decoration.residue n a i d
  have hres : (a.p*r)%q = (off+i)%q := residue_spec n a i d
  have hm := old_sheet_clock l q k a.p i Z.val t off r hres
  have hm' : (m*a.p+i+off)%q = (a.p*(t+r))%q := by
    simpa only [m,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm
  have hh : (sheet+off)%q = (m*a.p+i+off)%q := by
    exact (Nat.mod_add_mod _ _ _)
  change Decoration.j a ((sheet+off)%q) = (t+r)%q
  rw [hh,hm',j_mul_reduced]
noncomputable def privateNextOrbit (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ) (u v : ℝ) : Torus :=
  let U := phaseAt T e n
  let D := entryAt T e n
  let G := D.instruction.grid e
  let l := copies T e n
  let Z := atSite T e n z
  let J := atRow T e n j
  let q := U.a.q
  let k := G.k.val
  let W := l*q
  let P := U.a.p*(k*W)+1
  let Q := k*W*q
  let m := (k*W)*i+Z.val*W+t
  let w := cut (bits T) (n+1)
  (U.H (cut (bits T) n)).torus
    ((((route T e).step e n).h w).torus (πT ⟨(m : ℝ)*(P/Q)+u/Q, (J.val+v)/G.s.val⟩))

theorem oldLabel_privateNextOrbit (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ)
    (ht : t < copies T e n*(angleAt T e n).q) (u v : ℝ)
    (hu : ((entryAt T e n).instruction.grid e).inner ((t+u)/(copies T e n*(angleAt T e n).q)))
    (hv : ((entryAt T e n).instruction.grid e).inner v) :
    let d := (atSite T e n z).val / (entryAt T e n).c.val
    let r := Decoration.residue n (angleAt T e n) i d
    let k := fromSite T e n j ((finCongr (actual T e n).columns).symm z)
    some (physicalLabel T e n (privateNextOrbit T e n z j i t u v)) =
      (twisted T e n k)[(t+r)%(angleAt T e n).q]? := by
  intro d r k
  let G := (entryAt T e n).instruction.grid e
  let u' : ℝ := (t+u)/(copies T e n*(angleAt T e n).q)
  have hU : 0 < u' := lt_of_lt_of_le G.pos hu.1
  have hU' : u' ≤ 1 := le_trans hu.2 (by linarith [G.pos])
  have hV : 0 < v := lt_of_lt_of_le G.pos hv.1
  have hV' : v ≤ 1 := le_trans hv.2 (by linarith [G.pos])
  obtain ⟨hc,hr⟩ := private_core_at_address T e n z j i t ht u v hu hv
  dsimp only [privateNextOrbit]
  rw [hc]
  let m := G.k.val*(copies T e n*(angleAt T e n).q)*i+
    (atSite T e n z).val*(copies T e n*(angleAt T e n).q)+t
  let sheet := (m*(angleAt T e n).p+i)%(angleAt T e n).q
  let box : G.Box := (entryAt T e n).instruction.perm (cut (bits T) (n+1))
    (atSite T e n z,atRow T e n j)
  have hOld := physicalLabel_shifted_inner T e n
    (sheet+Twist.offset n (angleAt T e n).q d) box u' v hU hU' hV hV'
  simp only [Nat.cast_add] at hOld
  rw [hOld]
  simp only [labelFromGrid,physicalRow_cell]
  rw [List.getElem?_eq_getElem (by rw [size_twisted]; exact Nat.mod_lt _ (angleAt T e n).pos)]
  have hclock := old_phase_after_private_twist T e n z i t
  simp only [d,r,k] at *
  congr 2
theorem phase_next_H (T : Trees) (e : Tolerances) (n : ℕ) :
    (phaseAt T e (n+1)).H (cut (bits T) (n+1)) =
      ((phaseAt T e n).H (cut (bits T) n)).comp
        (((route T e).step e n).h (cut (bits T) (n+1))) := by
  rw [recurrence]
  rfl
theorem phase_next_qp (T : Trees) (e : Tolerances) (n : ℕ) :
    let q := (angleAt T e n).q
    let k := ((entryAt T e n).instruction.grid e).k.val
    let W := copies T e n*q
    (angleAt T e (n+1)).q = k*W*q ∧ (angleAt T e (n+1)).p = (angleAt T e n).p*(k*W)+1 := by
  intro q k W
  have hk : (actual T e n).k = k := by
    unfold k
    change (actual T e n).k = Twist.blocks n (angleAt T e n).q * (entryAt T e n).c.val
    rw [show (entryAt T e n).c = (words T (actual T e n) (phaseAt T e n).past).c from
      congrArg Words.c (actual_entry T e n)]
    rfl
  constructor
  · rw [next_q,hk]
    dsimp only [W,q]
    ac_rfl
  · change ((phaseAt T e (n+1)).a).p = _
    rw [recurrence]
    change 1+((((route T e).step e n).k.val * copies T e n*q)*(angleAt T e n).p) = _
    have hx : ((route T e).step e n).k.val = k := rfl
    rw [hx]
    unfold W
    ac_rfl
theorem lift_torus_comp (H h : Lift) (x : Torus) :
    (H.comp h).torus x = H.torus (h.torus x) := by
  change down (H.up ∘ h.up) x = down H.up (down h.up x)
  rw [H.deck.down_comp h.deck]
  rfl
theorem newLabel_privateNextOrbit (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (i t : ℕ) (u v : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1) :
    let q := (angleAt T e n).q
    let k := ((entryAt T e n).instruction.grid e).k.val
    let W := copies T e n*q
    let m := (k*W)*i+(atSite T e n z).val*W+t
    m < k*W*q →
    some (physicalLabel T e (n+1) (privateNextOrbit T e n z j i t u v)) =
      (twisted T e (n+1) j)[m]? := by
  intro q k W m hm
  let Q := k*W*q
  let P := (angleAt T e n).p*(k*W)+1
  let c := m*P%Q
  obtain ⟨hQ,hP⟩ := phase_next_qp T e n
  have hQ' : 0 < Q := Nat.zero_lt_of_lt hm
  let Cn : Fin (angleAt T e (n+1)).q := ⟨c,by rw [hQ]; exact Nat.mod_lt _ hQ'⟩
  let Rn : Fin (phaseAt T e (n+1)).s.val :=
    (finCongr (phase_next_rows T e n)).symm (atRow T e n j)
  have hpt : πT (⟨(m : ℝ)*(P/Q)+u/Q,
      ((atRow T e n j).val+v)/((entryAt T e n).instruction.grid e).s.val⟩ : V) =
    πT (⟨((Cn.val : ℝ)+u)/(angleAt T e (n+1)).q,
      ((Rn.val : ℝ)+v)/(phaseAt T e (n+1)).s.val⟩ : V) := by
    apply Prod.ext
    · simp only [πT]
      have hrot := rotate_frac P Q m hQ' u
      rw [hrot,AddCircle.coe_add,addCircle_natural_eq_zero,zero_add]
      have hq' : ((angleAt T e (n+1)).q : ℝ) = Q := by exact_mod_cast hQ
      rw [hq']
    · simp only [πT]
      have hs : ((phaseAt T e (n+1)).s.val : ℝ) =
          ((entryAt T e n).instruction.grid e).s.val := by exact_mod_cast phase_next_rows T e n
      rw [hs]
      rfl
  have hreport : privateNextOrbit T e n z j i t u v =
      (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
        (πT ⟨((Cn.val : ℝ)+u)/(angleAt T e (n+1)).q,
          ((Rn.val : ℝ)+v)/(phaseAt T e (n+1)).s.val⟩)) := by
    dsimp only [privateNextOrbit]
    rw [phase_next_H,lift_torus_comp]
    exact congrArg _ (congrArg _ hpt)
  rw [hreport,physicalLabel_on_grid T e (n+1) Cn Rn u v hu hu' hv hv']
  have hC : Decoration.j (angleAt T e (n+1)) Cn.val = m := by
    have he : Cn.val = ((angleAt T e (n+1)).p*m)%(angleAt T e (n+1)).q := by
      change m*P%Q = _
      rw [hQ,hP,Nat.mul_comm m P]
    rw [he,j_mul_reduced,Nat.mod_eq_of_lt (by rwa [hQ])]
  have hR : physicalRow T e (n+1) Rn = j := by
    apply Fin.ext
    rw [physicalRow_cell]
    exact atRow_val T e n j
  simp only [labelFromGrid]
  rw [List.getElem?_eq_getElem (by rw [size_twisted,hQ]; exact hm)]
  congr 2
  rw [hR]
open ToralAbC.Nested.Descent.Shift.Paired.Native
theorem adjacent_physicalLabel_on_copy (T : Trees) (e : Tolerances) (n : ℕ) :
    let a := angleAt T e n
    let B := actual T e n
    let D := entryAt T e n
    let G := D.instruction.grid e
    let l := copies T e n
    ∀ (j : Row T (n+1)) (i : Fin a.q) (d : Fin (Twist.blocks n a.q))
      (b : Fin B.c.val) (v : Fin (l-1)) (r : Fin a.q) (u y : ℝ)
      (_ : 0 < u) (_ : u ≤ 1) (_ : 0 < y) (_ : y ≤ 1),
      let z := finCongr B.columns (finProdFinEquiv (d,b))
      let rho := Decoration.residue n a i.val d.val
      let t := a.q-rho+v.val*a.q+r.val
      G.inner ((t+u)/(l*a.q)) → G.inner y →
      physicalLabel T e n (privateNextOrbit T e n z j i.val t u y) =
        physicalLabel T e (n+1) (privateNextOrbit T e n z j i.val t u y) := by
  intro a B D G l j i d b v r u y hu hu' hy hy' z rho t hU hY
  have hC : D.c.val = B.c.val := congrArg (fun W => W.c.val) (actual_entry T e n)
  have hZ : (atSite T e n z).val = d.val*B.c.val+b.val := by
    change (finProdFinEquiv (d,b)).val = _
    rw [finProdFinEquiv_apply_val]
    ac_rfl
  have hK : G.k.val = Twist.blocks n a.q*B.c.val := by
    change Twist.blocks n a.q*D.c.val = _
    rw [hC]
  have hD : (atSite T e n z).val/D.c.val = d.val := by
    rw [hZ,hC,show d.val*B.c.val+b.val = b.val+B.c.val*d.val by ac_rfl,
      Nat.add_mul_div_left _ _ B.c.property,Nat.div_eq_of_lt b.isLt,Nat.zero_add]
  have hrho : rho ≤ a.q := Nat.le_of_lt (Nat.mod_lt _ a.pos)
  have ht : t < l*a.q := offset_copy_bound hrho v r
  let m := G.k.val*(l*a.q)*i.val+(atSite T e n z).val*(l*a.q)+t
  have hB : m = cellBase a.q l i d b+t := by
    unfold m
    rw [hK,hZ,cellBase_expand]
    ring
  have hm : m < G.k.val*(l*a.q)*a.q := by
    have hz := (atSite T e n z).isLt
    have h₁ : (atSite T e n z).val*(l*a.q)+t < G.k.val*(l*a.q) := digit_bound hz ht
    have h₂ := digit_bound i.isLt h₁
    change _ < (G.k.val*(l*a.q))*a.q
    rw [show m = i.val*(G.k.val*(l*a.q))+((atSite T e n z).val*(l*a.q)+t) by unfold m; ring,
      Nat.mul_comm (G.k.val*(l*a.q))]
    exact h₂
  have ho := oldLabel_privateNextOrbit T e n z j i.val t ht u y hU hY
  have hn := newLabel_privateNextOrbit T e n z j i.val t u y hu hu' hy hy' hm
  dsimp only at ho hn
  have hr : (t+rho)%a.q = r.val := by
    have he : t+rho = r.val+(v.val+1)*a.q := by
      dsimp only [t]
      rw [Nat.succ_mul]
      omega
    rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  have hword := Decoration.twist_contains_each_old_copy a
    (fun z : Fin B.k => twisted T e n (fromSite T e n j z))
    (fun z => size_twisted T e n _) i d b v r
  have hnewWord := expansion T e n j
  dsimp only [blocksAt] at hnewWord
  have hew : (twisted T e (n+1) j)[m]? =
      (twisted T e n (fromSite T e n j (finProdFinEquiv (d,b))))[r.val]? := by
    rw [hnewWord,hB]
    exact hword
  apply Option.some.inj
  exact ho.trans (by
    rw [hD]
    change (twisted T e n (fromSite T e n j ((finCongr (actual T e n).columns).symm z)))[(t+rho)%a.q]? = _
    rw [hr]
    have hz' : (finCongr (actual T e n).columns).symm z = finProdFinEquiv (d,b) :=
      (finCongr (actual T e n).columns).symm_apply_apply _
    rw [hz']
    exact hew.symm.trans hn.symm)
#print axioms adjacent_physicalLabel_on_copy
#print axioms newLabel_privateNextOrbit
#print axioms oldLabel_privateNextOrbit
#print axioms old_phase_after_private_twist
#print axioms physicalLabel_shifted_inner
#print axioms reblock_horizontal
#print axioms reblock_vertical
#print axioms physicalRow_cell
#print axioms j_mul_reduced
end ToralAbC.Nested.DualGauge.Native

