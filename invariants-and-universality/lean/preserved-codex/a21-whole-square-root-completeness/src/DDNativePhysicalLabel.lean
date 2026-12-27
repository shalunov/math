import DDNativeBookGrid
import DGNames
import DDNativeTorusArea
set_option warningAsError true
open ToralAbC
namespace ToralAbC.Nested.DualGauge.Native
open Variable
theorem private_core_at_address (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) :
    let U := phaseAt T e n
    let D := entryAt T e n
    let G := D.instruction.grid e
    let l := copies T e n
    let Z := atSite T e n z
    let J := atRow T e n j
    let w := cut (bits T) (n+1)
    ∀ (i t : ℕ) (_ : t < l*U.a.q) (u v : ℝ)
      (_ : G.inner ((t+u)/(l*U.a.q))) (_ : G.inner v),
      let q := U.a.q
      let k := G.k.val
      let W := l*q
      let P := U.a.p*(k*W)+1
      let Q := k*W*q
      let m := (k*W)*i+Z.val*W+t
      let sheet := (m*U.a.p+i)%q
      (((route T e).step e n).h w).torus (πT ⟨(m : ℝ)*(P/Q)+u/Q, (J.val+v)/G.s.val⟩) =
        πT (shift (((sheet : ℝ)+Twist.offset n q (Z.val/D.c.val))/q)
          (G.point (D.instruction.perm w (Z,J)) ((t+u)/(l*q)) v)) ∧
      finCongr (actual_size T e n) (rowLabel (k := G.k.val) (s := U.s.val) (d := D.ratio.val)
        (D.instruction.perm w (Z,J))) =
          fromSite T e n j ((finCongr (actual T e n).columns).symm z) := by
  intro U D G l Z J w i t ht u v hu hv
  refine ⟨(book_core_at_address (alternate T) e n w i Z J t ht u v hu hv).1,?_⟩
  unfold fromSite
  simp only [Equiv.apply_symm_apply]
  rfl
open MeasureTheory Set Symbolic Decoration
theorem phase_next_rows (T : Trees) (e : Tolerances) (n : ℕ) :
    (phaseAt T e (n+1)).s.val = (entryAt T e n).instruction.rows.val := by
  rw [recurrence]
  rfl
noncomputable def physicalRow (T : Trees) (e : Tolerances) (n : ℕ) :
    Fin (phaseAt T e n).s.val ≃ Row T n :=
  match n with
  | 0 => finCongr (actual_size T e 0)
  | n+1 => (finCongr (phase_next_rows T e n)).trans (atRow T e n).symm

theorem circleCoordinate_mem (x : Circle) : circleCoordinate x ∈ Ioc (0 : ℝ) 1 := by
  simpa [circleCoordinate] using (AddCircle.equivIoc 1 0 x).property

noncomputable def coordinateIndex (p : Pos) (x : Circle) : Fin p.val :=
  ⟨⌈circleCoordinate x * (p.val : ℝ)⌉₊ - 1, by
    have hx := (circleCoordinate_mem x).2
    have h := Nat.ceil_le.mpr (show circleCoordinate x * (p.val : ℝ) ≤ (p.val : ℝ) by
      simpa using mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg p.val))
    omega⟩
theorem coordinateIndex_iff (p : Pos) (x : Circle) (i : Fin p.val) :
    coordinateIndex p x = i ↔ circleCoordinate x * (p.val : ℝ) ∈
      Ioc (i.val : ℝ) ((i.val : ℝ)+1) := by
  have hc : 0 < ⌈circleCoordinate x * (p.val : ℝ)⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using mul_pos (circleCoordinate_mem x).1 (Nat.cast_pos.mpr p.property))
  have he : coordinateIndex p x = i ↔ ⌈circleCoordinate x * (p.val : ℝ)⌉₊ = i.val + 1 := by
    rw [Fin.ext_iff]
    change ⌈circleCoordinate x * (p.val : ℝ)⌉₊ - 1 = i.val ↔ _
    omega
  rw [he]
  have h₁ := Nat.lt_ceil (a := circleCoordinate x * (p.val : ℝ)) (n := i.val)
  have h₂ := Nat.ceil_le (a := circleCoordinate x * (p.val : ℝ)) (n := i.val+1)
  rw [Nat.cast_add, Nat.cast_one] at h₂
  change _ ↔ _ < _ ∧ _ ≤ _
  rw [←h₁,←h₂]
  omega
theorem coordinateIndex_measurable (p : Pos) : Measurable (coordinateIndex p) := by
  have hs (i : Fin p.val) : MeasurableSet ((coordinateIndex p) ⁻¹' {i}) := by
    have he : (coordinateIndex p) ⁻¹' {i} =
      (fun x : Circle => circleCoordinate x * (p.val : ℝ)) ⁻¹' Ioc (i.val : ℝ) ((i.val : ℝ)+1) := by
      ext x
      simpa only [mem_preimage,mem_singleton_iff] using coordinateIndex_iff p x i
    rw [he]
    exact (circleCoordinate_mp.measurable.mul measurable_const) measurableSet_Ioc
  intro s _
  have hset : coordinateIndex p ⁻¹' s = ⋃ i : s, coordinateIndex p ⁻¹' {i.val} := by
    ext x
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun i => hs i.val

noncomputable def physicalChart (T : Trees) (e : Tolerances) (n : ℕ) : Torus → Torus :=
  ((phaseAt T e n).H (cut (bits T) n)).symm.torus
theorem physicalChart_mp (T : Trees) (e : Tolerances) (n : ℕ) :
    MeasurePreserving (physicalChart T e n) area area :=
  ((phaseAt T e n).H (cut (bits T) n)).rlaw

noncomputable def labelFromGrid (T : Trees) (e : Tolerances) (n : ℕ)
    (c : Fin (angleAt T e n).q) (r : Fin (phaseAt T e n).s.val) : Letter :=
  let w := twisted T e n (physicalRow T e n r)
  w[Decoration.j (angleAt T e n) c.val]'(by
    rw [size_twisted]
    exact (j_spec _ _).1)

noncomputable def physicalLabel (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) : Letter :=
  let u := physicalChart T e n x
  labelFromGrid T e n (coordinateIndex ⟨(angleAt T e n).q,(angleAt T e n).pos⟩ u.1)
    (coordinateIndex (phaseAt T e n).s u.2)

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
theorem physicalLabel_measurable (T : Trees) (e : Tolerances) (n : ℕ) :
    Measurable (physicalLabel T e n) := by
  let G := fun x : Torus => (coordinateIndex ⟨(angleAt T e n).q,(angleAt T e n).pos⟩ x.1,
    coordinateIndex (phaseAt T e n).s x.2)
  have hG : Measurable G := ((coordinateIndex_measurable _).comp measurable_fst).prodMk
      ((coordinateIndex_measurable _).comp measurable_snd)
  have hL : Measurable (Function.uncurry (labelFromGrid T e n)) := measurable_of_finite _
  exact hL.comp (hG.comp (physicalChart_mp T e n).measurable)
theorem coordinateIndex_of_grid (p : Pos) (i : Fin p.val) (u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) :
    coordinateIndex p (((i.val : ℝ)+u)/p.val : ℝ) = i := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hi : (i.val : ℝ) + 1 ≤ p.val := by exact_mod_cast i.isLt
  have hmem : ((i.val : ℝ)+u)/p.val ∈ Ioc (0 : ℝ) (0+1) := by
    refine ⟨div_pos (by positivity) hp,?_⟩
    rw [zero_add, div_le_one hp]
    linarith
  have hc : circleCoordinate (↑(((i.val : ℝ)+u)/p.val) : Circle) = ((i.val : ℝ)+u)/p.val :=
    congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
  rw [coordinateIndex_iff, hc, div_mul_cancel₀ _ hp.ne']
  exact ⟨by linarith,by linarith⟩
theorem physicalLabel_on_grid (T : Trees) (e : Tolerances) (n : ℕ)
    (c : Fin (angleAt T e n).q) (r : Fin (phaseAt T e n).s.val)
    (u v : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1) :
    physicalLabel T e n
      (((phaseAt T e n).H (cut (bits T) n)).torus
        (πT ⟨((c.val : ℝ)+u)/(angleAt T e n).q, ((r.val : ℝ)+v)/(phaseAt T e n).s.val⟩)) =
    labelFromGrid T e n c r := by
  unfold physicalLabel
  have hF : physicalChart T e n (((phaseAt T e n).H (cut (bits T) n)).torus
        (πT ⟨((c.val : ℝ)+u)/(angleAt T e n).q, ((r.val : ℝ)+v)/(phaseAt T e n).s.val⟩)) =
      πT ⟨((c.val : ℝ)+u)/(angleAt T e n).q, ((r.val : ℝ)+v)/(phaseAt T e n).s.val⟩ :=
    ((phaseAt T e n).H (cut (bits T) n)).torus.symm_apply_apply _
  rw [hF]
  simp only [πT]
  rw [coordinateIndex_of_grid ⟨(angleAt T e n).q,(angleAt T e n).pos⟩ c u hu hu',
    coordinateIndex_of_grid (phaseAt T e n).s r v hv hv']
#print axioms physicalLabel_on_grid
#print axioms physicalLabel_measurable
#print axioms private_core_at_address
end ToralAbC.Nested.DualGauge.Native

