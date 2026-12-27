import DDNativeTorusItinerary
import DDNativeMixedLevel
set_option warningAsError true
open ToralAbC Set MeasureTheory
open scoped ENNReal Classical
namespace ToralAbC.Nested.DualGauge.Native
theorem rotation_on_plane (a : ℝ) (x : V) :
    (rotation a).torus (πT x) = πT (shift a x) :=
  (deck_shift a).covers x
noncomputable def rotationHom : Multiplicative ℝ →* (Torus ≃ₜ Torus) where
  toFun a := (rotation a.toAdd).torus
  map_one' := by
    apply Homeomorph.ext
    intro x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [rotation_on_plane]
    show πT (shift 0 y) = πT y
    change πT (y+0) = πT y
    rw [add_zero]
  map_mul' a b := by
    apply Homeomorph.ext
    intro x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [Homeomorph.mul_apply, rotation_on_plane, rotation_on_plane, rotation_on_plane]
    rw [show (a*b).toAdd = a.toAdd+b.toAdd by rfl,shift_add]
theorem torus_rotation_zpow (a : ℝ) (i : ℤ) (x : V) :
    ((rotation a).torus^i) (πT x) = πT (shift (i*a) x) := by
  have h := map_zpow rotationHom (Multiplicative.ofAdd a) i
  have h' : (rotation ((i : ℝ)*a)).torus = (rotation a).torus^i := by
    change (rotation (i • a)).torus = (rotation a).torus^i at h
    simpa only [zsmul_eq_mul] using h
  rw [←h',rotation_on_plane]

theorem stage_conjugacy (T : Trees) (e : Tolerances) (n : ℕ) :
    let H := ((phaseAt T e n).H (cut (bits T) n)).torus
    SemiconjBy H (rotation (angleAt T e n).val).torus (stageLift T e n).torus := by
  intro H
  have hstage : (stageLift T e n).torus =
      H * ((rotation (angleAt T e n).val).torus * H⁻¹) := by
    apply Homeomorph.ext
    intro x
    change (conjugate ((phaseAt T e n).H (cut (bits T) n)) (angleAt T e n).val).torus x = _
    rw [conjugate,lift_torus_comp,lift_torus_comp]
    rfl
  rw [hstage]
  show _ = _
  group

theorem stage_orbit_on_plane (T : Trees) (e : Tolerances) (n : ℕ) (i : ℤ) (x : V) :
    let H := ((phaseAt T e n).H (cut (bits T) n)).torus
    ((stageLift T e n).torus ^ i) (H (πT x)) =
      H (πT (shift ((i : ℝ)*(angleAt T e n).val) x)) := by
  intro H
  have he := congrArg (fun f : Torus ≃ₜ Torus => f (πT x)) ((stage_conjugacy T e n).zpow_right i).eq
  simp only [Homeomorph.mul_apply] at he
  rw [←he,torus_rotation_zpow]
open Symbolic Decoration
def turnColumn (a : Angle) (c : Nat) (i : ℤ) : Nat :=
  (((c : ℤ)+i*(a.p : ℤ))%(a.q : ℤ)).toNat
theorem turnColumn_lt (a : Angle) (c : Nat) (i : ℤ) : turnColumn a c i < a.q := by
  have hq : (0:ℤ) < a.q := Int.ofNat_lt.mpr a.pos
  have hn := Int.emod_nonneg ((c : ℤ)+i*(a.p : ℤ)) hq.ne'
  exact Int.ofNat_lt.mp (by simpa only [turnColumn,Int.toNat_of_nonneg hn] using
    (Int.emod_lt_of_pos ((c : ℤ)+i*(a.p : ℤ)) hq))
theorem turnColumn_clock (a : Angle) (c : Nat) (i : ℤ) :
    Decoration.j a (turnColumn a c i) = (((Decoration.j a c : ℤ)+i)%(a.q : ℤ)).toNat := by
  let k := (((Decoration.j a c : ℤ)+i)%(a.q : ℤ)).toNat
  have hq : (0:ℤ) < a.q := Int.ofNat_lt.mpr a.pos
  have hn := Int.emod_nonneg ((Decoration.j a c : ℤ)+i) hq.ne'
  have hk : k < a.q := Int.ofNat_lt.mp (by simpa only [k,Int.toNat_of_nonneg hn] using
    (Int.emod_lt_of_pos ((Decoration.j a c : ℤ)+i) hq))
  have hh := (j_spec a (turnColumn a c i)).2
  have he : a.p*k ≡ turnColumn a c i [MOD a.q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h1 : (k : ZMod a.q) = (Decoration.j a c : ZMod a.q)+(i : ZMod a.q) := by
      rw [← Int.cast_natCast,show (k : ℤ) = ((Decoration.j a c : ℤ)+i)%(a.q : ℤ) from Int.toNat_of_nonneg hn,
        ZMod.intCast_mod,Int.cast_add,Int.cast_natCast]
    have h2 : (turnColumn a c i : ZMod a.q) = (c : ZMod a.q)+(i : ZMod a.q)*(a.p : ZMod a.q) := by
      rw [← Int.cast_natCast,show (turnColumn a c i : ℤ) = ((c : ℤ)+i*(a.p : ℤ))%(a.q : ℤ)
        from Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne'),ZMod.intCast_mod,Int.cast_add,Int.cast_mul]
      simp
    have hr : ((a.p*Decoration.j a c : ℕ) : ZMod a.q) = (c : ZMod a.q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (j_spec a c).2
    rw [Nat.cast_mul,h1,h2,mul_add,←Nat.cast_mul,hr,mul_comm (a.p : ZMod a.q)]
  have hx := Nat.ModEq.cancel_left_of_coprime a.reduced.symm (hh.trans he.symm)
  have hx' : (Decoration.j a (turnColumn a c i))%a.q = k%a.q := hx
  exact (Nat.mod_eq_of_lt (j_spec _ _).1).symm.trans (hx'.trans (Nat.mod_eq_of_lt hk))
theorem addCircle_integer_eq_zero (n : ℤ) :
    (((n : ℝ) : C)) = 0 := by
  rw [show (n : ℝ) = n • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period]
  simp
theorem shift_grid_projection (a : Angle) (c : Nat) (i : ℤ) (u v : ℝ) :
    πT (shift ((i : ℝ)*a.val) ⟨((c : ℝ)+u)/a.q,v⟩) =
      πT ⟨((turnColumn a c i : ℝ)+u)/a.q,v⟩ := by
  apply Prod.ext
  · let z : ℤ := (c : ℤ)+i*(a.p : ℤ)
    have hq : (0:ℤ) < a.q := Int.ofNat_lt.mpr a.pos
    have hn := Int.emod_nonneg z hq.ne'
    have he := congrArg (fun x : ℤ => (x : ℝ)) (Int.emod_add_ediv_mul z a.q)
    push_cast at he
    have ht : ((turnColumn a c i : ℕ) : ℤ) = z%(a.q : ℤ) := Int.toNat_of_nonneg hn
    have hh : ((c : ℝ)+u)/a.q+(i : ℝ)*a.val =
        ((turnColumn a c i : ℝ)+u)/a.q + ((z/(a.q : ℤ) : ℤ) : ℝ) := by
      have hq' : (a.q : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
      have hr := congrArg (fun x : ℤ => (x : ℝ)) ht
      push_cast at hr
      have hz : (z : ℝ) = c+i*(a.p : ℝ) := by push_cast [z]; rfl
      rw [hz] at he
      unfold Angle.val
      field_simp
      linarith
    change (((c : ℝ)+u)/a.q+(i : ℝ)*a.val : ℝ) = _ at hh
    change ((((c : ℝ)+u)/a.q+(i : ℝ)*a.val : ℝ) : C) =
      ((((turnColumn a c i : ℝ)+u)/a.q : ℝ) : C)
    rw [hh,AddCircle.coe_add,addCircle_integer_eq_zero,add_zero]
  · simp [πT,shift]

open ToralAbC.Nested.Descent.Shift
noncomputable def stageItinerary (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) : Tape Letter :=
  fun i => physicalLabel T e n (((stageLift T e n).torus ^ i) x)
theorem stageItinerary_on_grid (T : Trees) (e : Tolerances) (n : ℕ)
    (c : Fin (angleAt T e n).q) (r : Fin (phaseAt T e n).s.val)
    (u v : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1) :
    stageItinerary T e n
       (((phaseAt T e n).H (cut (bits T) n)).torus
          (πT ⟨((c.val : ℝ)+u)/(angleAt T e n).q,((r.val : ℝ)+v)/(phaseAt T e n).s.val⟩)) =
    Paired.shiftTo (cyclic (twisted T e n (physicalRow T e n r))) (Decoration.j (angleAt T e n) c.val) := by
  funext i
  let a := angleAt T e n
  let c' : Fin a.q := ⟨turnColumn a c.val i,turnColumn_lt a c.val i⟩
  dsimp only [stageItinerary]
  rw [stage_orbit_on_plane T e n i]
  rw [show (angleAt T e n).val = a.val by rfl,shift_grid_projection]
  rw [physicalLabel_on_grid T e n c' r u v hu hu' hv hv']
  have hj := turnColumn_clock a c.val i
  have hw := size_twisted T e n (physicalRow T e n r)
  simp only [labelFromGrid,Paired.shiftTo,cyclic,hw]
  have hI : Decoration.j a c'.val = (((Decoration.j a c.val : ℤ)+i)%(a.q : ℤ)).toNat := hj
  rw [←hI,List.getElem?_eq_getElem (by rw [hw]; exact (j_spec _ _).1)]
  rfl
theorem stageItinerary_at_indices (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) :
    let a := angleAt T e n
    let raw := physicalChart T e n x
    let c := coordinateIndex ⟨a.q,a.pos⟩ raw.1
    let r := coordinateIndex (phaseAt T e n).s raw.2
    stageItinerary T e n x =
      Paired.shiftTo (cyclic (twisted T e n (physicalRow T e n r))) (Decoration.j a c.val) := by
  intro a raw c r
  let u : ℝ := circleCoordinate raw.1*a.q-c.val
  let v : ℝ := circleCoordinate raw.2*(phaseAt T e n).s.val-r.val
  have hu0 := (coordinateIndex_iff ⟨a.q,a.pos⟩ raw.1 c).mp rfl
  have hv0 := (coordinateIndex_iff (phaseAt T e n).s raw.2 r).mp rfl
  have hu : 0 < u := sub_pos.mpr hu0.1
  have hu' : u ≤ 1 := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hu0.2)
  have hv : 0 < v := sub_pos.mpr hv0.1
  have hv' : v ≤ 1 := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hv0.2)
  have hraw : πT ⟨((c.val : ℝ)+u)/a.q,((r.val : ℝ)+v)/(phaseAt T e n).s.val⟩ = raw := by
    apply Prod.ext
    · simp only [πT]
      have h : ((c.val : ℝ)+u)/a.q = circleCoordinate raw.1 := by
        dsimp only [u]
        field_simp [show (a.q : ℝ) ≠ 0 by exact_mod_cast a.pos.ne']
        ring
      rw [h]
      exact AddCircle.coe_equivIoc
    · simp only [πT]
      have h : ((r.val : ℝ)+v)/(phaseAt T e n).s.val = circleCoordinate raw.2 := by
        dsimp only [v]
        field_simp [show ((phaseAt T e n).s.val : ℝ) ≠ 0 by
          exact_mod_cast (phaseAt T e n).s.property.ne']
        ring
      rw [h]
      exact AddCircle.coe_equivIoc
  have h := stageItinerary_on_grid T e n c r u v hu hu' hv hv'
  rw [hraw] at h
  exact (((phaseAt T e n).H (cut (bits T) n)).torus.apply_symm_apply x) ▸ h
theorem tileOuter_area (p s : Pos) (i : Fin p.val × Fin s.val) :
    area (tileOuter p s i) = ENNReal.ofReal (1/(p.val : ℝ))*ENNReal.ofReal (1/(s.val : ℝ)) := by
  let U := Ioc ((i.1.val : ℝ)/p.val) (((i.1.val : ℝ)+1)/p.val) ×ˢ
           Ioc ((i.2.val : ℝ)/s.val) (((i.2.val : ℝ)+1)/s.val)
  have hm : MeasurableSet U := measurableSet_Ioc.prod measurableSet_Ioc
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (0:ℝ) < s.val := Nat.cast_pos.mpr s.property
  have hi : (i.1.val : ℝ)+1 ≤ p.val := by exact_mod_cast i.1.isLt
  have hj : (i.2.val : ℝ)+1 ≤ s.val := by exact_mod_cast i.2.isLt
  have hsub : U ⊆ Ioc 0 1 ×ˢ Ioc 0 1 := by
    intro x hx
    rcases hx with ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩⟩
    exact ⟨⟨lt_of_le_of_lt (by positivity) hx1,hx2.trans ((div_le_one hp).mpr hi)⟩,
           ⟨lt_of_le_of_lt (by positivity) hy1,hy2.trans ((div_le_one hs).mpr hj)⟩⟩
  change ((volume : Measure Circle).prod volume) (torusCoordinates ⁻¹' U) = _
  rw [torusCoordinates_mp.measure_preimage hm.nullMeasurableSet,Measure.restrict_apply hm,
    inter_eq_left.mpr hsub]
  unfold U
  rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc,← sub_div,←sub_div]
  simp

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
theorem stageItinerary_measurable (T : Trees) (e : Tolerances) (n : ℕ) :
    Measurable (stageItinerary T e n) := by
  apply Measurable.of_eval
  intro i
  exact (physicalLabel_measurable T e n).comp (((stageLift T e n).torus ^ i).continuous.measurable)

noncomputable def stageItineraryLaw (T : Trees) (e : Tolerances) (n : ℕ) : Measure (Tape Letter) :=
  area.map (stageItinerary T e n)

theorem stageLaw_eval_tiles (T : Trees) (e : Tolerances) (n : ℕ)
    (S : Set (Tape Letter)) (hS : MeasurableSet S) :
    let a := angleAt T e n
    let s := (phaseAt T e n).s
    stageItineraryLaw T e n S =
      ∑ i : Fin a.q × Fin s.val,
        if Paired.shiftTo (cyclic (twisted T e n (physicalRow T e n i.2))) (Decoration.j a i.1.val) ∈ S
        then ENNReal.ofReal (1/(a.q : ℝ))*ENNReal.ofReal (1/(s.val : ℝ))
        else 0 := by
  classical
  intro a s
  let p : Pos := ⟨a.q,a.pos⟩
  let F := fun i : Fin p.val × Fin s.val => physicalChart T e n ⁻¹' tileOuter p s i
  let f := fun i : Fin p.val × Fin s.val =>
    Paired.shiftTo (cyclic (twisted T e n (physicalRow T e n i.2))) (Decoration.j a i.1.val)
  let K := Finset.univ.filter (fun i => f i ∈ S)
  have hpair : (K : Set (Fin p.val × Fin s.val)).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (tileOuter_pairwise p s hij).preimage _
  have htile (i : Fin p.val × Fin s.val) : MeasurableSet (tileOuter p s i) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage torusCoordinates_mp.measurable
  have hF (i : Fin p.val × Fin s.val) : MeasurableSet (F i) :=
    (htile i).preimage (physicalChart_mp T e n).measurable
  have hpre : stageItinerary T e n ⁻¹' S = ⋃ i ∈ K, F i := by
    ext x
    let raw := physicalChart T e n x
    let I := (coordinateIndex p raw.1,coordinateIndex s raw.2)
    have h := stageItinerary_at_indices T e n x
    change stageItinerary T e n x = f I at h
    simp only [mem_preimage,h,mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,K]
    constructor
    · intro hx
      exact ⟨I,hx,(tileOuter_iff p s I raw).mpr rfl⟩
    · rintro ⟨i,hi,ht⟩
      have he : I = i := (tileOuter_iff p s i raw).mp ht
      rw [he]
      exact hi
  change (area.map (stageItinerary T e n)) S = _
  rw [Measure.map_apply (stageItinerary_measurable T e n) hS,hpre,measure_biUnion_finset hpair
    (fun i _ => hF i)]
  have harea (i : Fin p.val × Fin s.val) : area (F i) =
      ENNReal.ofReal (1/(a.q : ℝ))*ENNReal.ofReal (1/(s.val : ℝ)) := by
    change area (physicalChart T e n ⁻¹' tileOuter p s i) = _
    rw [(physicalChart_mp T e n).measure_preimage (htile i).nullMeasurableSet,tileOuter_area]
  simp only [harea]
  dsimp only [K]
  rw [Finset.sum_filter]
noncomputable def clockPerm (a : Angle) : Fin a.q ≃ Fin a.q :=
  Equiv.ofBijective (fun i : Fin a.q => ⟨Decoration.j a i.val,(j_spec a _).1⟩) (by
    have hi : Function.Injective (fun i : Fin a.q => (⟨Decoration.j a i.val,(j_spec a _).1⟩ : Fin a.q)) := by
      intro i j h
      have hh := congrArg Fin.val h
      have hv₁ : a.p*Decoration.j a i.val ≡ i.val [MOD a.q] := (j_spec a i.val).2
      have hv₂ : a.p*Decoration.j a j.val ≡ j.val [MOD a.q] := (j_spec a j.val).2
      change Decoration.j a i.val = Decoration.j a j.val at hh
      rw [hh] at hv₁
      have he : i.val%a.q = j.val%a.q := hv₁.symm.trans hv₂
      exact Fin.ext (by simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he)
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩)
theorem rowLaw_apply_raw (w : List Letter) (hw : 0 < w.length) (S : Set (Tape Letter)) :
    (Paired.rowLaw w hw : Measure (Tape Letter)) S =
      (w.length : ENNReal)⁻¹ * ∑ i : Fin w.length,
        if Paired.shiftTo (cyclic w) i.val ∈ S then 1 else 0 := by
  change (( (w.length:ENNReal)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (Paired.shiftTo (cyclic w) i) : Measure (Tape Letter)) S) = _
  rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    ← Fin.sum_univ_eq_sum_range (fun i => (Measure.dirac (Paired.shiftTo (cyclic w) i)) S)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Paired.shiftTo (cyclic w) i ∈ S <;> simp [Measure.dirac_apply,h]
noncomputable def stageRowMix (T : Trees) (e : Tolerances) (n : ℕ) : Measure (Tape Letter) :=
  ((phaseAt T e n).s.val : ENNReal)⁻¹ • ∑ r : Fin (phaseAt T e n).s.val,
      (Paired.rowLaw (twisted T e n (physicalRow T e n r))
        (by rw [size_twisted]; exact (angleAt T e n).pos) : Measure (Tape Letter))
theorem stageLaw_eq_rowMix (T : Trees) (e : Tolerances) (n : ℕ) :
    stageItineraryLaw T e n = stageRowMix T e n := by
  ext S hS
  have h := stageLaw_eval_tiles T e n S hS
  let a := angleAt T e n
  let s := (phaseAt T e n).s
  change stageItineraryLaw T e n S = _ at h
  rw [h,Fintype.sum_prod_type_right]
  unfold stageRowMix
  rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  have ha : (0:ℝ) < a.q := Nat.cast_pos.mpr a.pos
  have hs : (0:ℝ) < s.val := Nat.cast_pos.mpr s.property
  have hqa : ENNReal.ofReal (1/(a.q : ℝ)) = (a.q : ENNReal)⁻¹ := by
    rw [one_div,ENNReal.ofReal_inv_of_pos ha,ENNReal.ofReal_natCast]
  have hsa : ENNReal.ofReal (1/(s.val : ℝ)) = (s.val : ENNReal)⁻¹ := by
    rw [one_div,ENNReal.ofReal_inv_of_pos hs,ENNReal.ofReal_natCast]
  change (∑ r : Fin s.val, ∑ c : Fin a.q,
    if Paired.shiftTo (cyclic (twisted T e n (physicalRow T e n r))) (Decoration.j a c.val) ∈ S
    then ENNReal.ofReal (1/(a.q : ℝ))*ENNReal.ofReal (1/(s.val : ℝ)) else 0) = _
  rw [hqa,hsa,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [rowLaw_apply_raw]
  have hw := size_twisted T e n (physicalRow T e n r)
  simp only [hw]
  rw [Finset.mul_sum,Finset.mul_sum]
  let w := twisted T e n (physicalRow T e n r)
  let g := fun i : ℕ => (s.val : ENNReal)⁻¹ * ((a.q : ENNReal)⁻¹ *
    (if Paired.shiftTo (cyclic w) i ∈ S then 1 else 0))
  change _ = ∑ i : Fin w.length, g i.val
  have hsum : (∑ i : Fin w.length, g i.val) = ∑ i : Fin a.q, g i.val := by
    rw [Fin.sum_univ_eq_sum_range g w.length,Fin.sum_univ_eq_sum_range g a.q,hw]
  rw [hsum,← (clockPerm a).sum_comp (fun i : Fin a.q => g i.val)]
  apply Finset.sum_congr rfl
  intro i _
  change (if Paired.shiftTo (cyclic w) (Decoration.j a i.val) ∈ S then
    (a.q : ENNReal)⁻¹*(s.val : ENNReal)⁻¹ else 0) =
      (s.val : ENNReal)⁻¹ * ((a.q : ENNReal)⁻¹ *
        (if Paired.shiftTo (cyclic w) (Decoration.j a i.val) ∈ S then 1 else 0))
  split <;> simp [mul_comm]
theorem stageLaw_finitePaths (T : Trees) (e : Tolerances) (n N h : ℕ)
    (hn : N ≤ n) (hh : h ≤ n) :
    (stageItineraryLaw T e n (Paired.finitePaths T e N h)ᶜ).toReal ≤ Paired.allowance N := by
  rw [stageLaw_eq_rowMix,stageRowMix,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  let s := (phaseAt T e n).s
  have hs : 0 < (s.val : ℝ) := Nat.cast_pos.mpr s.property
  change (s.val : ℝ)⁻¹ * _ ≤ _
  have hb (r : Fin s.val) : (((Paired.rowLaw (twisted T e n (physicalRow T e n r))
      (by rw [size_twisted]; exact (angleAt T e n).pos) : Measure (Tape Letter))
        (Paired.finitePaths T e N h)ᶜ).toReal) ≤ Paired.allowance N := by
    let j := Function.update (Paired.zeroRows T) n (physicalRow T e n r)
    have hl := Paired.level_bound T e j hn hh
    unfold Paired.levels at hl
    change (((Paired.rowLaw (twisted T e n (j n)) _ : Measure (Tape Letter))
      (Paired.finitePaths T e N h)ᶜ).toReal) ≤ _ at hl
    simp only [j,Function.update_self] at hl
    exact hl
  have htotal := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin s.val))) => hb r)
  have hh' := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hs.le)
  apply hh'.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ hs.ne',one_mul,le_refl]

theorem stageItineraryLaw_isProbability (T : Trees) (e : Tolerances) (n : ℕ) :
    IsProbabilityMeasure (stageItineraryLaw T e n) :=
  ⟨by rw [stageItineraryLaw,Measure.map_apply (stageItinerary_measurable T e n) MeasurableSet.univ]; simp⟩
noncomputable def stageProbability (T : Trees) (e : Tolerances) (n : ℕ) :
    ProbabilityMeasure (Tape Letter) :=
  ⟨stageItineraryLaw T e n,stageItineraryLaw_isProbability T e n⟩
noncomputable def torusProbability (T : Trees) (e : Tolerances) :
    ProbabilityMeasure (Tape Letter) :=
  ⟨torusItineraryLaw T e,torusItineraryLaw_isProbability T e⟩
theorem paths_of_physical_weak_limit (T : Trees) (e : Tolerances)
    (ht : Filter.Tendsto (stageProbability T e) Filter.atTop (nhds (torusProbability T e))) :
    ∀ᵐ x ∂(torusItineraryLaw T e), Paired.paths T e x := by
  apply Paired.limit_paths T e ht
  intro N h
  filter_upwards [Filter.eventually_ge_atTop (max N h)] with n hn
  exact stageLaw_finitePaths T e n N h (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
noncomputable def uniformStageWeight (T : Trees) (e : Tolerances) (n : ℕ) (_ : Variable.Row T n) : ENNReal :=
  ((phaseAt T e n).s.val : ENNReal)⁻¹
theorem uniformStageWeight_sum (T : Trees) (e : Tolerances) (n : ℕ) :
    ∑ r, uniformStageWeight T e n r = 1 := by
  unfold uniformStageWeight
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←actual_size T e n,nsmul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast (phaseAt T e n).s.property.ne') (ENNReal.natCast_ne_top _)]
theorem stageProbability_eq_mixedLevels (T : Trees) (e : Tolerances) (n : ℕ) :
    stageProbability T e n = Paired.mixedLevels T e (uniformStageWeight T e)
      (uniformStageWeight_sum T e) n := by
  apply ProbabilityMeasure.toMeasure_injective
  change stageItineraryLaw T e n = _
  rw [stageLaw_eq_rowMix]
  unfold stageRowMix Paired.mixedLevels Paired.Native.mixt
  change _ = ∑ r, uniformStageWeight T e n r • (Paired.originalRowAt T e n r : Measure (Tape Letter))
  simp only [uniformStageWeight,Paired.originalRowAt_eq,Finset.smul_sum]
  exact (physicalRow T e n).sum_comp (fun r => ((phaseAt T e n).s.val : ENNReal)⁻¹ •
    (Paired.rowLaw (twisted T e n r) (by rw [size_twisted]; exact (angleAt T e n).pos) :
      Measure (Tape Letter)))
open Filter
open scoped Topology symmDiff
theorem measure_real_tendsto_of_symm {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : ℕ → Set X} {D : Set X}
    (h : Tendsto (fun n => μ (S n ∆ D)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ (S n)).toReal) atTop (𝓝 (μ D).toReal) := by
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _)
  intro n
  change ‖(μ (S n)).toReal-(μ D).toReal‖ ≤ (μ (S n ∆ D)).toReal
  rw [Real.norm_eq_abs,abs_le]
  have hab (U V : Set X) : (μ U).toReal ≤ (μ V).toReal + (μ (U ∆ V)).toReal := by
    have hc : U ⊆ V ∪ (U ∆ V) := by
      intro x hx
      by_cases hy : x ∈ V
      · exact Or.inl hy
      · exact Or.inr (Or.inl ⟨hx,hy⟩)
    have ht : μ V + μ (U ∆ V) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
    have h := ENNReal.toReal_mono ht ((measure_mono hc).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hb : (μ D).toReal ≤ (μ (S n)).toReal + (μ (S n ∆ D)).toReal := by
    simpa only [symmDiff_comm D (S n)] using hab D (S n)
  exact ⟨by linarith, by linarith [hab (S n) D]⟩
def physicalCylinder (I : Finset ℤ) (a : ℤ → Letter) : Set (Tape Letter) :=
  ⋂ i ∈ I, (fun x : Tape Letter => x i) ⁻¹' {a i}
theorem physicalCylinder_measurable (I : Finset ℤ) (a : ℤ → Letter) :
    MeasurableSet (physicalCylinder I a) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurable_pi_apply i) (measurableSet_singleton _)
theorem stage_probability_cylinder_tendsto (T : Trees) (e : Tolerances) (I : Finset ℤ) (a : ℤ → Letter) :
    Tendsto (fun n => (stageProbability T e n : Measure (Tape Letter)) (physicalCylinder I a))
      atTop (𝓝 ((torusProbability T e : Measure (Tape Letter)) (physicalCylinder I a))) := by
  let V := physicalCylinder I a
  have hV := physicalCylinder_measurable I a
  have hs (n : ℕ) : (stageProbability T e n : Measure (Tape Letter)) V =
      area (⋂ j ∈ I, ((stageLift T e n).torus ^ j) ⁻¹' (physicalLabel T e n ⁻¹' {a j})) := by
    change (area.map (stageItinerary T e n)) V = _
    rw [Measure.map_apply (stageItinerary_measurable T e n) hV]
    congr 1
    ext x
    simp [physicalCylinder,stageItinerary]
  have ht : (torusProbability T e : Measure (Tape Letter)) V =
      area (⋂ j ∈ I, ((realized e T).torus ^ j) ⁻¹' (limitingPhysicalLabel T e ⁻¹' {a j})) := by
    change (area.map (torusItinerary T e)) V = _
    rw [Measure.map_apply (torusItinerary_measurable T e) hV]
    congr 1
    ext x
    simp [physicalCylinder,torusItinerary]
  have hr := measure_real_tendsto_of_symm (physical_cylinder_limit T e I a)
  have hf := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),← ht] at hf
  convert hf using 1
  ext n
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),hs]
#print axioms stage_probability_cylinder_tendsto
#print axioms stageProbability_eq_mixedLevels
#print axioms paths_of_physical_weak_limit
#print axioms stageLaw_finitePaths
#print axioms stageLaw_eq_rowMix
#print axioms stageLaw_eval_tiles
#print axioms stageItinerary_at_indices
#print axioms stageItinerary_on_grid
#print axioms turnColumn_clock
#print axioms stage_orbit_on_plane
end ToralAbC.Nested.DualGauge.Native

