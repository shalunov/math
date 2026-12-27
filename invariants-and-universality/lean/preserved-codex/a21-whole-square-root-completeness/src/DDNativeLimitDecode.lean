import DDNativeLongAgreement
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical symmDiff
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift

noncomputable def windowRadius (T : Trees) (e : Tolerances) (n : ℕ) := 2*(angleAt T e n).q

theorem angle_q_strictMono (T : Trees) (e : Tolerances) : StrictMono (fun n => (angleAt T e n).q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨h,_⟩ := phase_next_qp T e n
  rw [h]
  have hq := (angleAt T e n).pos
  have hk : 2 ≤ ((entryAt T e n).instruction.grid e).k.val :=
    (entryAt T e n).instruction.cols_two
  have hW : 0 < copies T e n * (angleAt T e n).q := Nat.mul_pos ((route T e).ell e n).property hq
  have h₀ : 2 ≤ ((entryAt T e n).instruction.grid e).k.val * (copies T e n * (angleAt T e n).q) :=
    hk.trans (Nat.le_mul_of_pos_right _ hW)
  have ht := Nat.mul_le_mul_right (angleAt T e n).q h₀
  omega

theorem radius_mono (T : Trees) (e : Tolerances) : Monotone (windowRadius T e) :=
  fun _ _ h => Nat.mul_le_mul_left 2 ((angle_q_strictMono T e).monotone h)

noncomputable def windowException (T : Trees) (e : Tolerances) (n : ℕ) : Set Torus :=
  longSpacer T e n (windowRadius T e n) ∪
    longBoundary T e n (windowMargin T e n (windowRadius T e n))

theorem actual_window_exception_summable (T : Trees) (e : Tolerances) :
    (∑' n, area (windowException T e n)) ≠ ⊤ := by
  have hs : Summable (fun n => 4*e.ε n + 14/(copies T e n : ℝ)) :=
    (e.sum.mul_left _).add (by simpa only [mul_one_div] using (((route T e).summable_reciprocals e).mul_left 14))
  have hnon (n : ℕ) : 0 ≤ 4*e.ε n + 14/(copies T e n : ℝ) :=
    add_nonneg (mul_nonneg (by norm_num) (e.pos n).le) (by positivity)
  refine ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs]; exact ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum fun n => ?_)
  let a := angleAt T e n
  let K := windowRadius T e n
  let l := copies T e n
  have hq : (0:ℝ) < a.q := Nat.cast_pos.mpr a.pos
  have hl : (0:ℝ) < l := Nat.cast_pos.mpr ((route T e).ell e n).property
  have hK : (K : ℝ) = 2*a.q := by simp [K,windowRadius,a]
  have hfrac : (K : ℝ)/((l : ℝ)*a.q) = 2/l := by rw [hK]; field_simp
  have hfc : 2*((a.q : ℝ)+K)/((l : ℝ)*a.q) = 6/l := by rw [hK]; field_simp; ring
  have hm : 0 < windowMargin T e n K := by
    unfold windowMargin
    exact add_pos_of_pos_of_nonneg ((entryAt T e n).instruction.grid e).pos (by positivity)
  have hS := longSpacer_measure_le T e n K
  change (area (longSpacer T e n K)).toReal ≤ 2*((a.q : ℝ)+K)/((l : ℝ)*a.q) at hS
  rw [hfc] at hS
  have hS' : area (longSpacer T e n K) ≤ ENNReal.ofReal (6/(l : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hS
  have hB := longBoundary_measure_le T e n (windowMargin T e n K) hm
  apply (measure_union_le _ _).trans
  apply (add_le_add hS' hB).trans
  have hμ : windowMargin T e n K ≤ e.ε n + 2/l := by
    change ((entryAt T e n).instruction.grid e).ε + (K : ℝ)/((l : ℝ)*a.q) ≤ _
    rw [hfrac]
    exact add_le_add (min_le_left _ _) le_rfl
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) hm.le)]
  apply ENNReal.ofReal_le_ofReal
  change 6/(l : ℝ) + 4*windowMargin T e n K ≤ 4*e.ε n + 14/l
  have hM := mul_le_mul_of_nonneg_left hμ (show (0:ℝ) ≤ 4 by norm_num)
  calc
    _ ≤ 6/(l:ℝ)+4*(e.ε n+2/l) := add_le_add le_rfl hM
    _ = _ := by ring

theorem ae_actual_stage_windows_stabilize (T : Trees) (e : Tolerances) :
    ∀ᵐ x ∂area, ∀ᶠ n in atTop, ∀ m ≥ n, ∀ i : ℤ, i.natAbs ≤ windowRadius T e n →
      stageItinerary T e m x i = stageItinerary T e n x i := by
  filter_upwards [ae_eventually_notMem (actual_window_exception_summable T e)] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m hm i hi
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hb := hN k (hn.trans hk)
    have hs : x ∉ longSpacer T e k (windowRadius T e k) := fun hs => hb (Or.inl hs)
    have hB : x ∉ longBoundary T e k (windowMargin T e k (windowRadius T e k)) := fun hB => hb (Or.inr hB)
    exact (actual_stageItinerary_agree_window T e k (windowRadius T e k) x hs hB i
      (hi.trans (radius_mono T e hk))).symm.trans ih

#print axioms ae_actual_stage_windows_stabilize
theorem actual_letter_mismatch_tendsto (T : Trees) (e : Tolerances) (i : ℤ) :
    Tendsto (fun n => area {x | stageItinerary T e n x i ≠ torusItinerary T e x i}) atTop (𝓝 0) := by
  let D := fun (n : ℕ) (l : Letter) =>
    (((stageLift T e n).torus ^ i) ⁻¹' (physicalLabel T e n ⁻¹' {l})) ∆
    (((realized e T).torus ^ i) ⁻¹' (limitingPhysicalLabel T e ⁻¹' {l}))
  have hd (l : Letter) : Tendsto (fun n => area (D n l)) atTop (𝓝 0) := by
    simpa [D] using physical_cylinder_limit T e {i} (fun _ => l)
  have hsum : Tendsto (fun n => ∑ l : Letter, area (D n l)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset Letter) (fun l _ => hd l))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  have hsub : {x | stageItinerary T e n x i ≠ torusItinerary T e x i} ⊆ ⋃ l, D n l := by
    intro x hx
    refine mem_iUnion.mpr ⟨stageItinerary T e n x i,?_⟩
    change stageItinerary T e n x i ≠ torusItinerary T e x i at hx
    simp only [D,mem_symmDiff,mem_preimage,mem_singleton_iff]
    exact Or.inl ⟨rfl,Ne.symm hx⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

theorem ae_not_eventual_mismatch (T : Trees) (e : Tolerances) (i : ℤ) :
    ∀ᵐ x ∂area, ∃ᶠ n in atTop, stageItinerary T e n x i = torusItinerary T e x i := by
  let D := fun n => {x | stageItinerary T e n x i ≠ torusItinerary T e x i}
  let A := fun N : ℕ => ⋂ n : {n : ℕ // N ≤ n}, D n.val
  have hA (N : ℕ) : area (A N) = 0 := by
    apply le_antisymm _ zero_le
    apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => area (A N)) (g := fun n => area (D n))
      tendsto_const_nhds (actual_letter_mismatch_tendsto T e i)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsub : A N ⊆ D n := iInter_subset (fun k : {k : ℕ // N ≤ k} => D k.val) ⟨n,hn⟩
    exact measure_mono hsub
  refine (ae_iff.mpr ?_)
  have hre : {x | ¬ (∃ᶠ n in atTop, stageItinerary T e n x i = torusItinerary T e x i)} =
      ⋃ N, A N := by
    ext x
    simp only [mem_ofPred_eq,not_frequently,mem_iUnion,A,D,mem_iInter]
    rw [eventually_atTop]
    exact exists_congr fun N => ⟨fun h n => h n.val n.property,fun h n hn => h ⟨n,hn⟩⟩
  rw [hre]
  exact le_antisymm ((measure_iUnion_le _).trans (by simp [hA])) zero_le

theorem ae_actual_limit_window_match (T : Trees) (e : Tolerances) :
    ∀ᵐ x ∂area, ∀ᶠ n in atTop, ∀ i : ℤ, i.natAbs ≤ windowRadius T e n →
      stageItinerary T e n x i = torusItinerary T e x i := by
  have hfreq : ∀ᵐ x ∂area, ∀ i : ℤ,
      ∃ᶠ n in atTop, stageItinerary T e n x i = torusItinerary T e x i :=
    ae_all_iff.mpr fun i => ae_not_eventual_mismatch T e i
  filter_upwards [ae_actual_stage_windows_stabilize T e,hfreq] with x hstab hmatch
  filter_upwards [hstab] with n hn
  intro i hi
  obtain ⟨m,hm,hmi⟩ := ((hmatch i).and_eventually (eventually_ge_atTop n)).exists
  exact (hn m hmi i hi).symm.trans hm

theorem centerAt_of_window_eq (T : Trees) (e : Tolerances) (n : ℕ)
    {s t : Tape Letter} {p : CenterAddress T n}
    (h : centerAt T e n s p)
    (he : ∀ i : ℤ, i.natAbs ≤ windowRadius T e (n+2) → s i = t i) :
    centerAt T e n t p := by
  let Q := (angleAt T e (n+2)).q
  let w := twisted T e (n+2) p.2
  have hw : w.length = Q := size_twisted T e _ _
  rcases h with ⟨h₁,h₂,hNeg,h₀,hPos⟩
  change (0 : ℤ) < p.1 + Q at h₂
  have transfer (k : ℤ) (hk₀ : -(Q : ℤ) ≤ k) (hk₁ : k ≤ Q)
      (ho : occurs s (p.1+k) w) : occurs t (p.1+k) w := by
    intro i hi
    have hi' : i < Q := hi.trans_le hw.le
    have hh : (p.1+k+(i:ℤ)).natAbs ≤ windowRadius T e (n+2) := by
      change _ ≤ 2*Q
      omega
    rw [← he _ hh]
    exact ho i hi
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · simpa only [sub_eq_add_neg] using transfer (-(Q : ℤ)) (by omega) (by omega)
      (by simpa only [sub_eq_add_neg] using hNeg)
  · simpa using transfer 0 (by omega) (by omega) (by simpa using h₀)
  · exact transfer Q (by omega) le_rfl hPos

theorem ae_decode_limit_actual_stage (T : Trees) (e : Tolerances) :
    ∀ᵐ x ∂area, ∀ᶠ n in atTop,
      decodeCenter T e n (torusItinerary T e x) =
      some (- (Decoration.j (angleAt T e (n+2)) (actualGridAddress T e (n+2) x).1.val : ℤ),
        physicalRow T e (n+2) (actualGridAddress T e (n+2) x).2) := by
  filter_upwards [ae_actual_limit_window_match T e] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (decodeCenter_some T e n _ _).mpr
  exact centerAt_of_window_eq T e n ((decodeCenter_some T e n _ _).mp
    (actualGridAddress_decoded_at_stage T e n x)) (hN (n+2) (by omega))

#print axioms ae_decode_limit_actual_stage
theorem eventual_grid_eq_of_same_itinerary (T : Trees) (e : Tolerances) (x y : Torus)
    (hx : ∀ᶠ n in atTop,
      decodeCenter T e n (torusItinerary T e x) =
      some (- (Decoration.j (angleAt T e (n+2)) (actualGridAddress T e (n+2) x).1.val : ℤ),
        physicalRow T e (n+2) (actualGridAddress T e (n+2) x).2))
    (hy : ∀ᶠ n in atTop,
      decodeCenter T e n (torusItinerary T e y) =
      some (- (Decoration.j (angleAt T e (n+2)) (actualGridAddress T e (n+2) y).1.val : ℤ),
        physicalRow T e (n+2) (actualGridAddress T e (n+2) y).2))
    (he : torusItinerary T e x = torusItinerary T e y) :
    ∀ᶠ n in atTop, actualGridAddress T e n x = actualGridAddress T e n y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.and hy)
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  have h := hN (n-2) (by omega)
  rw [he] at h
  have hgrid : actualGridAddress T e (n-2+2) x = actualGridAddress T e (n-2+2) y := by
    have hh := Option.some.inj (h.1.symm.trans h.2)
    have hcol := congrArg Prod.fst hh
    have hrow := congrArg Prod.snd hh
    change -(Decoration.j (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) x).1.val : ℤ) =
      -(Decoration.j (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) y).1.val : ℤ) at hcol
    have hcol' : Decoration.j (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) x).1.val =
      Decoration.j (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) y).1.val := by omega
    apply Prod.ext
    · apply Fin.ext
      rw [←column_of_start (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) x).1,
        ←column_of_start (angleAt T e (n-2+2)) (actualGridAddress T e (n-2+2) y).1,hcol']
    · exact (physicalRow T e (n-2+2)).injective hrow
  exact (Nat.sub_add_cancel (by omega : 2 ≤ n)) ▸ hgrid

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
set_option linter.style.haveILetI false in
theorem actual_decoder_conull_grid_coincidence (T : Trees) (e : Tolerances) :
    ∃ S : Set Torus, MeasurableSet S ∧ (∀ᵐ x ∂area, x ∈ S) ∧
     ∀ x ∈ S, ∀ y ∈ S, torusItinerary T e x = torusItinerary T e y →
       ∀ᶠ n in atTop, actualGridAddress T e n x = actualGridAddress T e n y := by
  let D (n : ℕ) (x : Torus) : Option (CenterAddress T n) :=
    some (- (Decoration.j (angleAt T e (n+2)) (actualGridAddress T e (n+2) x).1.val : ℤ),
        physicalRow T e (n+2) (actualGridAddress T e (n+2) x).2)
  let C (n : ℕ) : Set Torus := {x | decodeCenter T e n (torusItinerary T e x) = D n x}
  let S := ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, C n.val
  have hC (n : ℕ) : MeasurableSet (C n) := by
    letI : MeasurableSpace (Option (CenterAddress T n)) := ⊤
    letI : DiscreteMeasurableSpace (Option (CenterAddress T n)) := ⟨fun _ => trivial⟩
    have hD : Measurable (D n) := by
      exact (measurable_of_finite (fun a =>
        (some (- (Decoration.j (angleAt T e (n+2)) a.1.val : ℤ),
        physicalRow T e (n+2) a.2) : Option (CenterAddress T n)))).comp
          (actualGridAddress_measurable T e (n+2))
    exact measurableSet_eq_fun ((decodeCenter_measurable T e n).comp
      (torusItinerary_measurable T e)) hD
  have hS : ∀ x : Torus, x ∈ S ↔
      ∀ᶠ n in atTop, decodeCenter T e n (torusItinerary T e x) = D n x := by
    intro x
    rw [eventually_atTop]
    simp only [S,mem_iUnion,mem_iInter,C,mem_ofPred_eq]
    exact exists_congr fun N => ⟨fun h n hn => h ⟨n,hn⟩,fun h n => h n.val n.property⟩
  refine ⟨S, MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => hC n.val,?_,?_⟩
  · filter_upwards [ae_decode_limit_actual_stage T e] with x hx
    exact (hS x).mpr hx
  · intro x hx y hy he
    exact eventual_grid_eq_of_same_itinerary T e x y ((hS x).mp hx) ((hS y).mp hy) he

#print axioms actual_decoder_conull_grid_coincidence
end ToralAbC.Nested.DualGauge.Native
