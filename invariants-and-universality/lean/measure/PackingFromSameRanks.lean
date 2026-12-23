module
public import PackingFiniteAndAtomic
import all PackingFiniteAndAtomic
import all OptimalDomination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

theorem packing_pair_from_average {m : ℕ} (hm : 2 ≤ m)
    (d : Fin m → Fin m → ℝ) (b : ℝ)
    (h : (∑ i, ∑ j, if i=j then 0 else d i j) ≤ packingOrderedCount m * b) :
    ∃ i j, i ≠ j ∧ d i j ≤ b := by
  classical
  by_contra hn
  have hlt (i j : Fin m) (he : i ≠ j) : b < d i j :=
    lt_of_not_ge (fun h => hn ⟨i,j,he,h⟩)
  have hw (i j : Fin m) : (if i=j then (0:ℝ) else b) ≤ if i=j then 0 else d i j := by
    by_cases he : i = j
    · simp [he]
    · simp only [ite_eq_right he]
      exact (hlt i j he).le
  let z₀ : Fin m := ⟨0,by omega⟩
  let z₁ : Fin m := ⟨1,by omega⟩
  have hz : z₀ ≠ z₁ := fun h => by
    have h' := congrArg Fin.val h
    simp [z₀,z₁] at h'
  have hrow : (∑ j, if z₀=j then 0 else b) < ∑ j, if z₀=j then 0 else d z₀ j :=
    Finset.sum_lt_sum (fun j _ => hw z₀ j)
      ⟨z₁,Finset.mem_univ _,by simpa only [ite_eq_right hz] using hlt z₀ z₁ hz⟩
  have hAll : (∑ i, ∑ j, if i=j then 0 else b) < ∑ i, ∑ j, if i=j then 0 else d i j :=
    Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hw i j)
      ⟨z₀,Finset.mem_univ _,hrow⟩
  rw [packingOrderedCount_sum] at hAll
  exact (not_lt_of_ge h) hAll

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
theorem DominationModel.balanced_upper_on_cut {A : Set X} (hA : MeasurableSet A) (hAL : A ⊆ L)
    {m : ℕ} (hm : 2 ≤ m) (y : Fin m → Y) :
    ∃ i j, i ≠ j ∧ cutPackingDistance P p A (y i) (y j) ≤
      (μ A).toReal - (balancedLayerOverlap μ A N m).toReal := by
  classical
  let z : PositiveSimplexNormalForm P p μ A (fun j => A ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hAL) ▸ M.simplex.localizeForPacking hp hA
  have hpos : ∀ᵐ x ∂μ.restrict A, 0 < N x := by
    rw [← Measure.restrict_restrict_of_subset hAL]
    exact ae_restrict_of_ae M.positiveN
  choose f hf hf' using fun i : Fin m => simplexWeightLift_represents_original z hp hA M.measurableN hP (y i)
  let u (i : Fin m) := (P (y i)).restrict (p ⁻¹' A)
  let a (i j : Fin m) : ℝ≥0∞ := if i=j then 0 else (u i ⊓ u j) univ
  have hfin (i j : Fin m) : a i j ≠ ∞ := by unfold a; split; simp; exact measure_ne_top _ _
  have h₁ (i : Fin m) : (∑ j, a i j) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun j _ => hfin i j)
  have hu (i : Fin m) : (u i) univ = μ A := by
    change ((P (y i)).restrict (p ⁻¹' A)) univ = _
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,← Measure.restrict_map hp hA,hP]
    simp
  have he (i j : Fin m) : (∫⁻ x, packingMassAt f i j x ∂(μ.restrict A)) = a i j := by
    by_cases h : i = j
    · simp [a,packingMassAt,h]
    · rw [show (fun x => packingMassAt f i j x) = (fun x => ∑' a, min (f i a x) (f j a x))
        from funext (fun _ => ite_eq_right h)]
      have he := simplexWeightLift_pairOverlap z hp hA M.measurableN (hf i) (hf j)
      rw [hf' i,hf' j] at he
      exact he.symm.trans (ite_eq_right h).symm
  have hb := packingMassAt_layer_sum hm hf hA M.measurableN hpos
  simp_rw [he] at hb
  have hBfin : balancedLayerOverlap μ A N m ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ A) (balancedLayerOverlap_le hm hA M.measurableN hpos)
  have hr := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin)
    (ENNReal.sum_ne_top.mpr fun i _ => h₁ i)).mpr hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (packingOrderedCount_pos hm).le,
    ENNReal.toReal_sum (fun i _ => h₁ i)] at hr
  simp_rw [ENNReal.toReal_sum (fun j _ => hfin _ j)] at hr
  apply packing_pair_from_average hm (fun i j => cutPackingDistance P p A (y i) (y j))
  have hh (i j : Fin m) : (if i=j then 0 else cutPackingDistance P p A (y i) (y j)) =
      (if i=j then 0 else (μ A).toReal) - (a i j).toReal := by
    by_cases h : i=j
    · simp [h,a]
    · simp only [ite_eq_right h]
      change (u i univ).toReal - ((u i ⊓ u j) univ).toReal = _
      rw [hu]; simp [a,h]
  simp_rw [hh,Finset.sum_sub_distrib]
  rw [packingOrderedCount_sum]
  linarith only [hr]

theorem balancedFraction_uniform_error {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k) :
    1 - (balancedFraction m k).toReal ≤ 1 - (1/(k:ℝ)) + 1/((m:ℝ)-1) := by
  let a : ℝ := (m/k : ℕ)
  let r : ℝ := (m%k : ℕ)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : r ≤ k := by
    dsimp [r]
    exact_mod_cast (Nat.mod_lt m hk).le
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hM : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : (k:ℝ)*a+r = m := by dsimp [a,r]; exact_mod_cast Nat.div_add_mod m k
  have hB : (k:ℝ)*(balancedPairCount m k+(m:ℝ)) - (m:ℝ)^2 = r*((k:ℝ)-r) := by
    unfold balancedPairCount
    change (k:ℝ)*((k:ℝ)*a*(a-1)+2*a*r+(m:ℝ))-(m:ℝ)^2 = _
    rw [← hdiv]
    ring
  have hbase : (0:ℝ) ≤ balancedPairCount m k := (balancedPairCount_bounds m k hk).1
  have h1 : (1:ℝ) / (k:ℝ) - 1 / ((m:ℝ)-1) ≤ balancedPairCount m k / packingOrderedCount m := by
    apply (le_div_iff₀ (packingOrderedCount_pos hm)).mpr
    have he : ((1 : ℝ) / (k:ℝ) - 1 / ((m:ℝ)-1)) * packingOrderedCount m =
        (m:ℝ)*((m:ℝ)-1)/(k:ℝ) - (m:ℝ) := by
      unfold packingOrderedCount
      have hm1 : (m : ℝ)-1 ≠ 0 := by linarith
      field_simp [hk0.ne',hm1]
    rw [he,sub_le_iff_le_add]
    apply (div_le_iff₀ hk0).mpr
    have hh := mul_nonneg hr0 (sub_nonneg.mpr hr)
    nlinarith only [hB,hh,hM]
  change 1 - (ENNReal.ofReal (balancedPairCount m k / packingOrderedCount m)).toReal ≤ _
  rw [ENNReal.toReal_ofReal (div_nonneg hbase (packingOrderedCount_pos hm).le)]
  linarith only [h1]

#print axioms DominationModel.balanced_upper_on_cut
#print axioms balancedFraction_uniform_error
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
theorem DominationModel.rankOneCut_distance_zero {A : Set X}
    (hA : MeasurableSet A) (hAL : A ⊆ L) (h1 : ∀ᵐ x ∂μ.restrict A, N x = 1) (y z : Y) :
    cutPackingDistance P p A y z = 0 := by
  let w : PositiveSimplexNormalForm P p μ A (fun j => A ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hAL) ▸ M.simplex.localizeForPacking hp hA
  obtain ⟨f,hf,he⟩ := simplexWeightLift_represents_original w hp hA M.measurableN hP y
  obtain ⟨g,hg,he'⟩ := simplexWeightLift_represents_original w hp hA M.measurableN hP z
  have ha (q : ℕ → X → ℝ≥0∞) (hq : finiteRowWeights μ A N q) :
      ∀ᵐ x ∂μ.restrict A, q 0 x = 1 ∧ ∀ j ≠ 0, q j x = 0 := by
    filter_upwards [h1,hq.2.2] with x hx hq'
    have hz (j : ℕ) (hj : j ≠ 0) : q j x = 0 := hq.2.1 x j (by rw [hx]; omega)
    exact ⟨(tsum_eq_single 0 hz).symm.trans hq',hz⟩
  have hh := simplexWeightLift_pairOverlap w hp hA M.measurableN hf hg
  rw [he,he'] at hh
  have he1 : (∫⁻ x, ∑' j, min (f j x) (g j x) ∂(μ.restrict A)) = μ A := by
    calc
      _ = ∫⁻ _ : X, (1:ℝ≥0∞) ∂(μ.restrict A) := by
        apply lintegral_congr_ae
        filter_upwards [ha f hf,ha g hg] with x hx hy
        rw [tsum_eq_single 0 (fun j hj => by simp [hx.2 j hj]),hx.1,hy.1,min_self]
      _ = _ := by simp
  have hMass : ((P y).restrict (p ⁻¹' A)) univ = μ A := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,← Measure.restrict_map hp hA,hP]
    simp
  rw [cutPackingDistance,overlapDistance,hMass,hh,he1,sub_self]

include hp hP M in
theorem DominationModel.asymptotic_pair_on_cut {A : Set X} (hA : MeasurableSet A) (hAL : A ⊆ L)
    {m : ℕ} (hm : 2 ≤ m) (y : Fin m → Y) :
    ∃ i j, i ≠ j ∧ cutPackingDistance P p A (y i) (y j) ≤
      (∫⁻ x in A, 1 - (N x : ℝ≥0∞)⁻¹ ∂μ).toReal + (μ A).toReal / ((m : ℝ)-1) := by
  have hpos : ∀ᵐ x ∂μ.restrict A, 0 < N x := by
    rw [← Measure.restrict_restrict_of_subset hAL]
    exact ae_restrict_of_ae M.positiveN
  obtain ⟨i,j,hij,hD⟩ := M.balanced_upper_on_cut hp hP hA hAL hm y
  refine ⟨i,j,hij,hD.trans ?_⟩
  let f (x : X) := balancedFraction m (N x)
  have hf : Measurable f := (measurable_of_countable (f := balancedFraction m)).comp M.measurableN
  have hI : balancedLayerOverlap μ A N m = ∫⁻ x in A, f x ∂μ := by
    unfold balancedLayerOverlap f
    rw [rankBlock_measure_sum μ hA M.measurableN hpos,lintegral_sum_measure]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (positiveRankBlock_measurable hA M.measurableN k)
      (g := fun _ => balancedFraction m (k+1)) (fun x hx => by rw [hx.2]),setLIntegral_const,mul_comm]
  let d := ∫⁻ x in A, (1-f x) ∂μ
  let b := ∫⁻ x in A, (1-(N x : ℝ≥0∞)⁻¹) ∂μ
  have he : (∫⁻ x in A, f x ∂μ) + d = μ A := by
    unfold d
    rw [← lintegral_add_left hf]
    calc
      _ = ∫⁻ _ in A, (1:ℝ≥0∞) ∂μ := lintegral_congr_ae
        (hpos.mono fun x hx => add_tsub_cancel_of_le (balancedFraction_bounds hm hx))
      _ = _ := by simp
  have hle : (∫⁻ x in A, f x ∂μ) ≤ μ A := (le_add_right le_rfl).trans_eq he
  have he' : μ A - (∫⁻ x in A, f x ∂μ) = d := by
    rw [← he,ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top (measure_ne_top _ _) hle)]
  rw [hI,← ENNReal.toReal_sub_of_le hle (measure_ne_top μ A),he']
  let e := ENNReal.ofReal (1 / ((m:ℝ)-1))
  have hmR : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hEr : e.toReal = 1 / ((m:ℝ)-1) := ENNReal.toReal_ofReal (div_nonneg (by norm_num) (by linarith))
  have hfinN (x : X) (hx : 0 < N x) : (N x : ℝ≥0∞)⁻¹ ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr (by simp [Nat.ne_of_gt hx])
  have hpt : ∀ᵐ x ∂μ.restrict A, 1-f x ≤ (1-(N x : ℝ≥0∞)⁻¹)+e := by
    filter_upwards [hpos] with x hx
    apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self,ENNReal.ofReal_ne_top⟩)).mp
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ENNReal.ofReal_ne_top,hEr,
      ENNReal.toReal_sub_of_le (balancedFraction_bounds hm hx) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_le_of_lt hx)) ENNReal.one_ne_top,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]
    simpa [f,one_div] using balancedFraction_uniform_error hm hx
  have hb : d ≤ b + e * μ A := by
    have hf' : Measurable (fun x : X => 1 - (N x : ℝ≥0∞)⁻¹) :=
      (measurable_of_countable (f := fun n : ℕ => 1 - (n : ℝ≥0∞)⁻¹)).comp M.measurableN
    have hh := lintegral_mono_ae hpt
    rwa [lintegral_add_left hf',setLIntegral_const] at hh
  have hfinb : b ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ A) (by
      calc
        b ≤ ∫⁻ _ in A, (1:ℝ≥0∞) ∂μ := lintegral_mono fun _ => tsub_le_self
        _ = _ := by simp)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hfinb,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)⟩) hb
  rw [ENNReal.toReal_add hfinb (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)),
    ENNReal.toReal_mul,hEr] at ht
  simpa [div_eq_mul_inv,mul_comm] using ht

/-- A quantitative finite pigeonhole result in the precise direction
used to pass from same-code finite sublists to a packing upper bound. -/
theorem packing_fiber_exists {n d r : ℕ} (w : Fin n → Fin d) (hr : 0 < r)
    (h : d*(r-1) < n) : ∃ (a : Fin d) (e : Fin r ↪ Fin n), ∀ i, w (e i) = a := by
  classical
  have hm : ∃ a : Fin d, r ≤ packingOccupancy w a := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => show packingOccupancy w a ≤ r-1 by
      have := hn a; omega)
    rw [packingOccupancy_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul] at hs
    exact (not_lt_of_ge hs) h
  obtain ⟨a,ha⟩ := hm
  let B := Finset.univ.filter fun i => w i = a
  let e := Fintype.equivFin B
  have hB : r ≤ Fintype.card B := by
    rw [Fintype.card_coe]
    exact ha
  refine ⟨a,⟨fun i => (e.symm (Fin.castLE hB i)).val,?_⟩,?_⟩
  · intro i j h
    apply Fin.ext (n := r)
    have hh := e.symm.injective (Subtype.ext h)
    exact congrArg (fun x : Fin (Fintype.card B) => x.val) hh
  · intro i
    exact (Finset.mem_filter.mp (e.symm (Fin.castLE hB i)).property).2

#print axioms DominationModel.asymptotic_pair_on_cut
#print axioms packing_fiber_exists
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

def packingBranch (L : Set X) (N : X → ℕ) : Set X := L ∩ {x | 2 ≤ N x}

def packingAtomUnion (A : ℕ → Set X) : Set X := ⋃ j, A j

def packingDiffuse (L : Set X) (N : X → ℕ) (A : ℕ → Set X) : Set X :=
  packingBranch L N \ packingAtomUnion A

def packingInfiniteMinimum (P : Y → Measure S) (y : ℕ → Y) : ℝ :=
  ⨅ i : {ij : ℕ × ℕ // ij.1 ≠ ij.2}, overlapDistance (P (y i.1.1)) (P (y i.1.2))

def packingInfinite (P : Y → Measure S) : ℝ :=
  ⨆ y : ℕ → Y, packingInfiniteMinimum P y

theorem packingBranch_measurable {L : Set X} (hL : MeasurableSet L) {N : X → ℕ}
    (hN : Measurable N) : MeasurableSet (packingBranch L N) :=
  hL.inter (hN (Set.to_countable {n : ℕ | 2 ≤ n}).measurableSet)

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
theorem DominationModel.metric_branch_decompose (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i)) (hAL : ∀ i, A i ⊆ packingBranch L N)
    (y z : Y) :
    overlapDistance (P y) (P z) ≤ cutPackingDistance P p (packingAtomUnion A) y z +
      cutPackingDistance P p (packingDiffuse L N A) y z + (μ U).toReal := by
  let W := packingAtomUnion A
  let B := packingBranch L N
  let G := packingDiffuse L N A
  let R := L \ B
  have hW : MeasurableSet W := MeasurableSet.iUnion fun i => (hA i).elim
    (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1)
  have hB : MeasurableSet B := packingBranch_measurable M.measurableL M.measurableN
  have hR : MeasurableSet R := M.measurableL.diff hB
  have hWB : W ⊆ B := iUnion_subset hAL
  have hBL : B ⊆ L := inter_subset_left
  have hr1 : ∀ᵐ x ∂μ.restrict R, N x = 1 := by
    have ht : ∀ᵐ x ∂μ.restrict R, 0 < N x := by
      rw [← Measure.restrict_restrict_of_subset (show R ⊆ L from sdiff_subset)]
      exact ae_restrict_of_ae M.positiveN
    filter_upwards [ht,ae_restrict_mem hR] with x hx hr
    have he : ¬ 2 ≤ N x := fun he => hr.2 ⟨hr.1,he⟩
    omega
  have hz := M.rankOneCut_distance_zero hp hP hR (show R ⊆ L from sdiff_subset) hr1 y z
  have hcut : overlapDistance (P y) (P z) = cutPackingDistance P p L y z +
      cutPackingDistance P p Lᶜ y z := by
    unfold cutPackingDistance
    rw [preimage_compl]
    exact overlapDistance_cut_add _ _ (hp M.measurableL)
  have hu := cutPackingDistance_le_base hp hP M.measurableL.compl y z
  have he : μ Lᶜ = μ U := by
    have he := congrArg (fun u : Measure X => u univ) M.complements
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using he
  change _ ≤ cutPackingDistance P p W y z + cutPackingDistance P p G y z + _
  rw [hcut,cutPackingDistance_decompose hp hB M.measurableL hBL,
    cutPackingDistance_decompose hp hW hB hWB,hz,add_zero]
  rw [he] at hu
  exact add_le_add le_rfl hu

include hp hP M in
theorem DominationModel.packingFinite_eventually_upper (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i))
    (hAL : ∀ i, A i ⊆ packingBranch L N) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, packingFinite P m ≤
      diffusePackValue μ (packingDiffuse L N A) U N + ε := by
  classical
  intro ε hε
  let G := packingDiffuse L N A
  have hG : MeasurableSet G := (packingBranch_measurable M.measurableL M.measurableN).diff
    (MeasurableSet.iUnion fun i => (hA i).elim (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1))
  have hGL : G ⊆ L := sdiff_subset.trans inter_subset_left
  obtain ⟨d,code,hcode⟩ := M.packing_atoms_finite_code hp hP A hA
    (fun i => (hAL i).trans inter_subset_left) hd (half_pos hε)
  obtain ⟨r,hr⟩ := exists_nat_gt (max (2:ℝ) (1 + 2*(μ G).toReal/ε))
  have hr2 : 2 ≤ r := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hr).le
  have hsmall : (μ G).toReal / ((r : ℝ)-1) ≤ ε/2 := by
    have hrp : 0 < (r : ℝ)-1 := by
      have h := (lt_of_le_of_lt (le_max_left _ _) hr)
      linarith
    apply (div_le_iff₀ hrp).mpr
    have hq := (lt_of_le_of_lt (le_max_right _ _) hr)
    have hq' : 2*(μ G).toReal/ε < (r:ℝ)-1 := by linarith only [hq]
    have hq'' := (div_lt_iff₀ hε).mp hq'
    nlinarith only [hq'']
  refine eventually_atTop.mpr ⟨max 2 (d*(r-1)+1),fun m hm => ?_⟩
  have hcard : d*(r-1) < m := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hm)
  have hf (y : Fin m → Y) : packingFiniteMinimum P m y ≤ diffusePackValue μ G U N + ε := by
    obtain ⟨a,e,he⟩ := packing_fiber_exists (fun i => code (y i)) (by omega : 0 < r) hcard
    obtain ⟨i,j,hij,hGpair⟩ := M.asymptotic_pair_on_cut hp hP hG hGL hr2 (y ∘ e)
    have hAclose := hcode (y (e i)) (y (e j)) ((he i).trans (he j).symm)
    have hD := M.metric_branch_decompose hp hP A hA hAL (y (e i)) (y (e j))
    have hreal : (∫⁻ x in G, 1-(N x : ℝ≥0∞)⁻¹ ∂μ) ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ G)
      ((lintegral_mono (f := fun x : X => 1-(N x : ℝ≥0∞)⁻¹) (g := fun _ => 1) fun _ => tsub_le_self).trans_eq
        (by rw [setLIntegral_const,one_mul]))
    rw [diffusePackValue,ENNReal.toReal_add (measure_ne_top μ U) hreal]
    apply (ciInf_le ⟨0,fun _ ⟨j,hj⟩ => hj ▸ overlapDistance_nonneg _ _⟩
      (⟨(e i,e j),fun h => hij (e.injective h)⟩ : PackingDistinctPair m)).trans
    change overlapDistance (P (y (e i))) (P (y (e j))) ≤ _
    change cutPackingDistance P p (packingAtomUnion A) (y (e i)) (y (e j)) ≤ ε/2 at hAclose
    change cutPackingDistance P p (packingDiffuse L N A) (y (e i)) (y (e j)) ≤ _ at hGpair
    linarith only [hAclose,hD,hGpair,hsmall]
  exact ciSup_le hf

include hp hP hFull M in
theorem DominationModel.packing_limit_and_infinite (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i)) (hAL : ∀ i, A i ⊆ packingBranch L N)
    (hd : Pairwise (Function.onFun Disjoint A)) (hDiffuse : EventAtomlessOn μ (packingDiffuse L N A)) :
    Tendsto (packingFinite P) atTop (nhds (diffusePackValue μ (packingDiffuse L N A) U N)) ∧
      packingInfinite P = diffusePackValue μ (packingDiffuse L N A) U N := by
  classical
  let G := packingDiffuse L N A
  have hG : MeasurableSet G := (packingBranch_measurable M.measurableL M.measurableN).diff
    (MeasurableSet.iUnion fun i => (hA i).elim (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1))
  have hGL : G ⊆ L := sdiff_subset.trans inter_subset_left
  obtain ⟨y,hy⟩ := M.diffusePack_realized hp hP hFull hG hGL hDiffuse
  let b := diffusePackValue μ G U N
  have hPN (m : ℕ) (hm : 2 ≤ m) : b ≤ packingFinite P m := by
    let y' (i : Fin m) := y i.val
    let z₀ : Fin m := ⟨0,by omega⟩
    let z₁ : Fin m := ⟨1,by omega⟩
    let : Nonempty (PackingDistinctPair m) := ⟨⟨(z₀,z₁),fun he => by
      have he' := congrArg Fin.val he
      simp [z₀,z₁] at he'⟩⟩
    have hmi : b ≤ packingFiniteMinimum P m y' := le_ciInf fun i => by
      exact (hy _ _ (fun h => i.2 (Fin.ext h))).ge
    have hdBound (x : Fin m → Y) : packingFiniteMinimum P m x ≤ (μ univ).toReal := by
      let i : PackingDistinctPair m := Classical.choice ‹Nonempty (PackingDistinctPair m)›
      exact (ciInf_le ⟨0,fun _ ⟨j,hj⟩ => hj ▸ overlapDistance_nonneg _ _⟩ i).trans
        ((overlapDistance_le_mass _ _).trans_eq (congrArg ENNReal.toReal (domination_liftMass P hp μ hP _)))
    exact hmi.trans (le_ciSup ⟨_,fun _ ⟨x,hx⟩ => hx ▸ hdBound x⟩ y')
  have hLim : Tendsto (packingFinite P) atTop (nhds b) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      exact eventually_atTop.mpr ⟨2,fun m hm => hx.trans_le (hPN m hm)⟩
    · intro x hx
      filter_upwards [M.packingFinite_eventually_upper hp hP A hA hAL hd ((x-b)/2) (half_pos
        (sub_pos.mpr hx))] with m hm
      apply hm.trans_lt
      change b+(x-b)/2 < x
      linarith
  refine ⟨hLim,?_⟩
  have hUp (y : ℕ → Y) : packingInfiniteMinimum P y ≤ b := by
    have hSeq (m : ℕ) (hm : 2 ≤ m) : packingInfiniteMinimum P y ≤ packingFinite P m := by
      let z₀ : Fin m := ⟨0,by omega⟩
      let z₁ : Fin m := ⟨1,by omega⟩
      let : Nonempty (PackingDistinctPair m) := ⟨⟨(z₀,z₁),fun he => by
        have he' := congrArg Fin.val he
        simp [z₀,z₁] at he'⟩⟩
      have hmi : packingInfiniteMinimum P y ≤ packingFiniteMinimum P m (fun i => y i.val) := by
        apply le_ciInf
        intro i
        exact ciInf_le ⟨0,fun _ ⟨j,hj⟩ => hj ▸ overlapDistance_nonneg _ _⟩
          (⟨(i.1.1.val,i.1.2.val),fun hh => i.2 (Fin.ext hh)⟩ : {ij : ℕ × ℕ // ij.1 ≠ ij.2})
      have hdBound (x : Fin m → Y) : packingFiniteMinimum P m x ≤ (μ univ).toReal := by
        let i : PackingDistinctPair m := Classical.choice ‹Nonempty (PackingDistinctPair m)›
        exact (ciInf_le ⟨0,fun _ ⟨j,hj⟩ => hj ▸ overlapDistance_nonneg _ _⟩ i).trans
          ((overlapDistance_le_mass _ _).trans_eq (congrArg ENNReal.toReal (domination_liftMass P hp μ hP _)))
      exact hmi.trans (le_ciSup ⟨_,fun _ ⟨x,hx⟩ => hx ▸ hdBound x⟩ _)
    exact ge_of_tendsto hLim (eventually_atTop.mpr ⟨2,fun m hm => hSeq m hm⟩)
  let : Nonempty {ij : ℕ × ℕ // ij.1 ≠ ij.2} := ⟨⟨(0,1),by decide⟩⟩
  have hLo : b ≤ packingInfiniteMinimum P y := le_ciInf fun i => (hy _ _ i.2).ge
  exact le_antisymm (ciSup_le hUp) (hLo.trans (le_ciSup ⟨b,fun _ ⟨z,hz⟩ => hz ▸ hUp z⟩ y))

#print axioms DominationModel.packing_limit_and_infinite
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 120000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
theorem DominationModel.uniform_partial_radius {G : Set X} (hG : MeasurableSet G) (hGL : G ⊆ L) :
    ∃ v : Measure S, CountablyGeneratedAC P v ∧ v.map p = μ.restrict G ∧
      ∀ y, overlapDistance ((P y).restrict (p ⁻¹' G)) v ≤
        (∫⁻ x in G, 1-(N x : ℝ≥0∞)⁻¹ ∂μ).toReal := by
  let z : PositiveSimplexNormalForm P p μ G (fun j => G ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hGL) ▸ M.simplex.localizeForPacking hp hG
  have hpos : ∀ᵐ x ∂μ.restrict G, 0 < N x := by
    rw [← Measure.restrict_restrict_of_subset hGL]
    exact ae_restrict_of_ae M.positiveN
  let w := finiteUniformWeight N
  have hw := uniformWeights_are_weights μ M.measurableN hpos
  let v := simplexWeightLift z w
  have hv := simplexWeightLift_exact z hp hG M.measurableN hw
  refine ⟨v,hv.2,hv.1,?_⟩
  intro y
  obtain ⟨f,hf,he⟩ := simplexWeightLift_represents_original z hp hG M.measurableN hP y
  have hbound : (∫⁻ x in G, (N x : ℝ≥0∞)⁻¹ ∂μ) ≤ ((P y).restrict (p ⁻¹' G) ⊓ v) univ := by
    rw [← he,show v = simplexWeightLift z w from rfl,
      simplexWeightLift_pairOverlap z hp hG M.measurableN hf hw]
    apply lintegral_mono_ae
    filter_upwards [hpos,hf.2.2] with x hx hx'
    have h := finiteWeightFloor_overlap f w (hf.2.1 x) hx'
    rwa [uniformFloor_eq hx] at h
  have hM : ((P y).restrict (p ⁻¹' G)) univ = μ G := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,← Measure.restrict_map hp hG,hP]
    simp
  let a := ∫⁻ x in G, (N x : ℝ≥0∞)⁻¹ ∂μ
  let b := ∫⁻ x in G, (1 - (N x : ℝ≥0∞)⁻¹) ∂μ
  have hI : a+b = μ G := by
    unfold a b
    have hm : Measurable (fun x : X => (N x : ℝ≥0∞)⁻¹) :=
      (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp M.measurableN
    rw [← lintegral_add_left hm]
    calc
      _ = ∫⁻ _ in G, (1:ℝ≥0∞) ∂μ := lintegral_congr_ae
        (hpos.mono fun x hx => add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_le_of_lt hx)))
      _ = _ := by simp
  have ha : a ≤ μ G := (le_add_right le_rfl).trans_eq hI
  have he' : (μ G).toReal - a.toReal = b.toReal := by
    rw [← ENNReal.toReal_sub_of_le ha (measure_ne_top μ G),← hI,
      ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top (measure_ne_top μ G) ha)]
  let : IsFiniteMeasure v := measure_solidHull_finite hp (hv.1.trans_le Measure.restrict_le_self)
  have ht := ENNReal.toReal_mono (measure_ne_top (((P y).restrict (p ⁻¹' G)) ⊓ v) univ) hbound
  rw [overlapDistance,hM,← he']
  exact sub_le_sub_left ht _

include hp hP hFull M in
theorem DominationModel.packing_cover_upper (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i))
    (hAL : ∀ i, A i ⊆ packingBranch L N) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → Y), ∀ y, ∃ i,
      overlapDistance (P y) (P (c i)) ≤ diffusePackValue μ (packingDiffuse L N A) U N + ε := by
  classical
  intro ε hε
  let G := packingDiffuse L N A
  let W := packingAtomUnion A
  have hG : MeasurableSet G := (packingBranch_measurable M.measurableL M.measurableN).diff
    (MeasurableSet.iUnion fun i => (hA i).elim (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1))
  have hGL : G ⊆ L := sdiff_subset.trans inter_subset_left
  have hWG : W ⊆ Gᶜ := fun x hx hy => hy.2 hx
  obtain ⟨m,code,hcode⟩ := M.packing_atoms_finite_code hp hP A hA
    (fun i => (hAL i).trans inter_subset_left) hd hε
  obtain ⟨v,hv,hm,hdist⟩ := M.uniform_partial_radius hp hP hG hGL
  let r (i : Fin m) := if h : ∃ y, code y = i then Classical.choose h else Classical.choice ‹Nonempty Y›
  have hr (y : Y) : code (r (code y)) = code y := by
    unfold r
    have hx : ∃ y', code y' = code y := ⟨y,rfl⟩
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx
  let u (i : Fin m) := (P (r i)).restrict (p ⁻¹' Gᶜ)
  have hu (i : Fin m) : CountablyGeneratedAC P (u i) :=
    (CountablyGeneratedAC.generator P (r i)).mono Measure.restrict_le_self
  have hU (i : Fin m) : (u i).map p = μ.restrict Gᶜ := by
    change ((P (r i)).restrict (p ⁻¹' Gᶜ)).map p = _
    rw [← Measure.restrict_map hp hG.compl,hP]
  choose c hc hcG hcU using fun i =>
    domination_finitePartial_patch P hp μ hFull hG v hv hm (u i) (hu i) (hU i)
  refine ⟨m,c,fun y => ⟨code y,?_⟩⟩
  have hA' := hcode y (r (code y)) (hr y).symm
  have he : cutPackingDistance P p W y (c (code y)) = cutPackingDistance P p W y (r (code y)) := by
    unfold cutPackingDistance
    have hh := congrArg (fun m : Measure S => m.restrict (p ⁻¹' W)) (hcU (code y))
    change ((P (c (code y))).restrict (p ⁻¹' Gᶜ)).restrict (p ⁻¹' W) =
      ((P (r (code y))).restrict (p ⁻¹' Gᶜ)).restrict (p ⁻¹' W) at hh
    simp only [Measure.restrict_restrict_of_subset (preimage_mono hWG)] at hh
    rw [hh]
  have hf : cutPackingDistance P p G y (c (code y)) ≤
      (∫⁻ x in G, 1-(N x : ℝ≥0∞)⁻¹ ∂μ).toReal := by rw [cutPackingDistance,hcG]; exact hdist y
  have hb := M.metric_branch_decompose hp hP A hA hAL y (c (code y))
  change _ ≤ cutPackingDistance P p W y (c (code y)) + cutPackingDistance P p G y (c (code y)) + _ at hb
  rw [he] at hb
  unfold diffusePackValue
  rw [ENNReal.toReal_add (measure_ne_top μ U) (ne_top_of_le_ne_top (measure_ne_top μ G) (by
    calc
      (∫⁻ x in G, 1-(N x : ℝ≥0∞)⁻¹ ∂μ) ≤ ∫⁻ _ in G, (1:ℝ≥0∞) ∂μ := lintegral_mono fun _ => tsub_le_self
      _ = _ := by simp))]
  change cutPackingDistance P p W y (r (code y)) ≤ ε at hA'
  linarith only [hb,hA',hf]

#print axioms DominationModel.uniform_partial_radius
#print axioms DominationModel.packing_cover_upper
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J] [Nonempty J]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

theorem EventAtomlessOn.simple_balanced_payoff {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    (f : I → J → SimpleFunc X ℝ≥0∞) :
    ∃ A : MeasureCellPartition E J, ∀ i j,
      (∫⁻ x in A.cells j, f i j x ∂μ) =
        (∫⁻ x in E, f i j x ∂μ) / (Fintype.card J : ℝ≥0∞) := by
  classical
  let V := ∀ i, ∀ j, ↑(range (f i j))
  let : ∀ i j, Finite ↑(range (f i j)) := fun i j => (f i j).finite_range.to_subtype
  let : ∀ i j, Fintype ↑(range (f i j)) := fun _ _ => Fintype.ofFinite _
  let W (t : V) := E ∩ ⋂ i, ⋂ j, {x | f i j x = (t i j).1}
  have hW (t : V) : MeasurableSet (W t) :=
    hE.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (f i j).measurable measurable_const)
  have hWS (t : V) : W t ⊆ E := inter_subset_left
  have hEval (t : V) (i : I) (j : J) (x : X) (hx : x ∈ W t) : f i j x = (t i j).1 :=
    mem_iInter.mp (mem_iInter.mp hx.2 i) j
  have hd : Pairwise (Function.onFun Disjoint W) := by
    intro t u htu
    exact disjoint_left.mpr (fun x hx hy => htu
      (funext fun i => funext fun j => Subtype.ext ((hEval t i j x hx).symm.trans (hEval u i j x hy))))
  have hc : (⋃ t, W t) = E := by
    refine subset_antisymm (iUnion_subset hWS) ?_
    intro x hx
    refine mem_iUnion.mpr ⟨fun i j => ⟨f i j x,mem_range_self x⟩,hx,mem_iInter.mpr (fun i =>
      mem_iInter.mpr fun j => rfl)⟩
  choose B hB using fun t : V => (h.mono (hWS t)).equal_partition (hW t) J
  let A (j : J) := ⋃ t : V, (B t).cells j
  have hA (j : J) : MeasurableSet (A j) := MeasurableSet.iUnion fun _ => (B _).measurable _
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu⟩ := mem_iUnion.mp hy
    by_cases htu : t = u
    · subst u
      exact disjoint_left.mp ((B t).disjoint hij) ht hu
    · exact disjoint_left.mp (hd htu) ((B t).sub i ht) ((B u).sub j hu)
  have hAc : (⋃ j, A j) = E := by
    change (⋃ j, ⋃ t, (B t).cells j) = _
    rw [iUnion_comm]
    simp_rw [(B _).cover]
    exact hc
  refine ⟨⟨A,hA,hAd,hAc⟩,?_⟩
  intro i j
  have h₁ : μ.restrict (A j) = Measure.sum (fun t : V => μ.restrict ((B t).cells j)) :=
    Measure.restrict_iUnion (fun t u htu => (hd htu).mono ((B t).sub j) ((B u).sub j))
      (fun t => (B t).measurable j)
  have h₂ : μ.restrict E = Measure.sum (fun t => μ.restrict (W t)) :=
    hc ▸ Measure.restrict_iUnion hd hW
  rw [h₁,h₂,lintegral_sum_measure,lintegral_sum_measure]
  have he₁ (t : V) : (∫⁻ x in (B t).cells j, f i j x ∂μ) =
      (t i j).1 * (μ (W t) / (Fintype.card J : ℝ≥0∞)) := by
    rw [setLIntegral_congr_fun ((B t).measurable j) (fun x hx => hEval t i j x ((B t).sub j hx)),
      setLIntegral_const,hB t j]
  have he₂ (t : V) : (∫⁻ x in W t, f i j x ∂μ) = (t i j).1 * μ (W t) := by
    rw [setLIntegral_congr_fun (hW t) (fun x hx => hEval t i j x hx),setLIntegral_const]
  simp_rw [he₁,he₂,ENNReal.div_eq_inv_mul]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun t => by ac_rfl)

theorem EventAtomlessOn.balanced_payoff_approx {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    (f : I → J → X → ℝ≥0∞) (hf : ∀ i j, Measurable (f i j))
    (hBound : ∀ i j, f i j ≤ᵐ[μ.restrict E] 1)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ A : MeasureCellPartition E J, ∀ i,
      (∑ j, ∫⁻ x in A.cells j, f i j x ∂μ) ≤
        (∑ j, ∫⁻ x in E, f i j x ∂μ) / (Fintype.card J : ℝ≥0∞) + ε := by
  let d := ε / (Fintype.card J : ℝ≥0∞)
  have hd : 0 < d := ENNReal.div_pos he.ne' (by simp)
  have hFin (i j) : (∫⁻ x in E, f i j x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ E) (by
      have h := lintegral_mono_ae (hBound i j)
      change (∫⁻ x in E, f i j x ∂μ) ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ at h
      rwa [setLIntegral_const,one_mul] at h)
  have hex (i j) : ∃ n, (∫⁻ x in E, f i j x ∂μ) ≤
      (∫⁻ x in E, SimpleFunc.eapprox (f i j) n x ∂μ) + d := by
    by_contra h₀
    push Not at h₀
    have hh := iSup_le (fun n => (h₀ n).le)
    have hEq : (⨆ n, ∫⁻ x in E, SimpleFunc.eapprox (f i j) n x ∂μ) =
        ∫⁻ x in E, f i j x ∂μ := by
      rw [lintegral_eq_iSup_eapprox_lintegral (hf i j)]
      simp_rw [SimpleFunc.lintegral_eq_lintegral]
    rw [← ENNReal.iSup_add,hEq] at hh
    exact (not_le_of_gt (ENNReal.lt_add_right (hFin i j) hd.ne')) hh
  choose n hn using hex
  let g (i j) := SimpleFunc.eapprox (f i j) (n i j)
  have hle (i j x) : g i j x ≤ f i j x := by
    rw [← SimpleFunc.iSup_eapprox_apply (hf i j) x]
    exact le_iSup (fun n => SimpleFunc.eapprox (f i j) n x) (n i j)
  obtain ⟨A,hA⟩ := h.simple_balanced_payoff hE g
  have hdiff (i j) : (∫⁻ x in E, f i j x - g i j x ∂μ) ≤ d := by
    have hfin : (∫⁻ x in E, g i j x ∂μ) ≠ ∞ :=
      ne_top_of_le_ne_top (hFin i j) (lintegral_mono (hle i j))
    rw [lintegral_sub (g i j).measurable hfin (ae_of_all _ (hle i j))]
    exact tsub_le_iff_right.mpr (by simpa [g,add_comm] using hn i j)
  have hj (i j) : (∫⁻ x in A.cells j, f i j x ∂μ) ≤
      (∫⁻ x in E, f i j x ∂μ) / (Fintype.card J : ℝ≥0∞) + d := by
    have heq (x : X) : f i j x = g i j x + (f i j x - g i j x) :=
      (add_tsub_cancel_of_le (hle i j x)).symm
    nth_rw 1 [lintegral_congr heq]
    rw [lintegral_add_left (g i j).measurable,hA i j]
    refine add_le_add (ENNReal.div_le_div_right (lintegral_mono (hle i j)) _)
      (?_ : (∫⁻ x in A.cells j, f i j x - g i j x ∂μ) ≤ d)
    exact (lintegral_mono' (Measure.restrict_mono (A.sub j) le_rfl) le_rfl).trans (hdiff i j)
  refine ⟨A,fun i => (Finset.sum_le_sum (fun j _ => hj i j)).trans_eq ?_⟩
  simp_rw [Finset.sum_add_distrib,ENNReal.div_eq_inv_mul,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.mul_div_cancel (by exact_mod_cast Fintype.card_ne_zero (α := J)) (by simp)]

#print axioms EventAtomlessOn.simple_balanced_payoff
#print axioms EventAtomlessOn.balanced_payoff_approx
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X] [Fintype I]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
/-- Simultaneous lower-bound witness on the diffuse finite-rank patch;
the output is an actual partial law with its exact base marginal. -/
theorem DominationModel.diffuse_menu_overlap {G : Set X} (hG : MeasurableSet G)
    (hGL : G ⊆ L) (hD : EventAtomlessOn μ G)
    (y : I → Y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Measure S, CountablyGeneratedAC P v ∧ v.map p = μ.restrict G ∧
      ∀ i, (v ⊓ (P (y i)).restrict (p ⁻¹' G)) univ ≤
        (∫⁻ x in G, (N x : ℝ≥0∞)⁻¹ ∂μ) + ε := by
  classical
  let z : PositiveSimplexNormalForm P p μ G (fun j => G ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hGL) ▸ M.simplex.localizeForPacking hp hG
  have hpos : ∀ᵐ x ∂μ.restrict G, 0 < N x := by
    rw [← Measure.restrict_restrict_of_subset hGL]
    exact ae_restrict_of_ae M.positiveN
  choose f hf he using fun i => simplexWeightLift_represents_original z hp hG M.measurableN hP (y i)
  let B (k : ℕ) := positiveRankBlock G N k
  have hBm (k : ℕ) := positiveRankBlock_measurable hG M.measurableN k
  have hBG (k : ℕ) : B k ⊆ G := inter_subset_left
  let δ := ε / (μ G + 1)
  have hδ : 0 < δ := ENNReal.div_pos hε.ne'
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.one_ne_top⟩)
  have hBnd (k : ℕ) (i : I) (j : Fin (k+1)) :
      (fun x => f i j.val x) ≤ᵐ[μ.restrict (B k)] 1 := by
    rw [← Measure.restrict_restrict_of_subset (hBG k)]
    exact ae_restrict_of_ae ((hf i).2.2.mono fun x hx => (ENNReal.le_tsum j.val).trans_eq hx)
  have hBase (k : ℕ) (i : I) :
      (∑ j : Fin (k+1), ∫⁻ x in B k, f i j.val x ∂μ) = μ (B k) := by
    rw [← lintegral_finsetSum (Finset.univ : Finset (Fin (k+1))) (fun j _ => (hf i).1 j.val)]
    calc
      _ = ∫⁻ _ in B k, (1:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        have hx : ∀ᵐ x ∂μ.restrict (B k), ∑' j, f i j x = 1 := by
          rw [← Measure.restrict_restrict_of_subset (hBG k)]
          exact ae_restrict_of_ae (hf i).2.2
        filter_upwards [hx,ae_restrict_mem (hBm k)] with x hx hb
        have hn (j : ℕ) (hj : j ∉ Finset.range (k+1)) : f i j x = 0 :=
          (hf i).2.1 x j (by rw [hb.2]; exact fun h => hj (Finset.mem_range.mpr h))
        have hsum : (∑' j : ℕ, f i j x) = ∑ j ∈ Finset.range (k+1), f i j x := tsum_eq_sum hn
        rw [Fin.sum_univ_eq_sum_range (fun j => f i j x) (k+1),← hsum,hx]
      _ = _ := by simp
  have hparts (k : ℕ) : ∃ A : MeasureCellPartition (B k) (Fin (k+1)), ∀ i,
      (∑ j, ∫⁻ x in A.cells j, f i j.val x ∂μ) ≤ μ (B k) / (k+1 : ℕ) + δ * μ (B k) := by
    by_cases hzero : μ (B k) = 0
    · let A := MeasureCellPartition.pure (B k) (hBm k) (0 : Fin (k+1))
      refine ⟨A,fun i => ?_⟩
      have hZ (a : Fin (k+1)) : μ.restrict (A.cells a) = 0 :=
        Measure.restrict_eq_zero.mpr (measure_mono_null (A.sub a) hzero)
      simp_rw [hZ,lintegral_zero_measure,Finset.sum_const_zero]
      exact zero_le
    have hp : 0 < δ * μ (B k) := by exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hδ.ne' hzero)
    obtain ⟨A,hA⟩ := (hD.mono (hBG k)).balanced_payoff_approx (hBm k)
      (fun i (a : Fin (k+1)) => f i a.val) (fun i a => (hf i).1 a.val)
      (hBnd k) hp
    refine ⟨A,fun i => ?_⟩
    simpa only [hBase k i,Fintype.card_fin] using hA i
  choose A hA using hparts
  let A' (k : ℕ) (_ : Unit) := A k
  obtain ⟨s,hsm,hs⟩ := rankBlock_selectors A'
  let ξ := simplexMaskedVertex N (s ())
  have hsa : ∀ᵐ x ∂μ.restrict G, s () x < N x := by
    filter_upwards [hpos,ae_restrict_mem hG] with x hx hxG
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    exact rankBlock_selectors_active A' s hs (k := k) ⟨hxG,hk⟩ ()
  have hξ := simplexMaskedVertex_valid M.measurableN (hsm ()) hsa
  let v := simplexWeightLift z ξ
  have hv := simplexWeightLift_exact z hp hG M.measurableN hξ
  refine ⟨v,hv.2,hv.1,fun i => ?_⟩
  have hPair := simplexWeightLift_pairOverlap z hp hG M.measurableN hξ (hf i)
  rw [he i] at hPair
  change (v ⊓ (P (y i)).restrict (p ⁻¹' G)) univ = _ at hPair
  have hSplit := rankBlock_measure_sum μ hG M.measurableN hpos
  rw [hPair]
  conv_lhs => rw [hSplit,lintegral_sum_measure]
  have hInt (k : ℕ) :
      (∫⁻ x in B k, ∑' j, min (ξ j x) (f i j x) ∂μ) =
        ∑ a : Fin (k+1), ∫⁻ x in (A k).cells a, f i a.val x ∂μ := by
    have hpoint : ∀ᵐ x ∂μ.restrict (B k), (∑' j, min (ξ j x) (f i j x)) =
        ∑ a : Fin (k+1), ((A k).cells a).indicator (f i a.val) x := by
      have hh : ∀ᵐ x ∂μ.restrict (B k), ∀ j, f i j x ≤ 1 := by
        rw [← Measure.restrict_restrict_of_subset (hBG k)]
        exact ae_restrict_of_ae ((hf i).2.2.mono fun x hx j => (ENNReal.le_tsum j).trans_eq hx)
      filter_upwards [hh,ae_restrict_mem (hBm k)] with x hle hx
      have hxA : x ∈ ⋃ a, (A k).cells a := by rwa [(A k).cover]
      obtain ⟨a,ha⟩ := mem_iUnion.mp hxA
      have hs' : s () x = a.val := hs k () a x ha
      have hpos' : a.val < N x := by rw [hx.2]; exact a.isLt
      rw [tsum_eq_single a.val (fun j hj => by
        simp [ξ,simplexMaskedVertex,simplexVertexWeights,hs',Ne.symm hj])]
      rw [Finset.sum_eq_single a]
      · simp [ξ,simplexMaskedVertex,simplexVertexWeights,hs',hpos',ha,min_eq_right (hle a.val)]
      · intro b _ hb
        exact indicator_of_notMem (fun hh => disjoint_left.mp ((A k).disjoint hb) hh ha) _
      · simp
    rw [lintegral_congr_ae hpoint,lintegral_finsetSum _
      (fun a _ => ((hf i).1 a.val).indicator ((A k).measurable a))]
    apply Finset.sum_congr rfl
    intro a _
    rw [lintegral_indicator ((A k).measurable a),Measure.restrict_restrict_of_subset ((A k).sub a)]
  change (∑' k, ∫⁻ x in B k, ∑' j, min (ξ j x) (f i j x) ∂μ) ≤ _
  rw [tsum_congr hInt]
  have hgoal : (∫⁻ x in G, (N x : ℝ≥0∞)⁻¹ ∂μ) =
      ∑' k, μ (B k) / (k+1 : ℕ) := by
    rw [hSplit,lintegral_sum_measure]
    exact tsum_congr fun k => by
      rw [setLIntegral_congr_fun (hBm k) (g := fun _ => ((k+1 : ℕ) : ℝ≥0∞)⁻¹) (fun _ hx => by rw [hx.2]),
        setLIntegral_const,ENNReal.div_eq_inv_mul]
  rw [hgoal]
  apply (ENNReal.tsum_le_tsum (fun k => hA k i)).trans
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left]
  have hsum : (∑' k, μ (B k)) = μ G := by
    have hh := congrArg (fun u : Measure X => u univ) hSplit
    simpa only [Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using hh.symm
  rw [hsum]
  apply add_le_add le_rfl
  have hF : μ G+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.one_ne_top⟩
  calc
    δ * μ G ≤ δ * (μ G+1) := mul_le_mul_right (le_add_right le_rfl) _
    _ = ε := ENNReal.div_mul_cancel (by simp) hF

#print axioms DominationModel.diffuse_menu_overlap
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP hFull M in
theorem DominationModel.packing_cover_lower [Fintype I] {G : Set X}
    (hG : MeasurableSet G) (hGL : G ⊆ L) (hD : EventAtomlessOn μ G)
    (y : I → Y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, ∀ i, diffusePackValue μ G U N - ε ≤ overlapDistance (P z) (P (y i)) := by
  classical
  let e := ENNReal.ofReal (ε/2)
  have hep : 0 < e := ENNReal.ofReal_pos.mpr (half_pos he)
  have heR : e.toReal = ε/2 := ENNReal.toReal_ofReal (half_pos he).le
  obtain ⟨v,hv,hm,hb⟩ := M.diffuse_menu_overlap hp hP hG hGL hD y hep
  let Ξ := Measure.sum (fun i => P (y i))
  let : IsFiniteMeasure Ξ := finiteMeasure_sum_fintype _
  have hΞ (i : I) : P (y i) ≤ Ξ := Measure.le_sum (fun i => P (y i)) i
  have hInf := finite_measure_inf_overlap_zero M.diffuseRow M.diffuseCarrier M.diffuseMeasurable
    M.diffuseDisjoint (fun j => (M.diffuseSpec j).2) Ξ
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp (hInf.trans_lt hep)
  let B := L \ G
  have hB : MeasurableSet B := M.measurableL.diff hG
  let u₀ := (P (Classical.choice ‹Nonempty Y›)).restrict (p ⁻¹' B)
  let u := u₀ + M.diffuseRow n
  have hu₀ : u₀.map p = μ.restrict B := by
    change ((P _).restrict (p ⁻¹' B)).map p = _
    rw [← Measure.restrict_map hp hB,hP]
  have hU : u.map p = μ.restrict Gᶜ := by
    have he : B ∪ Lᶜ = Gᶜ := by
      ext x
      simp only [B,Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff]
      constructor
      · rintro (⟨_,h⟩|h)
        · exact h
        · exact fun h' => h (hGL h')
      · intro h
        by_cases hx : x ∈ L
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr hx
    have hdis : Disjoint B Lᶜ := disjoint_left.mpr (fun x h₁ h₂ => h₂ h₁.1)
    rw [show u = u₀ + M.diffuseRow n from rfl,Measure.map_add _ _ hp,hu₀,(M.diffuseSpec n).1.2,← M.complements,
      ← Measure.restrict_union hdis M.measurableL.compl,he]
  have hu : CountablyGeneratedAC P u :=
    ((CountablyGeneratedAC.generator P (Classical.choice ‹Nonempty Y›)).mono Measure.restrict_le_self).add
      (M.diffuseSpec n).1.1
  obtain ⟨z,hz,hGz,hCR⟩ := domination_finitePartial_patch P hp μ hFull hG v hv hm u hu hU
  have hrow : (P z).restrict (p ⁻¹' Lᶜ) = M.diffuseRow n := by
    have hLcomp : (P z).restrict (p ⁻¹' Lᶜ) =
        ((P z).restrict (p ⁻¹' Gᶜ)).restrict (p ⁻¹' Lᶜ) :=
      (Measure.restrict_restrict_of_subset (preimage_mono (compl_subset_compl.mpr hGL))).symm
    rw [hLcomp,hCR,show u = u₀ + M.diffuseRow n from rfl,Measure.restrict_add]
    have he₀ : u₀.restrict (p ⁻¹' Lᶜ) = 0 := by
      change ((P (Classical.choice ‹Nonempty Y›)).restrict (p ⁻¹' B)).restrict (p ⁻¹' Lᶜ) = 0
      rw [Measure.restrict_restrict (hp M.measurableL.compl),← preimage_inter]
      have he : Lᶜ ∩ B = ∅ := by ext x; simp [B]; tauto
      rw [he,preimage_empty,Measure.restrict_empty]
    have he₁ := supported_by_base_restriction hp M.measurableL.compl
      ((M.diffuseSpec n).1.2.trans M.complements.symm)
    rw [he₀,he₁,zero_add]
  have hBase : v univ = μ G := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hm]
    simp
  let a := ∫⁻ x in G, (N x : ℝ≥0∞)⁻¹ ∂μ
  let b := ∫⁻ x in G, 1-(N x : ℝ≥0∞)⁻¹ ∂μ
  have hpos : ∀ᵐ x ∂μ.restrict G, 0 < N x := by
    rw [← Measure.restrict_restrict_of_subset hGL]
    exact ae_restrict_of_ae M.positiveN
  have heq : a+b = μ G := by
    unfold a b
    have hma : Measurable (fun x : X => (N x : ℝ≥0∞)⁻¹) :=
      (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp M.measurableN
    rw [← lintegral_add_left hma]
    calc
      _ = ∫⁻ _ in G, (1:ℝ≥0∞) ∂μ := lintegral_congr_ae
        (hpos.mono fun x hx => add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_le_of_lt hx)))
      _ = _ := by simp
  have haF : a ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ G) ((le_add_right le_rfl).trans_eq heq)
  have hbF : b ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ G) ((le_add_left le_rfl).trans_eq heq)
  have hR := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add haF hbF] at hR
  have hGdist (i : I) : b.toReal - ε/2 ≤ cutPackingDistance P p G z (y i) := by
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨haF,ENNReal.ofReal_ne_top⟩) (hb i)
    rw [ENNReal.toReal_add haF ENNReal.ofReal_ne_top,heR] at hh
    rw [cutPackingDistance,overlapDistance,hGz,hBase]
    linarith only [hh,hR]
  have hUdist (i : I) : (μ U).toReal - ε/2 ≤ cutPackingDistance P p Lᶜ z (y i) := by
    rw [cutPackingDistance,overlapDistance,hrow]
    have hMass : M.diffuseRow n univ = μ U := by
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,(M.diffuseSpec n).1.2]
      simp
    have hh : (M.diffuseRow n ⊓ (P (y i)).restrict (p ⁻¹' Lᶜ)) univ ≤ e :=
      ((inf_le_inf le_rfl (Measure.restrict_le_self.trans (hΞ i))) univ).trans hn.le
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [heR] at hh'
    rw [hMass]
    linarith only [hh']
  refine ⟨z,fun i => ?_⟩
  have hCut : overlapDistance (P z) (P (y i)) = cutPackingDistance P p L z (y i) +
      cutPackingDistance P p Lᶜ z (y i) := by
    unfold cutPackingDistance
    rw [preimage_compl]
    exact overlapDistance_cut_add _ _ (hp M.measurableL)
  have hLcut := cutPackingDistance_decompose (P := P) hp hG M.measurableL hGL z (y i)
  have hRest : 0 ≤ cutPackingDistance P p (L \ G) z (y i) := overlapDistance_nonneg _ _
  rw [diffusePackValue,ENNReal.toReal_add (measure_ne_top μ U) hbF,hCut,hLcut]
  change (μ U).toReal + b.toReal - ε ≤ _
  linarith only [hGdist i,hUdist i,hRest]

#print axioms DominationModel.packing_cover_lower
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

def packingFiniteMenuRadius (P : Y → Measure S) (n : ℕ) (c : Fin (n+1) → Y) : ℝ :=
  ⨆ y, ⨅ i, overlapDistance (P y) (P (c i))

/-- Repetitions in finite nonempty menus have no effect on the cover radius. -/
def packingCoverRadius (P : Y → Measure S) : ℝ :=
  ⨅ n, ⨅ c : Fin (n+1) → Y, packingFiniteMenuRadius P n c

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP hFull M in
theorem DominationModel.packingCoverRadius_exact (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i))
    (hAL : ∀ i, A i ⊆ packingBranch L N)
    (hd : Pairwise (Function.onFun Disjoint A)) (hD : EventAtomlessOn μ (packingDiffuse L N A)) :
    packingCoverRadius P = diffusePackValue μ (packingDiffuse L N A) U N := by
  classical
  let G := packingDiffuse L N A
  let b := diffusePackValue μ G U N
  have hG : MeasurableSet G := (packingBranch_measurable M.measurableL M.measurableN).diff
    (MeasurableSet.iUnion fun i => (hA i).elim (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1))
  have hGL : G ⊆ L := sdiff_subset.trans inter_subset_left
  have hBd (n : ℕ) (c : Fin (n+1) → Y) (y : Y) :
      (⨅ i, overlapDistance (P y) (P (c i))) ≤ (μ univ).toReal :=
    (ciInf_le ⟨0,fun _ ⟨i,hi⟩ => hi ▸ overlapDistance_nonneg _ _⟩
      (0 : Fin (n+1))).trans ((overlapDistance_le_mass _ _).trans_eq
        (congrArg ENNReal.toReal (domination_liftMass P hp μ hP y)))
  have hlow (n : ℕ) (c : Fin (n+1) → Y) : b ≤ packingFiniteMenuRadius P n c := by
    by_contra hn
    have hx : 0 < b - packingFiniteMenuRadius P n c := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨y,hy⟩ := M.packing_cover_lower hp hP hFull hG hGL hD c (half_pos hx)
    let F (z : Y) := ⨅ i, overlapDistance (P z) (P (c i))
    have hF : BddAbove (range F) := ⟨(μ univ).toReal,fun _ ⟨z,hz⟩ => hz ▸ hBd n c z⟩
    have ht : b - (b-packingFiniteMenuRadius P n c)/2 ≤ packingFiniteMenuRadius P n c :=
      (show _ ≤ F y from le_ciInf hy).trans (le_ciSup hF y)
    linarith
  change packingCoverRadius P = b
  apply le_antisymm _ (le_ciInf fun n => le_ciInf fun c => hlow n c)
  by_contra hn
  let ε := (packingCoverRadius P - b)/2
  have he : 0 < ε := half_pos (sub_pos.mpr (lt_of_not_ge hn))
  obtain ⟨m,c,hc⟩ := M.packing_cover_upper hp hP hFull A hA hAL hd ε he
  have hm : m ≠ 0 := fun hm => by
    obtain ⟨i,_⟩ := hc (Classical.choice ‹Nonempty Y›)
    exact Fin.elim0 (Fin.cast hm i)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  subst m
  have hR : packingFiniteMenuRadius P n c ≤ b + ε := by
    apply ciSup_le
    intro y
    obtain ⟨i,hi⟩ := hc y
    exact (ciInf_le ⟨0,fun _ ⟨j,hj⟩ => hj ▸ overlapDistance_nonneg _ _⟩ i).trans hi
  have hMe : packingCoverRadius P ≤ packingFiniteMenuRadius P n c := by
    unfold packingCoverRadius
    exact (ciInf_le ⟨b,fun _ ⟨n,hn⟩ => hn ▸ le_ciInf (hlow n)⟩ n).trans
      (ciInf_le ⟨b,fun _ ⟨c,hc⟩ => hc ▸ hlow n c⟩ c)
  unfold ε at hR
  have hn' : b < packingCoverRadius P := lt_of_not_ge hn
  linarith only [hR,hMe,hn']

#print axioms DominationModel.packingCoverRadius_exact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
variable {X I J : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

theorem EventAtomlessOn.disjoint_positive_cells {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E) (hEp : 0 < μ E) :
    ∃ A : ℕ → Set X, (∀ i, A i ⊆ E) ∧ (∀ i, MeasurableSet (A i)) ∧
      (∀ i, 0 < μ (A i)) ∧ Pairwise (Function.onFun Disjoint A) := by
  classical
  let V := {B : Set X // B ⊆ E ∧ MeasurableSet B ∧ 0 < μ B}
  have existsSplit (B : V) : ∃ A ⊆ B.1, MeasurableSet A ∧ 0 < μ A ∧ 0 < μ (B.1 \ A) :=
    h B.1 B.2.1 B.2.2.1 B.2.2.2
  choose step hs hsm hsp hrp using existsSplit
  let next (B : V) : V := ⟨B.1 \ step B,sdiff_subset.trans B.2.1,B.2.2.1.diff (hsm B),hrp B⟩
  let R (n : ℕ) : V := Nat.rec ⟨E,Subset.rfl,hE,hEp⟩ (fun _ => next) n
  let A (n : ℕ) := step (R n)
  have hR : Antitone (fun n => (R n).1) := antitone_nat_of_succ_le fun _ => sdiff_subset
  have hd (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro x hi hj
    have he := hR (Nat.succ_le_of_lt hij) (hs (R j) hj)
    exact he.2 hi
  exact ⟨A,fun j => (hs (R j)).trans (R j).2.1,fun j => hsm (R j),fun j => hsp (R j),
    fun i j h => (lt_or_gt_of_ne h).elim (hd i j) (fun hh => (hd j i hh).symm)⟩

def MeasureCellPartition.relabel {E : Set X} (A : MeasureCellPartition E I) (σ : I ≃ J) :
    MeasureCellPartition E J where
  cells j := A.cells (σ.symm j)
  measurable j := A.measurable _
  disjoint := fun i j h => A.disjoint (fun he => h (σ.symm.injective he))
  cover := by
    refine Eq.trans ?_ A.cover
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨j,h⟩ => ⟨σ.symm j,h⟩,fun ⟨i,h⟩ => ⟨σ i,by simpa using h⟩⟩

def MeasureCellPartition.choicesOverPieces {E : Set X} [Countable I]
    (Q : MeasureCellPartition E I) (A : ∀ i, MeasureCellPartition (Q.cells i) J) :
    MeasureCellPartition E J where
  cells j := ⋃ i, (A i).cells j
  measurable j := MeasurableSet.iUnion (fun i => (A i).measurable j)
  disjoint := by
    intro j k h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hy
    by_cases he : a = b
    · subst b
      exact disjoint_left.mp ((A a).disjoint h) ha hb
    · exact disjoint_left.mp (Q.disjoint he) ((A a).sub j ha) ((A b).sub k hb)
  cover := by
    rw [iUnion_comm]
    simp_rw [(A _).cover]
    exact Q.cover

theorem MeasureCellPartition.choicesOverPieces_agreement {E : Set X} [Countable I]
    (Q : MeasureCellPartition E I) (A B : ∀ i, MeasureCellPartition (Q.cells i) J) :
    (⋃ j, (Q.choicesOverPieces A).cells j ∩ (Q.choicesOverPieces B).cells j) =
      ⋃ i, ⋃ j, (A i).cells j ∩ (B i).cells j := by
  ext x
  simp only [MeasureCellPartition.choicesOverPieces,mem_iUnion,mem_inter_iff]
  constructor
  · rintro ⟨j,⟨a,ha⟩,⟨b,hb⟩⟩
    have he : a = b := by
      by_contra hn
      exact disjoint_left.mp (Q.disjoint hn) ((A a).sub _ ha) ((B b).sub _ hb)
    subst b
    exact ⟨a,j,ha,hb⟩
  · rintro ⟨a,j,ha,hb⟩
    exact ⟨j,⟨a,ha⟩,a,hb⟩

variable {μ : Measure X} {E : Set X} [Fintype J] [Nonempty J]

theorem UniformWordTree.bijective_readout_mass (T : UniformWordTree μ E J)
    (i j : ℕ) (hij : i ≠ j) (σ : Equiv.Perm J) :
    μ (⋃ a, T.labelEvent i a ∩ T.labelEvent j (σ a)) = μ E / (Fintype.card J : ℝ≥0∞) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact T.pairReadout_mass i j h σ
  · have he : (⋃ a, T.labelEvent i a ∩ T.labelEvent j (σ a)) =
        ⋃ b, T.labelEvent j b ∩ T.labelEvent i (σ.symm b) := by
      ext x
      simp only [mem_iUnion,mem_inter_iff]
      constructor
      · rintro ⟨a,ha,hb⟩
        exact ⟨σ a,hb,by simpa using ha⟩
      · rintro ⟨b,hb,ha⟩
        exact ⟨σ.symm b,ha,by simpa using hb⟩
    rw [he,T.pairReadout_mass j i h]

theorem UniformWordTree.avoid_pair (T : UniformWordTree μ E J)
    (a b : ℕ) (hab : a ≠ b) (σ : Equiv.Perm J) (hσ : ∀ j, σ j ≠ j) :
    ∃ Q : ℕ → MeasureCellPartition E J, ∀ i j, i ≠ j →
      μ (⋃ c, (Q i).cells c ∩ (Q j).cells c) =
        if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 0 else μ E/(Fintype.card J : ℝ≥0∞) := by
  classical
  let Q (i : ℕ) := if i = b then (T.labelPartition a).relabel σ else T.labelPartition i
  refine ⟨Q,?_⟩
  have one (i : ℕ) (hi : i ≠ b) :
      μ (⋃ c, (Q i).cells c ∩ (Q b).cells c) =
        if i=a then 0 else μ E/(Fintype.card J : ℝ≥0∞) := by
    simp only [Q,ite_eq_left rfl,ite_eq_right hi]
    by_cases hea : i=a
    · subst i
      rw [ite_eq_left rfl]
      have hz : (⋃ c, T.labelEvent a c ∩ T.labelEvent a (σ.symm c)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨c,hc,hd⟩ := mem_iUnion.mp hx
        exact disjoint_left.mp (T.labelEvent_disjoint a (fun h => hσ (σ.symm c)
          ((σ.apply_symm_apply c).trans h))) hc hd
      exact hz ▸ measure_empty
    · rw [ite_eq_right hea]
      exact T.bijective_readout_mass i a hea σ.symm
  intro i j hij
  by_cases hi : i = b
  · subst i
    rw [show (⋃ c, (Q b).cells c ∩ (Q j).cells c) =
      (⋃ c, (Q j).cells c ∩ (Q b).cells c) from by simp only [inter_comm],
      one j (Ne.symm hij)]
    by_cases he : j = a <;> simp [he,hab,hab.symm]
  · by_cases hj : j = b
    · subst j
      rw [one i hi]
      by_cases he : i = a <;> simp [he,hab,hab.symm]
    · have he : ¬ ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) := fun h => h.elim (fun h => hj h.2) (fun h => hi h.1)
      simp only [Q,ite_eq_right hi,ite_eq_right hj,ite_eq_right he]
      exact T.bijective_readout_mass i j hij (Equiv.refl J)

#print axioms EventAtomlessOn.disjoint_positive_cells
#print axioms UniformWordTree.avoid_pair
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

theorem EventAtomlessOn.strict_uniform_partitions {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hD : EventAtomlessOn μ E) (hE : MeasurableSet E) (hEp : 0 < μ E)
    (σ : Equiv.Perm J) (hσ : ∀ j, σ j ≠ j) :
    ∃ Q : ℕ → MeasureCellPartition E J, ∀ i j, i ≠ j →
      μ (⋃ a, (Q i).cells a ∩ (Q j).cells a) < μ E / (Fintype.card J : ℝ≥0∞) := by
  classical
  obtain ⟨B,hBE,hB,hBp,hBd⟩ := hD.disjoint_positive_cells hE hEp
  let T := {p : ℕ × ℕ // p.1 < p.2}
  let : Encodable T := Encodable.ofCountable T
  let C (t : T) := B (Encodable.encode t)
  let D := E \ ⋃ t, C t
  let cells : Option T → Set X := fun t => t.elim D C
  have hc (t : Option T) : cells t ⊆ E := by
    cases t with
    | none => exact sdiff_subset
    | some t => exact hBE _
  have hcm (t : Option T) : MeasurableSet (cells t) := by
    cases t with
    | none => exact hE.diff (MeasurableSet.iUnion fun _ => hB _)
    | some t => exact hB _
  have hcd : Pairwise (Function.onFun Disjoint cells) := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some t =>
        exact disjoint_left.mpr (fun _ hx hy => hx.2 (mem_iUnion_of_mem t hy))
    | some t =>
      cases j with
      | none =>
        exact disjoint_left.mpr (fun _ hx hy => hy.2 (mem_iUnion_of_mem t hx))
      | some t' =>
        exact hBd (fun he => h (congrArg some (Encodable.encode_injective he)))
  have hcc : (⋃ t, cells t) = E := by
    apply Subset.antisymm (iUnion_subset hc)
    intro x hx
    by_cases he : x ∈ ⋃ t, C t
    · obtain ⟨t,ht⟩ := mem_iUnion.mp he
      exact mem_iUnion_of_mem (some t) ht
    · exact mem_iUnion_of_mem none ⟨hx,he⟩
  let V : MeasureCellPartition E (Option T) := ⟨cells,hcm,hcd,hcc⟩
  let U (t : Option T) := Classical.choice ((hD.mono (hc t)).uniform_word_tree (hcm t) J)
  choose A hA using fun (t : T) => (U (some t)).avoid_pair t.1.1 t.1.2 t.2.ne σ hσ
  let F (i : ℕ) (t : Option T) : MeasureCellPartition (cells t) J :=
    match t with
    | none => (U none).labelPartition i
    | some t => A t i
  refine ⟨fun i => V.choicesOverPieces (F i),?_⟩
  intro i j hij
  rw [V.choicesOverPieces_agreement]
  let K (t : Option T) := ⋃ a, (F i t).cells a ∩ (F j t).cells a
  have hKs (t : Option T) : K t ⊆ cells t :=
    iUnion_subset fun a => inter_subset_left.trans ((F i t).sub a)
  have hKm (t : Option T) : MeasurableSet (K t) :=
    MeasurableSet.iUnion fun a => ((F i t).measurable a).inter ((F j t).measurable a)
  let q : ℝ≥0∞ := Fintype.card J
  have hKl (t : Option T) : μ (K t) ≤ μ (cells t) / q := by
    cases t with
    | none => exact le_of_eq ((U none).bijective_readout_mass i j hij (Equiv.refl J))
    | some t =>
      change μ (⋃ a, (A t i).cells a ∩ (A t j).cells a) ≤ _
      rw [hA t i j hij]
      split <;> simp [q]
  have hts : (∑' t, μ (cells t) / q) = μ E / q := by
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [ENNReal.tsum_mul_left,← measure_iUnion hcd hcm,hcc]
  have htF : μ E / q ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) (by dsimp [q]; exact_mod_cast (Fintype.card_ne_zero : Fintype.card J ≠ 0))
  let t : T := ⟨(min i j,max i j),min_lt_max.mpr hij⟩
  have ht : (i = t.1.1 ∧ j = t.1.2) ∨ (i = t.1.2 ∧ j = t.1.1) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl ⟨(min_eq_left h.le).symm,(max_eq_right h.le).symm⟩
    · exact Or.inr ⟨(max_eq_left h.le).symm,(min_eq_right h.le).symm⟩
  have hlt : μ (K (some t)) < μ (cells (some t)) / q := by
    change μ (⋃ a, (A t i).cells a ∩ (A t j).cells a) < _
    rw [hA t i j hij,ite_eq_left ht]
    exact ENNReal.div_pos (hBp _).ne' (by simp [q])
  have hLeftF : (∑' t, μ (K t)) ≠ ∞ :=
    ne_top_of_le_ne_top htF ((ENNReal.tsum_le_tsum hKl).trans_eq hts)
  change μ (⋃ t, K t) < _
  rw [measure_iUnion (fun a b h => (hcd h).mono (hKs a) (hKs b)) hKm,← hts]
  exact ENNReal.tsum_lt_tsum (i := some t) hLeftF hKl hlt

theorem finRotate_no_fixed_of_two {n : ℕ} (h : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro he
  rw [finRotate_apply] at he
  have he' := congrArg Fin.val he
  rw [Fin.add_def] at he'
  change (i.val + 1 % n) % n = i.val at he'
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at he'
  have h₁ := i.isLt
  by_cases h₂ : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h₂] at he'
    omega
  · have h₃ : i.val+1 = n := by omega
    rw [h₃,Nat.mod_self] at he'
    omega

#print axioms EventAtomlessOn.strict_uniform_partitions
#print axioms finRotate_no_fixed_of_two
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP hFull M in
theorem DominationModel.diffusePack_strict_realized {G : Set X} (hG : MeasurableSet G) (hGL : G ⊆ L)
    (hDiffuse : EventAtomlessOn μ G) (hGbranch : G ⊆ packingBranch L N) (hGp : 0 < μ G) :
    ∃ y : ℕ → Y, ∀ i j, i ≠ j →
      diffusePackValue μ G U N < overlapDistance (P (y i)) (P (y j)) := by
  classical
  let K (k : ℕ) := positiveRankBlock L N k
  let B (k : ℕ) := K k ∩ G
  let C (k : ℕ) := K k \ G
  have hK (k : ℕ) : MeasurableSet (K k) := positiveRankBlock_measurable M.measurableL M.measurableN k
  have hB (k : ℕ) : MeasurableSet (B k) := (hK k).inter hG
  have hC (k : ℕ) : MeasurableSet (C k) := (hK k).diff hG
  have hDC (k : ℕ) : Disjoint (B k) (C k) := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hBK (k : ℕ) : B k ∪ C k = K k := by exact inter_union_sdiff _ _
  have hGsplit : μ.restrict G = Measure.sum (fun k => μ.restrict (B k)) := by
    have he : (μ.restrict L).restrict G = μ.restrict G := Measure.restrict_restrict_of_subset hGL
    rw [← he,rankBlock_measure_sum μ M.measurableL M.measurableN M.positiveN,Measure.restrict_sum _ hG]
    exact congrArg Measure.sum (funext fun k => by rw [Measure.restrict_restrict hG,inter_comm])
  have hExist : ∃ k, 0 < μ (B k) := by
    by_contra! h
    have hZ : ∀ k, μ (B k) = 0 := fun k => bot_unique (h k)
    have hh := congrArg (fun v : Measure X => v univ) hGsplit
    have hep : μ G = 0 := by
      simpa only [Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,hZ,tsum_zero] using hh
    exact hGp.ne' hep
  obtain ⟨k₀,hk₀⟩ := hExist
  have h₂ : 2 ≤ k₀+1 := by
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hk₀.ne'
    exact hx.1.2 ▸ (hGbranch hx.2).2
  let T (k : ℕ) := Classical.choice ((hDiffuse.mono (show B k ⊆ G from inter_subset_right)).uniform_word_tree
    (hB k) (Fin (k+1)))
  obtain ⟨Q,hQ⟩ := (hDiffuse.mono (show B k₀ ⊆ G from inter_subset_right)).strict_uniform_partitions
    (hB k₀) hk₀ (finRotate (k₀+1)) (finRotate_no_fixed_of_two h₂)
  let J (k i : ℕ) : MeasureCellPartition (B k) (Fin (k+1)) :=
    if h : k=k₀ then h.symm ▸ Q i else (T k).labelPartition i
  have hJ (k i j : ℕ) (hij : i ≠ j) :
      μ (⋃ a, (J k i).cells a ∩ (J k j).cells a) ≤ μ (B k)/(k+1 : ℕ) := by
    by_cases he : k = k₀
    · subst k
      simpa [J] using (hQ i j hij).le
    · simp only [J,dite_eq_right he]
      exact le_of_eq (by simpa only [Fintype.card_fin,Equiv.refl_apply,UniformWordTree.labelPartition] using
        (T k).bijective_readout_mass i j hij (Equiv.refl _))
  have hJ₀ (i j : ℕ) (hij : i ≠ j) :
      μ (⋃ a, (J k₀ i).cells a ∩ (J k₀ j).cells a) < μ (B k₀)/(k₀+1 : ℕ) := by
    simpa [J] using hQ i j hij
  let Cross (k i : ℕ) : MeasureCellPartition (B k ∪ C k) (Fin (k+1)) :=
    (J k i).merge (.pure (C k) (hC k) 0) (hDC k)
  let A (k i : ℕ) : MeasureCellPartition (K k) (Fin (k+1)) :=
    ⟨(Cross k i).cells,(Cross k i).measurable,(Cross k i).disjoint,(Cross k i).cover.trans (hBK k)⟩
  have hA (k i j : ℕ) :
      μ (⋃ a, (A k i).cells a ∩ (A k j).cells a) =
        μ (⋃ a, (J k i).cells a ∩ (J k j).cells a) + μ (C k) := by
    have hcast (i : ℕ) : (A k i).cells =
        ((J k i).merge (MeasureCellPartition.pure (C k) (hC k) 0) (hDC k)).cells := rfl
    simp_rw [hcast]
    rw [MeasureCellPartition.merge_overlap]
    let F := ⋃ a, (J k i).cells a ∩ (J k j).cells a
    let E := ⋃ a, (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cells a ∩
      (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cells a
    have he : E = C k := by simpa only [E,inter_self] using
      (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cover
    change μ (F ∪ E) = _
    have hDis : Disjoint F (C k) := (hDC k).mono_left (iUnion_subset fun a =>
      inter_subset_left.trans ((J k i).sub a))
    rw [he,measure_union hDis (hC k)]
  obtain ⟨u,hu,huOverlap⟩ :=
    physical_rank_partition_overlap M.simplex hp M.measurableL M.measurableN M.positiveN A
  have addRows (i : ℕ) : ∃ y, P y = u i + M.diffuseRow i ∧
      (P y).restrict (p ⁻¹' L) = u i ∧ (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i :=
    domination_finitePartial_patch P hp μ hFull M.measurableL _ (hu i).1 (hu i).2 _
      (M.diffuseSpec i).1.1 ((M.diffuseSpec i).1.2.trans M.complements.symm)
  choose y he hy hy' using addRows
  let c := ∑' k, (μ (B k) / (k+1 : ℕ) + μ (C k))
  have hMeet (i j : ℕ) (hij : i ≠ j) : (P (y i) ⊓ P (y j)) univ < c := by
    have h0 : M.diffuseRow i ⊓ M.diffuseRow j = 0 :=
      packing_disjoint_rows_meet (M.diffuseMeasurable i)
        (M.diffuseDisjoint hij) (M.diffuseSpec i).2 (M.diffuseSpec j).2
    rw [finite_measure_cutOverlap _ _ (hp M.measurableL),hy,hy,← preimage_compl,hy',hy',h0]
    simp only [Measure.coe_zero,Pi.zero_apply,add_zero]
    have hnot : (∑' k, μ (⋃ a, (A k i).cells a ∩ (A k j).cells a)) ≠ ∞ :=
      (huOverlap i j) ▸ ne_top_of_le_ne_top (measure_ne_top (P (y i)) univ)
        ((inf_le_left.trans (hy i ▸ Measure.restrict_le_self) : u i ⊓ u j ≤ P (y i)) univ)
    rw [huOverlap]
    exact ENNReal.tsum_lt_tsum (i := k₀) hnot
      (fun k => (hA k i j).trans_le (add_le_add (hJ k i j hij) le_rfl))
      ((hA k₀ i j).trans_lt (ENNReal.add_lt_add_right (measure_ne_top _ _) (hJ₀ i j hij)))
  let d := ∫⁻ x in G, (1-(N x : ℝ≥0∞)⁻¹) ∂μ
  have hd : d = ∑' k, μ (B k) * (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹) := by
    unfold d
    rw [hGsplit,lintegral_sum_measure]
    exact tsum_congr fun k => by
      rw [setLIntegral_congr_fun (hB k) (g := fun _ => (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹))
        (fun x hx => by rw [hx.1.2]),setLIntegral_const,mul_comm]
  have hcd : c + d = μ L := by
    unfold c
    rw [hd,← ENNReal.tsum_add]
    have he (k : ℕ) :
        μ (B k) / (k+1 : ℕ) + μ (C k) + μ (B k) * (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹) = μ (K k) := by
      rw [add_right_comm,ENNReal.div_eq_inv_mul,mul_comm (((k+1 : ℕ) : ℝ≥0∞)⁻¹),
        ← mul_add,add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos k)),
        mul_one,← measure_union (hDC k) (hC k),hBK]
    simp_rw [he]
    have h := congrArg (fun u : Measure X => u univ)
      (rankBlock_measure_sum μ M.measurableL M.measurableN M.positiveN)
    simpa only [Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using h.symm
  have hTotal : c + (μ U + d) = μ univ := by
    rw [add_comm (μ U),← add_assoc,hcd]
    have h := congrArg (fun v : Measure X => v univ) (Measure.restrict_add_restrict_compl (μ := μ) M.measurableL)
    simpa [M.complements,Measure.restrict_apply MeasurableSet.univ] using h
  have hc : c ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (le_add_right le_rfl |>.trans_eq hTotal)
  have hle : c ≤ μ univ := (le_add_right le_rfl).trans_eq hTotal
  refine ⟨y,fun i j hij => ?_⟩
  have hMt := (hMeet i j hij)
  have hR := (ENNReal.toReal_lt_toReal (ne_top_of_lt hMt) hc).mpr hMt
  have hEq : c.toReal + (μ U+d).toReal = (μ univ).toReal := by
    have hdF : μ U+d ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (le_add_left le_rfl |>.trans_eq hTotal)
    exact (ENNReal.toReal_add hc hdF).symm.trans (congrArg ENNReal.toReal hTotal)
  rw [overlapDistance,domination_liftMass P hp μ hP]
  change (μ U+d).toReal < _
  linarith only [hEq,hR]

#print axioms DominationModel.diffusePack_strict_realized
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP hFull M in
/-- Any positive finite branch supplies a continuum of distinct mixed row laws;
with disjoint infinite rows this is strictly above the infinite-row budget. -/
theorem DominationModel.branch_mixed_strict_realized (hBp : 0 < μ (packingBranch L N)) :
    ∃ y : ℕ → Y, ∀ i j, i ≠ j → (μ U).toReal < overlapDistance (P (y i)) (P (y j)) := by
  classical
  let B := packingBranch L N
  have hB : MeasurableSet B := packingBranch_measurable M.measurableL M.measurableN
  let K (k : ℕ) := positiveRankBlock B N k
  have hK (k : ℕ) : MeasurableSet (K k) := positiveRankBlock_measurable hB M.measurableN k
  have hPos : ∀ᵐ x ∂μ.restrict B, 0 < N x :=
    (ae_restrict_mem hB).mono fun x hx => by have h := hx.2; exact lt_of_lt_of_le (by decide : 0 < 2) h
  have hExist : ∃ k, 0 < μ (K k) := by
    by_contra! h
    have hZ : ∀ k, μ (K k) = 0 := fun k => bot_unique (h k)
    have hh := congrArg (fun v : Measure X => v univ) (rankBlock_measure_sum μ hB M.measurableN hPos)
    have hep : μ B = 0 := by
      simpa only [K,Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,hZ,tsum_zero] using hh
    exact hBp.ne' hep
  obtain ⟨k,hk⟩ := hExist
  let D := K k
  have hD : MeasurableSet D := hK k
  have hDL : D ⊆ L := fun _ hx => hx.1.1
  have hMask (j : ℕ) (hj : j < 2) : D ∩ {x | j < N x} = D :=
    inter_eq_left.mpr (fun _ hx => lt_of_lt_of_le hj hx.1.2)
  let z : PositiveSimplexNormalForm P p μ D (fun j => D ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hDL) ▸ M.simplex.localizeForPacking hp hD
  have hm0 : (z.row 0).map p = μ.restrict D := by rw [z.marginal,hMask 0 (by decide)]
  have hm1 : (z.row 1).map p = μ.restrict D := by rw [z.marginal,hMask 1 (by decide)]
  have hMass : z.row 0 univ = μ D := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hm0]
    simp
  have hOn : z.row 0 (z.carrier 0) = μ D := by
    have hh := measure_union (μ := z.row 0)
      (disjoint_compl_right : Disjoint (z.carrier 0) (z.carrier 0)ᶜ) (z.measurableCarrier 0).compl
    simpa only [union_compl_self,z.supported 0,add_zero,hMass] using hh.symm
  have hOff : z.row 1 (z.carrier 0) = 0 :=
    measure_mono_null (disjoint_left.mp (z.disjoint (show 0 ≠ 1 by decide))) (z.supported 1)
  let t (i : ℕ) : ℝ≥0∞ := ((i+2 : ℕ) : ℝ≥0∞)⁻¹
  have ht (i : ℕ) : t i ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast (show 1 ≤ i+2 by omega))
  have hti : Function.Injective t := by
    intro i j hh
    have hq := congrArg (fun a : ℝ≥0∞ => a⁻¹) hh
    simp only [t,inv_inv] at hq
    have hk : i+2 = j+2 := by exact_mod_cast hq
    omega
  let v (i : ℕ) := t i • z.row 0 + (1-t i) • z.row 1
  have hv (i : ℕ) : CountablyGeneratedAC P (v i) :=
    ((z.generated 0).smul _).add ((z.generated 1).smul _)
  have hvm (i : ℕ) : (v i).map p = μ.restrict D := by
    change Measure.map p (t i • z.row 0 + (1-t i) • z.row 1) = _
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,Measure.map_smul _ hp.aemeasurable,
      hm0,hm1,← add_smul,add_tsub_cancel_of_le (ht i),one_smul]
  have hvi : Function.Injective v := by
    intro i j hh
    apply hti
    have he := congrArg (fun w : Measure S => w (z.carrier 0)) hh
    simp only [v,Measure.add_apply,Measure.smul_apply,smul_eq_mul,hOn,hOff,mul_zero,add_zero] at he
    exact (ENNReal.mul_left_inj hk.ne' (measure_ne_top μ D)).mp he
  have hVmass (i : ℕ) : v i univ = μ D := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hvm]
    simp
  let finV (i : ℕ) : IsFiniteMeasure (v i) := ⟨by rw [hVmass]; exact measure_lt_top _ _⟩
  have hStrict (i j : ℕ) (hij : i ≠ j) : 0 < overlapDistance (v i) (v j) := by
    unfold overlapDistance
    apply sub_pos.mpr
    apply (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top (measure_ne_top (v i) univ)
      ((inf_le_left : v i ⊓ v j ≤ v i) univ)) (measure_ne_top (v i) univ)).mpr
    apply lt_of_le_of_ne ((inf_le_left : v i ⊓ v j ≤ v i) univ)
    intro he
    have h₁ := Measure.eq_of_le_of_measure_univ_eq (inf_le_left : v i ⊓ v j ≤ v i) he
    have h₂ := Measure.eq_of_le_of_measure_univ_eq (inf_le_right : v i ⊓ v j ≤ v j)
      (he.trans ((hVmass i).trans (hVmass j).symm))
    exact hij (hvi (h₁.symm.trans h₂))
  let E := L \ D
  have hE : MeasurableSet E := M.measurableL.diff hD
  let w := (P (Classical.choice ‹Nonempty Y›)).restrict (p ⁻¹' E)
  have hw : CountablyGeneratedAC P w :=
    (CountablyGeneratedAC.generator P (Classical.choice ‹Nonempty Y›)).mono Measure.restrict_le_self
  have hwm : w.map p = μ.restrict E := by
    change ((P _).restrict (p ⁻¹' E)).map p = _
    rw [← Measure.restrict_map hp hE,hP]
  have hDis : Disjoint D E := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hEU : D ∪ E = L := by
    ext x
    change x ∈ D ∪ (L \ D) ↔ x ∈ L
    simp only [Set.mem_union,Set.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun hx => hDL hx) And.left
    · exact fun hx => (em (x ∈ D)).elim Or.inl (fun he => Or.inr ⟨hx,he⟩)
  have hw0 : w.restrict (p ⁻¹' D) = 0 := by
    change ((P _).restrict (p ⁻¹' E)).restrict (p ⁻¹' D) = _
    rw [Measure.restrict_restrict (hp hD),← preimage_inter,hDis.inter_eq,preimage_empty,Measure.restrict_empty]
  have htD (i : ℕ) : (v i).restrict (p ⁻¹' D) = v i :=
    supported_by_base_restriction hp hD (hvm i)
  let u (i : ℕ) := v i + w
  have hum (i : ℕ) : (u i).map p = μ.restrict L := by
    change Measure.map p (v i+w) = _
    rw [Measure.map_add _ _ hp,hvm,hwm,← Measure.restrict_union hDis hE,hEU]
  have hU (i : ℕ) : CountablyGeneratedAC P (u i) := (hv i).add hw
  have addRows (i : ℕ) : ∃ y, P y = u i + M.diffuseRow i ∧
      (P y).restrict (p ⁻¹' L) = u i ∧ (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i :=
    domination_finitePartial_patch P hp μ hFull M.measurableL _ (hU i) (hum i) _
      (M.diffuseSpec i).1.1 ((M.diffuseSpec i).1.2.trans M.complements.symm)
  choose y hy hyL hyU using addRows
  refine ⟨y,?_⟩
  intro i j hij
  have hDi (i : ℕ) : (P (y i)).restrict (p ⁻¹' D) = v i := by
    rw [← Measure.restrict_restrict_of_subset (preimage_mono hDL),hyL]
    change Measure.restrict (v i+w) (p ⁻¹' D) = _
    rw [Measure.restrict_add,htD,hw0,add_zero]
  have hUdist : cutPackingDistance P p Lᶜ (y i) (y j) = (μ U).toReal := by
    have h0 : M.diffuseRow i ⊓ M.diffuseRow j = 0 :=
      packing_disjoint_rows_meet (M.diffuseMeasurable i)
        (M.diffuseDisjoint hij) (M.diffuseSpec i).2 (M.diffuseSpec j).2
    have hMass : M.diffuseRow i univ = μ U := by
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,(M.diffuseSpec i).1.2]
      simp
    simp only [cutPackingDistance,overlapDistance,hyU,h0,hMass,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero,sub_zero]
  have hLdist : 0 < cutPackingDistance P p L (y i) (y j) := by
    rw [cutPackingDistance_decompose (P := P) hp hD M.measurableL hDL]
    have hh : cutPackingDistance P p D (y i) (y j) = overlapDistance (v i) (v j) := by
      rw [cutPackingDistance,hDi,hDi]
    exact add_pos_of_pos_of_nonneg (hh.symm ▸ hStrict i j hij) (overlapDistance_nonneg _ _)
  have hCut : overlapDistance (P (y i)) (P (y j)) = cutPackingDistance P p L (y i) (y j) +
      cutPackingDistance P p Lᶜ (y i) (y j) := by
    unfold cutPackingDistance
    rw [preimage_compl]
    exact overlapDistance_cut_add _ _ (hp M.measurableL)
  rw [hCut,hUdist]
  linarith

#print axioms DominationModel.branch_mixed_strict_realized
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP hFull M in
theorem DominationModel.packing_strict_iff (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i))
    (hAL : ∀ i, A i ⊆ packingBranch L N)
    (hd : Pairwise (Function.onFun Disjoint A)) (hD : EventAtomlessOn μ (packingDiffuse L N A)) :
    (∃ y : ℕ → Y, ∀ i j, i ≠ j → packingInfinite P < overlapDistance (P (y i)) (P (y j))) ↔
      0 < μ (packingBranch L N) := by
  classical
  let B := packingBranch L N
  let G := packingDiffuse L N A
  let W := packingAtomUnion A
  have hW : MeasurableSet W := MeasurableSet.iUnion fun i => (hA i).elim
    (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1)
  have hG : MeasurableSet G := (packingBranch_measurable M.measurableL M.measurableN).diff hW
  have hGB : G ⊆ B := sdiff_subset
  have hGL : G ⊆ L := hGB.trans inter_subset_left
  have hWb : W ⊆ B := iUnion_subset hAL
  have hLim := (M.packing_limit_and_infinite hp hP hFull A hA hAL hd hD).2
  have hZero (hz : μ G = 0) : diffusePackValue μ G U N = (μ U).toReal := by
    unfold diffusePackValue
    rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure,add_zero]
  rw [hLim]
  constructor
  · rintro ⟨y,hy⟩
    by_contra! hz
    have hBz : μ B = 0 := bot_unique hz
    have hGz : μ G = 0 := measure_mono_null hGB hBz
    have hWz : μ W = 0 := measure_mono_null hWb hBz
    have hm := M.metric_branch_decompose hp hP A hA hAL (y 0) (y 1)
    have hs₁ := cutPackingDistance_le_base hp hP hW (y 0) (y 1)
    have hs₂ := cutPackingDistance_le_base hp hP hG (y 0) (y 1)
    change cutPackingDistance P p W (y 0) (y 1) ≤ (μ W).toReal at hs₁
    change cutPackingDistance P p G (y 0) (y 1) ≤ (μ G).toReal at hs₂
    rw [hWz,ENNReal.toReal_zero] at hs₁
    rw [hGz,ENNReal.toReal_zero] at hs₂
    have ht := hy 0 1 (by decide)
    rw [hZero hGz] at ht
    linarith only [hm,hs₁,hs₂,ht]
  · intro hb
    by_cases hg : 0 < μ G
    · exact M.diffusePack_strict_realized hp hP hFull hG hGL hD hGB hg
    · rw [hZero (bot_unique (not_lt.mp hg))]
      exact M.branch_mixed_strict_realized hp hP hFull hb

theorem packingBranch_eq_rank_range {R : ℕ → Set X} (hR : Antitone R)
    {N : X → ℕ} (hN : ∀ x ∈ ⋃ n, R n \ R (n+1), x ∈ R (N x) \ R (N x+1)) :
    packingBranch (⋃ n, R n \ R (n+1)) N =
      {x | 2 ≤ dominationRank R x ∧ dominationRank R x < ∞} := by
  classical
  ext x
  let L := ⋃ n, R n \ R (n+1)
  change x ∈ L ∧ 2 ≤ N x ↔ 2 ≤ dominationRank R x ∧ dominationRank R x < ∞
  by_cases hL : x ∈ L
  · rw [dominationRank_at_finite hR (hN x hL)]
    simp [hL,show ((2 : ℝ≥0∞) ≤ (N x : ℝ≥0∞)) ↔ 2 ≤ N x from by norm_cast]
  · simp only [hL,false_and,false_iff]
    intro hr
    have hU : x ∈ ⋂ n, R n := by
      by_contra hU
      have hExists : ∃ n : ℕ, x ∉ R n := by simpa only [mem_iInter,not_forall] using hU
      let a := Nat.find hExists
      have ha : x ∉ R a := Nat.find_spec hExists
      by_cases h : a = 0
      · have he (j : ℕ) : x ∉ R (j+1) := fun hx => ha (h ▸ hR (Nat.zero_le (j+1)) hx)
        have hh : dominationRank R x = 0 := by
          unfold dominationRank
          simp_rw [indicator_of_notMem (he _),tsum_zero]
        rw [hh] at hr
        exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 0) hr.1
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
        have ht : x ∈ R k := by
          by_contra hh
          exact Nat.find_min (H := hExists) (show k < a by omega) hh
        exact hL (mem_iUnion_of_mem k ⟨ht,by simpa only [hk] using ha⟩)
    rw [dominationRank_at_infinite hU] at hr
    exact (lt_irrefl _ hr.2)

#print axioms DominationModel.packing_strict_iff
#print axioms packingBranch_eq_rank_range
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false

/-- All clauses of Theorem 11.2.4 (Packing from the same ranks).
The finite-menu and sequence suprema use actual lifts. The displayed
variation is the full signed variation, twice the chapter's distance. -/
structure PackingFromSameRanksConclusion (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    (μ : Measure X) (R : ℕ → Set X) (N : X → ℕ) : Prop where
  variation : ∀ y z,
    (((P y).toSignedMeasure - (P z).toSignedMeasure).totalVariation univ).toReal =
      2 * overlapDistance (P y) (P z)
  finiteLimit : Tendsto (packingFinite P) atTop (nhds (packingInfinite P))
  cover : packingInfinite P = packingCoverRadius P
  strict_iff :
    (∃ y : ℕ → Y, ∀ i j, i ≠ j → packingInfinite P < overlapDistance (P (y i)) (P (y j))) ↔
      0 < μ {x | 2 ≤ dominationRank R x ∧ dominationRank R x < ∞}
  rank_eq : ∀ x ∈ {x | 2 ≤ dominationRank R x ∧ dominationRank R x < ∞},
    (N x : ℝ≥0∞) = dominationRank R x
  balanced : EventAtomlessOn μ {x | 2 ≤ dominationRank R x ∧ dominationRank R x < ∞} →
    ∀ m : ℕ, 2 ≤ m → packingFinite P m =
      (μ (⋂ n,R n) + ∫⁻ x in {x | 2 ≤ dominationRank R x ∧ dominationRank R x < ∞},
        (1 - balancedFraction m (N x)) ∂μ).toReal

theorem packingFromSameRanks (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ N : X → ℕ, PackingFromSameRanksConclusion P μ R N := by
  obtain ⟨R,hR,hRL,N,hN,⟨M⟩⟩ := dominationModel_exists P hp μ hP hFull
  let L := ⋃ n, R n \ R (n+1)
  let U := ⋂ n,R n
  let B := packingBranch L N
  have hB : MeasurableSet B := packingBranch_measurable M.measurableL M.measurableN
  obtain ⟨A,hAL,hAm,hd,hA,hD⟩ := atomless_remaining_after_atoms μ hB
  have hRange := packingBranch_eq_rank_range hR hN
  have hLim := M.packing_limit_and_infinite hp hP hFull A hA hAL hd hD
  have hχ := M.packingCoverRadius_exact hp hP hFull A hA hAL hd hD
  have hStrict := M.packing_strict_iff hp hP hFull A hA hAL hd hD
  refine ⟨R,hR,hRL,N,⟨?_,hLim.2.symm ▸ hLim.1,hLim.2.trans hχ.symm,hRange ▸ hStrict,?_,?_⟩⟩
  · intro y z
    exact dominationVariation_eq _ _ ((domination_liftMass P hp μ hP y).trans
      (domination_liftMass P hp μ hP z).symm)
  · intro x hx
    have hh : x ∈ packingBranch L N := by rw [hRange]; exact hx
    exact (dominationRank_at_finite hR (hN x hh.1)).symm
  · intro ha m hm
    have hBranch : EventAtomlessOn μ (packingBranch L N) := by rw [hRange]; exact ha
    rw [← hRange]
    exact M.packingFinite_formula hp hP hFull hm hBranch

#print axioms packingFromSameRanks
end
end InvariantsAndUniversality.MeasureGeometry
