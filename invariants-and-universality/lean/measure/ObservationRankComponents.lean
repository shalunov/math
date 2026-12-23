
module
public import ObservationPairRecovery
import all ObservationPairRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section FiniteHeadLower
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]

theorem singular_add_le_common {a b c : Measure S} (hd : a ⟂ₘ b)
    (ha : a≤c) (hb : b≤c) : a+b≤c := by
  let T := hd.nullSet
  have hT : MeasurableSet T := hd.measurableSet_nullSet
  have ha' : a.restrict Tᶜ=a := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
    change a (Tᶜ)ᶜ=0
    rw [compl_compl]
    exact hd.measure_nullSet))
  have hb' : b.restrict T=b := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr hd.measure_compl_nullSet)
  calc
    _ = a.restrict Tᶜ+b.restrict T := by rw [ha',hb']
    _ ≤ c.restrict Tᶜ+c.restrict T :=
      add_le_add (Measure.restrict_mono_measure ha _) (Measure.restrict_mono_measure hb _)
    _ = c := by rw [add_comm,Measure.restrict_add_restrict_compl hT]

theorem pairwise_singular_finset_sum_le {I : Type*} (a : I→Measure S) (c : Measure S)
    (hA : ∀ i,a i≤c) (hd : Pairwise (fun i j => a i ⟂ₘ a j)) (F : Finset I) :
    (∑ i∈F,a i)≤c := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Measure.le_iff.mpr (fun s _ => by simp)
  | @insert i F hn ih =>
    rw [Finset.sum_insert hn]
    apply singular_add_le_common _ (hA i) ih
    rw [← Measure.sum_coe_finset]
    exact Measure.MutuallySingular.sum_right.mpr fun j => hd (fun e => hn (e.symm ▸ j.2))

theorem min_overlap_of_singular_finite {n : ℕ} (r : Fin (n+1)→Measure S)
    (c : Measure S) [IsFiniteMeasure c] (hd : Pairwise (fun i j => r i ⟂ₘ r j)) :
    ∃ j, (r j⊓c).real univ≤c.real univ/(n+1) := by
  let a (i : Fin (n+1)) := r i⊓c
  letI (i : Fin (n+1)) : IsFiniteMeasure (a i) := isFiniteMeasure_of_le _ inf_le_right
  have hLe : (∑ i,a i)≤c := pairwise_singular_finset_sum_le a c (fun _ => inf_le_right)
    (fun i j hij => (hd hij).mono inf_le_left inf_le_left) Finset.univ
  have heq : (∑ i,a i).real univ=∑ i,(a i).real univ := by
    rw [← Measure.sum_fintype,measureReal_def,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  by_contra! h
  have H := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (f:=fun _ : Fin (n+1) => c.real univ/(n+1)) (g:=fun i => (a i).real univ) (fun i _ => h i)
  have hS : (∑ i : Fin (n+1), c.real univ/(n+1))=c.real univ := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity : (n:ℝ)+1≠0)
  rw [hS,← heq] at H
  exact H.not_ge (ENNReal.toReal_mono (measure_ne_top c _) (hLe univ))

variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hq hP hFull in
/-- A literal finite-head lower bound for each estimator, with an
actual adversarial extension and its unchanged common observation. -/
theorem finite_partition_minimax_recovery_lower
    {I : Type*} [Fintype I] [Nonempty I] (C : MeasureCellPartition (univ : Set X) I)
    (m : I→ℕ) (hC : ∀ i,CommonObservationPatch P p q μ (m i+1) (C.cells i))
    (T : Measure V→Y) :
    ∃ u : Y, (∑ i, μ.real (C.cells i)*(1-1/((m i:ℝ)+1)))≤
      overlapDistance (P u) (P (T ((P u).map q))) := by
  classical
  choose r hR hMarg hS hObs using fun i => (hC i).2
  let ν := Measure.sum (fun i => (r i 0).map q)
  let center := P (T ν)
  let Z (i : I) := p ⁻¹' C.cells i
  have hZ (i : I) : MeasurableSet (Z i) := hp (C.measurable i)
  have hRZ (i : I) (j : Fin (m i+1)) : r i j (Z i)ᶜ=0 := by
    change r i j (p ⁻¹' C.cells i)ᶜ=0
    rw [← preimage_compl,← Measure.map_apply hp (C.measurable i).compl,hMarg,
      Measure.restrict_apply (C.measurable i).compl,compl_inter_self,measure_empty]
  choose j hMin using fun i => min_overlap_of_singular_finite (r i) (center.restrict (Z i)) (hS i)
  let a (i : I) := r i (j i)
  let w := Measure.sum a
  have hW : w.map p=μ := by
    unfold w
    rw [Measure.map_sum hp.aemeasurable,show (fun i => (a i).map p)=fun i => μ.restrict (C.cells i)
      from funext (fun i => hMarg i (j i)),← Measure.restrict_iUnion C.disjoint C.measurable,
      C.cover,Measure.restrict_univ]
  letI : IsFiniteMeasure w := measure_solidHull_finite hp hW.le
  obtain ⟨u,hu⟩ := hFull w (CountablyGeneratedAC.sum (fun i => hR i (j i))) hW
  have hRead : w.map q=ν := by
    unfold w ν
    rw [Measure.map_sum hq.aemeasurable]
    exact congrArg Measure.sum (funext (fun i => hObs i (j i) 0))
  have hCut (i : I) : w.restrict (Z i)=a i := by
    unfold w
    rw [Measure.restrict_sum _ (hZ i)]
    apply Measure.ext
    intro D hD
    rw [Measure.sum_apply _ hD,tsum_eq_single i]
    · rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hRZ i (j i)))]
    · intro k hk
      rw [Measure.restrict_apply hD]
      exact measure_mono_null (fun s h1 h2 => disjoint_left.mp (C.disjoint hk.symm) h1.2 h2)
        (hRZ k (j k))
  have hCenter (i : I) : (center.restrict (Z i)).real univ=μ.real (C.cells i) := by
    unfold center Z
    rw [measureReal_def,Measure.restrict_apply_univ,← Measure.map_apply hp (C.measurable i),hP,
      measureReal_def]
  have hOverlap : (w⊓center).real univ=∑ i,(a i⊓center.restrict (Z i)).real univ := by
    have hS' : (w⊓center)=Measure.sum (fun i => (w⊓center).restrict (Z i)) := by
      rw [← Measure.restrict_iUnion (fun i j hij => (C.disjoint hij).preimage p) hZ,
        show (⋃ i,Z i)=univ by simp [Z,← preimage_iUnion,C.cover],Measure.restrict_univ]
    conv_lhs => rw [hS']
    rw [measureReal_def,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [finite_measure_restrict_meet _ _ (hZ i),hCut]; rfl
  have hBudget : μ.real univ=∑ i, μ.real (C.cells i) := by
    change (μ univ).toReal=_
    conv_lhs => rw [← C.cover,measure_iUnion C.disjoint C.measurable,tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  have hTot : w.real univ=μ.real univ := by
    have h := congrArg (fun v : Measure X => v.real univ) hW
    simpa only [measureReal_def,Measure.map_apply hp MeasurableSet.univ,preimage_univ] using h
  refine ⟨u,?_⟩
  rw [hu,hRead,overlapDistance]
  change _≤w.real univ-(w⊓center).real univ
  rw [hTot,hBudget,hOverlap,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hm := hMin i
  rw [hCenter] at hm
  change (a i⊓center.restrict (Z i)).real univ≤_ at hm
  have he : μ.real (C.cells i)*(1-1/((m i:ℝ)+1))=
      μ.real (C.cells i)-μ.real (C.cells i)/((m i:ℝ)+1) := by ring
  rw [he]
  exact sub_le_sub_left hm _

#print axioms min_overlap_of_singular_finite
#print axioms finite_partition_minimax_recovery_lower
end FiniteHeadLower

section RelativeRankProfile
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

structure ObservationRankProfile (P : Y→Measure S) (p : S→X) (q : S→V) (μ : Measure X) where
  levels : ℕ→Set X
  zero : levels 0=univ
  one : levels 1=univ
  antitone : Antitone levels
  witness : ∀ n, CommonObservationPatch P p q μ n (levels n)
  maximal : ∀ n A, CommonObservationPatch P p q μ n A → μ (A\levels n)=0

include hp hq ht hpt hP in
theorem actual_observation_rank_profile (i₀ : Y) : Nonempty (ObservationRankProfile P p q μ) := by
  classical
  have zer : CommonObservationPatch P p q μ 0 univ := by
    exact ⟨MeasurableSet.univ,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have one : CommonObservationPatch P p q μ 1 univ := by
    exact ⟨MeasurableSet.univ,fun _ => P i₀,fun _ => CountablyGeneratedAC.generator P i₀,
      fun _ => by rw [Measure.restrict_univ,hP],fun i j hij => (hij (Subsingleton.elim i j)).elim,
      fun _ _ => rfl⟩
  choose A hA hMax using fun n => largest_common_observation_patch P p q t μ hp hq ht hpt (n+2)
  let R : ℕ→Set X := fun n => Nat.rec univ (fun k U => U ∩ A k) n
  have hRa : Antitone R := antitone_nat_of_succ_le (fun _ => inter_subset_left)
  have hR (k : ℕ) : CommonObservationPatch P p q μ (k+1) (R k) := by
    cases k with
    | zero => exact one
    | succ k =>
      suffices hm : MeasurableSet (R k) by
        exact commonObservationPatch_restrict P p q t μ hp hq ht hpt (hA k) (hm.inter (hA k).1)
          inter_subset_right
      induction k with
      | zero => exact MeasurableSet.univ
      | succ k ih => exact ih.inter (hA k).1
  have hRmax (k : ℕ) (U : Set X) (hU : CommonObservationPatch P p q μ (k+1) U) :
      μ (U\R k)=0 := by
    induction k with
    | zero => simp [R]
    | succ k ih =>
      have hO := ih (commonObservationPatch_lower P p q μ (Nat.le_succ (k+1)) hU)
      have hN := hMax k U hU
      change μ (U\(R k∩A k))=0
      rw [sdiff_inter]
      exact measure_union_null hO hN
  let U : ℕ→Set X := fun k => Nat.rec univ (fun j _ => R j) k
  refine ⟨⟨U,rfl,rfl,?_,?_,?_⟩⟩
  · apply antitone_nat_of_succ_le
    intro k
    cases k with
    | zero => exact subset_univ _
    | succ k => exact hRa (Nat.le_succ k)
  · intro n
    cases n with
    | zero => exact zer
    | succ k => exact hR k
  · intro n A hB
    cases n with
    | zero => simp [U]
    | succ k => exact hRmax k A hB

theorem ObservationRankProfile.head_partition (R : ObservationRankProfile P p q μ) (N : ℕ) :
    ∃ C : MeasureCellPartition (univ : Set X) (Fin (N+1)),
      ∀ j, C.cells j⊆R.levels (j.val+1) ∧
        ∀ x∈C.cells j, (min ((N+1:ℕ):ℝ≥0∞) (dominationRank R.levels x))=(j.val+1:ℕ) := by
  classical
  let H (j : Fin (N+1)) := R.levels (j.val+1) \
    (if j.val<N then R.levels (j.val+2) else ∅)
  have hSub (j : Fin (N+1)) : H j⊆R.levels (j.val+1) := sdiff_subset
  have hM (j : Fin (N+1)) : MeasurableSet (H j) := by
    by_cases h : j.val<N
    · exact (R.witness (j.val+1)).1.diff (by simpa [h] using (R.witness (j.val+2)).1)
    · exact (R.witness (j.val+1)).1.diff (by simp [h])
  have hDis (i j : Fin (N+1)) (h : i.val<j.val) : Disjoint (H i) (H j) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hiN : i.val<N := lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)
    have hz : x∈R.levels (i.val+2) := R.antitone (by omega : i.val+2≤j.val+1) (hSub j hy)
    exact hx.2 (by simpa [hiN] using hz)
  have hCov : (⋃ j,H j)=univ := by
    apply eq_univ_of_forall
    intro x
    let F : Finset (Fin (N+1)) := Finset.univ.filter (fun j => x∈R.levels (j.val+1))
    have hf : F.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change x∈R.levels 1
      rw [R.one]
      exact mem_univ _⟩⟩
    let j := F.max' hf
    have hj := Finset.mem_filter.mp (Finset.max'_mem F hf)
    refine mem_iUnion.mpr ⟨j,hj.2,?_⟩
    by_cases h : j.val<N
    · simp only [h,ite_true]
      intro he
      let k : Fin (N+1) := ⟨j.val+1,by omega⟩
      have hF : k∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      have hle : k≤j := Finset.le_max' F k hF
      exact (Nat.not_succ_le_self j.val) hle
    · simp [h]
  refine ⟨⟨H,hM,fun i j hij => ?_,hCov⟩,fun j => ⟨hSub j,?_⟩⟩
  · rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with h | h
    · exact hDis i j h
    · exact (hDis j i h).symm
  · intro x hx
    by_cases h : j.val<N
    · have he : x∈R.levels (j.val+1)\R.levels (j.val+1+1) := by simpa [H,h] using hx
      rw [dominationRank_at_finite R.antitone he,min_eq_right]
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    · have hej : j.val=N := le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp h)
      have he : (N+1:ℕ)≤dominationRank R.levels x := by
        rw [dominationRank]
        calc
          (N+1:ℕ) = ∑ k∈Finset.range (N+1),(1:ℝ≥0∞) := by simp
          _ = ∑ k∈Finset.range (N+1),(R.levels (k+1)).indicator (1:X→ℝ≥0∞) x := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (indicator_of_mem (R.antitone (by
              have hkl := Finset.mem_range.mp hk
              omega : k+1≤j.val+1) (hSub j hx)) (1 : X→ℝ≥0∞)).symm
          _ ≤ _ := ENNReal.sum_le_tsum _
      rw [min_eq_left he,hej]

#print axioms actual_observation_rank_profile
#print axioms ObservationRankProfile.head_partition
end RelativeRankProfile

section MinimaxLowerLimit
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

def ObservationRankProfile.recoveryRadius (R : ObservationRankProfile P p q μ) : ℝ :=
  (∫⁻ x,1-(dominationRank R.levels x)⁻¹ ∂μ).toReal

def ObservationRankProfile.recoveryHead (R : ObservationRankProfile P p q μ) (N : ℕ) : ℝ :=
  (∫⁻ x,1-(min ((N+1:ℕ):ℝ≥0∞) (dominationRank R.levels x))⁻¹ ∂μ).toReal

theorem ObservationRankProfile.recoveryHead_tendsto (R : ObservationRankProfile P p q μ) :
    Tendsto R.recoveryHead atTop (𝓝 R.recoveryRadius) := by
  let h (N : ℕ) (x : X) : ℝ≥0∞ :=
    1-(min ((N+1:ℕ):ℝ≥0∞) (dominationRank R.levels x))⁻¹
  let g (x : X) : ℝ≥0∞ := 1-(dominationRank R.levels x)⁻¹
  have hc := ENNReal.continuous_sub_left (a:=1) ENNReal.one_ne_top
  have hm : Measurable (dominationRank R.levels) := dominationRank_measurable (fun n => (R.witness n).1)
  have hF (N : ℕ) : Measurable (h N) := hc.measurable.comp ((measurable_const.min hm).inv)
  have hFin : (∫⁻ x,g x ∂μ)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top μ univ)
    simpa using (lintegral_mono (μ:=μ) (f:=g) (g:=fun _ => 1) (fun _ => tsub_le_self))
  have hT (x : X) : Tendsto (fun N => h N x) atTop (𝓝 (g x)) := by
    have hN := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
    have hL : Tendsto (fun N : ℕ => min ((N+1:ℕ):ℝ≥0∞) (dominationRank R.levels x)) atTop
        (𝓝 (dominationRank R.levels x)) := by
      have he : Tendsto (fun _ : ℕ => dominationRank R.levels x) atTop
          (𝓝 (dominationRank R.levels x)) := tendsto_const_nhds
      simpa only [Function.comp_def,min_eq_right le_top] using hN.min he
    exact (hc.continuousAt.tendsto.comp ((tendsto_inv_iff).mpr hL))
  exact (ENNReal.tendsto_toReal hFin).comp
    (tendsto_lintegral_of_dominated_convergence (fun _ => 1) hF
      (fun _ => Eventually.of_forall (fun _ => tsub_le_self)) (by simp)
      (Eventually.of_forall hT))

include hp hq ht hpt hP hFull in
theorem ObservationRankProfile.recoveryHead_lower (R : ObservationRankProfile P p q μ) (N : ℕ)
    (T : Measure V→Y) :
    ∃ i : Y, R.recoveryHead N≤overlapDistance (P i) (P (T ((P i).map q))) := by
  obtain ⟨C,hC⟩ := R.head_partition N
  let f (x : X) : ℝ≥0∞ := 1-(min ((N+1:ℕ):ℝ≥0∞) (dominationRank R.levels x))⁻¹
  have hRank (j : Fin (N+1)) : CommonObservationPatch P p q μ (j.val+1) (C.cells j) := by
    exact commonObservationPatch_restrict P p q t μ hp hq ht hpt (R.witness (j.val+1))
      (C.measurable j) (hC j).1
  obtain ⟨i,hi⟩ := finite_partition_minimax_recovery_lower hp hq hP hFull C (fun j => j.val) hRank T
  refine ⟨i,?_⟩
  suffices he : R.recoveryHead N=∑ j : Fin (N+1), μ.real (C.cells j)*(1-1/((j.val:ℝ)+1)) by rw [he]; exact hi
  change (∫⁻ x,f x ∂μ).toReal=_
  have hInt : (∫⁻ x,f x ∂μ)= ∑ j : Fin (N+1), (1-((j.val+1:ℕ):ℝ≥0∞)⁻¹)*μ (C.cells j) := by
    have he : μ=Measure.sum (fun j => μ.restrict (C.cells j)) := by
      rw [← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,Measure.restrict_univ]
    conv_lhs => rw [he,lintegral_sum_measure,tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [setLIntegral_congr_fun (C.measurable j) (g:=fun _ => 1-((j.val+1:ℕ):ℝ≥0∞)⁻¹)
      (fun x hx => by unfold f; rw [(hC j).2 x hx]),setLIntegral_const]
  rw [hInt,ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (measure_ne_top μ _))]
  apply Finset.sum_congr rfl
  intro j _
  have hz : (1:ℝ≥0∞)≤((j.val+1:ℕ):ℝ≥0∞) := mod_cast (Nat.succ_le_succ (Nat.zero_le j.val))
  have hl : ((j.val+1:ℕ):ℝ≥0∞)⁻¹≤1 := by simpa only [inv_one] using (ENNReal.inv_le_inv.mpr hz)
  rw [ENNReal.toReal_mul,ENNReal.toReal_sub_of_le hl ENNReal.one_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one,measureReal_def,one_div,mul_comm]

include hp hq ht hpt hP hFull in
theorem ObservationRankProfile.recoveryRadius_lower (R : ObservationRankProfile P p q μ)
    (T : Measure V→Y) {B : ℝ}
    (hB : ∀ i,overlapDistance (P i) (P (T ((P i).map q)))≤B) :
    R.recoveryRadius≤B := by
  apply le_of_tendsto' R.recoveryHead_tendsto
  intro N
  obtain ⟨i,hi⟩ := R.recoveryHead_lower hp hq ht hpt hP hFull N T
  exact hi.trans (hB i)

#print axioms ObservationRankProfile.recoveryHead_tendsto
#print axioms ObservationRankProfile.recoveryRadius_lower
end MinimaxLowerLimit

section PrincipalObservationComponents
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable (P : Y→Measure S) (q : S→V)

def PositiveObservationImage (ν : Measure V) : Prop :=
  ∃ ρ : FiniteMeasure S, CountablyGeneratedAC P ρ.1 ∧ ρ.1.map q=ν

theorem positiveObservationImage_ac (hq : Measurable q) {ν : Measure V} (h : PositiveObservationImage P q ν)
    (a : Measure V) [IsFiniteMeasure a] (hA : a≪ν) : PositiveObservationImage P q a := by
  obtain ⟨ρ,hρ,hMap⟩ := h
  letI : IsFiniteMeasure ρ.1 := ρ.2
  let d := a.rnDeriv (ρ.1.map q)
  let b := ρ.1.withDensity (d∘q)
  have hm : b.map q=a := by
    change (ρ.1.withDensity (d∘q)).map q=_
    rw [density_map_comp hq ρ.1 (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ (hMap.symm ▸ hA)]
  letI : IsFiniteMeasure b := measure_solidHull_finite hq hm.le
  exact ⟨⟨b,inferInstance⟩,countablyGeneratedAC_of_absCont hρ (withDensity_absolutelyContinuous _ _),hm⟩

structure MaximalObservationControllers where
  probes : Set (FiniteMeasure V)
  image : ∀ ν∈probes, PositiveObservationImage P q ν.1
  nonzero : ∀ ν∈probes, ν.1≠0
  singular : probes.Pairwise (fun r s => r.1 ⟂ₘ s.1)
  maximal : ∀ r : FiniteMeasure V, PositiveObservationImage P q r.1 →
    (∀ s∈probes, r.1 ⟂ₘ s.1) → r.1=0

theorem maximal_observation_controllers : Nonempty (MaximalObservationControllers P q) := by
  classical
  let K : Set (Set (FiniteMeasure V)) := {A |
    (∀ ν∈A, PositiveObservationImage P q ν.1 ∧ ν.1≠0) ∧
    A.Pairwise (fun r s => r.1 ⟂ₘ s.1)}
  obtain ⟨A,hA⟩ := zorn_subset K (fun C hC hChain => by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun U hU => subset_sUnion_of_mem hU⟩
    · intro ν hν
      obtain ⟨U,hU,hν⟩ := mem_sUnion.mp hν
      exact (hC hU).1 ν hν
    · intro r hr s hs hne
      obtain ⟨U,hU,hr⟩ := mem_sUnion.mp hr
      obtain ⟨V,hV,hs⟩ := mem_sUnion.mp hs
      rcases hChain.total hU hV with h | h
      · exact (hC hV).2 (h hr) hs hne
      · exact (hC hU).2 hr (h hs) hne)
  refine ⟨⟨A,fun ν hν => (hA.prop.1 ν hν).1,fun ν hν => (hA.prop.1 ν hν).2,hA.prop.2,?_⟩⟩
  intro r hr hd
  by_contra h0
  have hK : insert r A ∈ K := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert_iff.mp hx with hx | hx
      · exact hx.symm ▸ ⟨hr,h0⟩
      · exact hA.prop.1 x hx
    · intro x hx y hy hne
      rcases mem_insert_iff.mp hx with hx | hx <;> rcases mem_insert_iff.mp hy with hy | hy
      · exact (hne (hx.trans hy.symm)).elim
      · exact hx.symm ▸ hd y hy
      · exact hy.symm ▸ (hd x hx).symm
      · exact hA.prop.2 hx hy hne
  have hIn : r∈A := (hA.eq_of_le hK (subset_insert r A)).symm ▸ mem_insert r A
  have h := hd r hIn
  apply h0
  apply Measure.measure_univ_eq_zero.mp
  rw [← measure_add_measure_compl h.measurableSet_nullSet,h.measure_nullSet,
    h.measure_compl_nullSet,zero_add]

variable {P q}
variable (K : MaximalObservationControllers P q)

def MaximalObservationControllers.component (ν : Measure V) (i : K.probes) : Measure V :=
  i.1.1.withDensity (ν.rnDeriv i.1.1)

theorem MaximalObservationControllers.component_le (ν : Measure V) [IsFiniteMeasure ν]
    (i : K.probes) : K.component ν i≤ν :=
  Measure.withDensity_rnDeriv_le ν i.1.1

instance (ν : Measure V) [IsFiniteMeasure ν] (i : K.probes) :
    IsFiniteMeasure (K.component ν i) := isFiniteMeasure_of_le _ (K.component_le ν i)

theorem MaximalObservationControllers.component_singular (ν : Measure V) :
    Pairwise (fun i j => K.component ν i ⟂ₘ K.component ν j) := by
  intro i j hij
  exact (K.singular i.2 j.2 (fun e => hij (Subtype.ext e))).mono_ac
    (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)

theorem MaximalObservationControllers.component_sum_le (ν : Measure V) [IsFiniteMeasure ν] :
    Measure.sum (K.component ν) ≤ν := by
  apply Measure.le_iff.mpr
  intro D hD
  rw [Measure.sum_apply _ hD,ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun F => ?_)
  rw [← Measure.finsetSum_apply]
  exact (pairwise_singular_finset_sum_le (K.component ν) ν
    (K.component_le ν) (K.component_singular ν) F) D

theorem MaximalObservationControllers.nonzero_components_countable (ν : Measure V) [IsFiniteMeasure ν] :
    {i : K.probes | K.component ν i≠0}.Countable := by
  have hFin : (∑' i, K.component ν i univ)≠∞ := by
    rw [← Measure.sum_apply _ MeasurableSet.univ]
    exact ne_top_of_le_ne_top (measure_ne_top ν univ) (K.component_sum_le ν univ)
  have h := Summable.countable_support_ennreal hFin
  exact h.mono fun _ h => (fun e => h (Measure.measure_univ_eq_zero.mp e))

theorem MaximalObservationControllers.component_sum_eq (hq : Measurable q)
    (ν : Measure V) [IsFiniteMeasure ν] (hν : PositiveObservationImage P q ν) :
    Measure.sum (K.component ν)=ν := by
  let a := Measure.sum (K.component ν)
  have hA : a≤ν := K.component_sum_le ν
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le _ hA
  let c := ν-a
  letI : IsFiniteMeasure c := isFiniteMeasure_of_le _ (Measure.sub_le.trans le_rfl)
  have hc : c+a=ν := Measure.sub_add_cancel_of_le hA
  have hImg : PositiveObservationImage P q c :=
    positiveObservationImage_ac P q hq hν c (Measure.absolutelyContinuous_of_le Measure.sub_le)
  have hMis (i : K.probes) : c ⟂ₘ i.1.1 := by
    letI : IsFiniteMeasure i.1.1 := i.1.2
    have h : c≤ν.singularPart i.1.1 := by
      apply Measure.le_iff.mpr
      intro D hD
      have he : c + K.component ν i ≤ ν.singularPart i.1.1 + K.component ν i := by
        refine (add_le_add le_rfl (Measure.le_sum (K.component ν) i)).trans_eq ?_
        rw [hc,add_comm]
        exact (Measure.rnDeriv_add_singularPart ν i.1.1).symm
      have hD' := he D
      rw [Measure.add_apply,Measure.add_apply] at hD'
      exact (ENNReal.add_le_add_iff_right (measure_ne_top (K.component ν i) D)).mp hD'
    exact (Measure.mutuallySingular_singularPart ν i.1.1).mono h le_rfl
  have hz : c=0 := K.maximal ⟨c,inferInstance⟩ hImg (fun s hs => hMis ⟨s,hs⟩)
  exact zero_add a |>.symm.trans (hz ▸ hc)

#print axioms maximal_observation_controllers
#print axioms MaximalObservationControllers.nonzero_components_countable
#print axioms MaximalObservationControllers.component_sum_eq
end PrincipalObservationComponents

section ImageBandExact
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable (P : Y→Measure S) [∀ i, IsFiniteMeasure (P i)]
variable (q : S→V) (hq : Measurable q)

def observationBandGenerators (i : Y) : Measure V := (P i).map q

include hq in
/-- The actual positive physical image is precisely the generated
band of the original image laws; no domination of the whole family. -/
theorem positiveObservationImage_iff_generated (ν : Measure V) [IsFiniteMeasure ν] :
    PositiveObservationImage P q ν ↔ CountablyGeneratedAC (observationBandGenerators P q) ν := by
  constructor
  · rintro ⟨ρ,⟨J,hJ,hAC⟩,hQ⟩
    refine ⟨J,hJ,?_⟩
    rw [← hQ]
    have h := hAC.map hq
    rwa [Measure.map_sum hq.aemeasurable] at h
  · rintro ⟨J,hJ,hAC⟩
    letI : Countable J := hJ.to_subtype
    let a := Measure.sum (fun j : J => P j.1)
    have hMap : a.map q=Measure.sum (fun j : J => observationBandGenerators P q j.1) :=
      Measure.map_sum hq.aemeasurable
    obtain ⟨b,hFin,hA,hB⟩ := exists_isFiniteMeasure_absolutelyContinuous a
    letI : IsFiniteMeasure b := hFin
    have hAC' : ν ≪ b.map q := hAC.trans (hMap ▸ hA.map hq)
    let c := b.withDensity ((ν.rnDeriv (b.map q))∘q)
    have hC : c.map q=ν := by
      unfold c
      rw [density_map_comp hq _ (Measure.measurable_rnDeriv _ _),Measure.withDensity_rnDeriv_eq _ _ hAC']
    letI : IsFiniteMeasure c := measure_solidHull_finite hq hC.le
    exact ⟨⟨c,inferInstance⟩,⟨J,hJ,(withDensity_absolutelyContinuous _ _).trans hB⟩,hC⟩

#print axioms positiveObservationImage_iff_generated
end ImageBandExact
end
end InvariantsAndUniversality.MeasureGeometry
