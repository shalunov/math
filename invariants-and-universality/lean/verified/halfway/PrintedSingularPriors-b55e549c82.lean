
module
public import ActualDistributedUpperCore
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import all PrintedOddsAdditiveSubgroups
import all ActualDistributedUpperCore

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
noncomputable section
set_option linter.style.haveILetI false

noncomputable def slowSparseWeight (p : ℕ→ℕ) (i : ℕ) : ℝ := (1/2:ℝ)^(p i)

noncomputable def slowSparseTerm (p : ℕ→ℕ) (x : ℕ→Bool) (i : ℕ) : ℝ :=
  if x i then slowSparseWeight p i else 0

noncomputable def slowSparseCode (p : ℕ→ℕ) (x : ℕ→Bool) : ℝ :=
  ∑' i,slowSparseTerm p x i

noncomputable def slowSparsePrefix (p : ℕ→ℕ) (x : ℕ→Bool) (n : ℕ) : ℝ :=
  ∑ i∈Finset.range n,slowSparseTerm p x i

theorem slow_sparse_exponent_add {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) (i j : ℕ) :
    p i+2*j≤p (j+i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h' := h (j+i)
    rw [show j+1+i=j+i+1 by omega]
    omega

theorem slow_sparse_weight_majorant {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) (i j : ℕ) :
    slowSparseWeight p (j+i)≤slowSparseWeight p i*(1/4:ℝ)^j := by
  calc
    slowSparseWeight p (j+i)≤(1/2:ℝ)^(p i+2*j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (slow_sparse_exponent_add h i j)
    _=slowSparseWeight p i*(1/4:ℝ)^j := by
      rw [slowSparseWeight,pow_add,pow_mul]
      norm_num

theorem slow_sparse_term_bounds (p : ℕ→ℕ) (x : ℕ→Bool) (i : ℕ) :
    slowSparseTerm p x i∈Icc (0:ℝ) (slowSparseWeight p i) := by
  have h : 0≤slowSparseWeight p i := by unfold slowSparseWeight; positivity
  cases hx : x i <;> simp [slowSparseTerm,hx,h]

theorem slow_sparse_tail_summable {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) (x : ℕ→Bool) (i : ℕ) :
    Summable (fun j=>slowSparseTerm p x (j+i)) := by
  apply Summable.of_nonneg_of_le (fun j=>(slow_sparse_term_bounds p x _).1)
    (fun j=>(slow_sparse_term_bounds p x _).2.trans (slow_sparse_weight_majorant h i j))
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem slow_sparse_tail_cap {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) (x : ℕ→Bool) (i : ℕ) :
    (∑' j,slowSparseTerm p x (j+i))∈Icc (0:ℝ) ((4/3)*slowSparseWeight p i) := by
  refine ⟨tsum_nonneg (fun j=>(slow_sparse_term_bounds p x _).1),?_⟩
  have h' := (slow_sparse_tail_summable h x i).tsum_le_tsum
    (fun j=>(slow_sparse_term_bounds p x _).2.trans (slow_sparse_weight_majorant h i j))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (slowSparseWeight p i))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h'
  norm_num at h'
  linarith

theorem slow_sparse_prefix_tail {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) (x : ℕ→Bool) (n : ℕ) :
    slowSparseCode p x=slowSparsePrefix p x n+∑' j,slowSparseTerm p x (j+n) := by
  have hs : Summable (slowSparseTerm p x) := by simpa using slow_sparse_tail_summable h x 0
  exact (hs.sum_add_tsum_nat_add n).symm

theorem slowSparseCode_measurable (p : ℕ→ℕ) : Measurable (slowSparseCode p) := by
  apply Measurable.tsum
  intro i
  have h : MeasurableSet {x : ℕ→Bool | x i=true} :=
    measurable_pi_apply i (measurableSet_singleton _)
  exact Measurable.ite h measurable_const measurable_const

theorem slowSparseCode_eq_prefix_of_eq {p : ℕ→ℕ} {x y : ℕ→Bool} {n : ℕ}
    (h : ∀ i < n,x i=y i) : slowSparsePrefix p x n=slowSparsePrefix p y n := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [slowSparseTerm,h i (Finset.mem_range.mp hi)]

theorem slowSparseCode_injective {p : ℕ→ℕ} (h : ∀ n,p n+2≤p (n+1)) :
    Injective (slowSparseCode p) := by
  classical
  intro x y hxy
  by_contra hne
  have hex : ∃ n,x n≠y n := by
    by_contra! hh
    exact hne (funext hh)
  let i := Nat.find hex
  have hi : x i≠y i := Nat.find_spec hex
  have hprev (n : ℕ) (hn : n < i) : x n=y n := by
    by_contra hh
    exact (not_lt_of_ge (Nat.find_min' hex hh)) hn
  have hP := slowSparseCode_eq_prefix_of_eq (p:=p) hprev
  have he (z : ℕ→Bool) :
      slowSparseCode p z=slowSparsePrefix p z i+slowSparseTerm p z i+
        ∑' j,slowSparseTerm p z (j+(i+1)) := by
    rw [slow_sparse_prefix_tail h z (i+1),slowSparsePrefix,Finset.sum_range_succ]
    rfl
  have hTx := slow_sparse_tail_cap h x (i+1)
  have hTy := slow_sparse_tail_cap h y (i+1)
  have hM := slow_sparse_weight_majorant h i 1
  have hMp : slowSparseWeight p (i+1)≤(1/4)*slowSparseWeight p i := by
    rw [show i+1=1+i by omega,mul_comm]
    simpa only [pow_one] using hM
  have hp : 0<slowSparseWeight p i := by unfold slowSparseWeight; positivity
  rw [he x,he y,hP] at hxy
  cases hx : x i <;> cases hy : y i
  · exact hi (hx.trans hy.symm)
  · rw [show slowSparseTerm p x i=0 by simp [slowSparseTerm,hx],
      show slowSparseTerm p y i=slowSparseWeight p i by simp [slowSparseTerm,hy]] at hxy
    linarith [hTx.2,hTy.1]
  · rw [show slowSparseTerm p x i=slowSparseWeight p i by simp [slowSparseTerm,hx],
      show slowSparseTerm p y i=0 by simp [slowSparseTerm,hy]] at hxy
    linarith [hTy.2,hTx.1]
  · exact hi (hx.trans hy.symm)

#print axioms slowSparseCode_injective
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
noncomputable section
open scoped BigOperators
set_option linter.style.haveILetI false

noncomputable def singularOddsFairBit : Measure Bool :=
  (1/2:ℝ≥0∞) • Measure.dirac true+(1/2:ℝ≥0∞) • Measure.dirac false

instance singularOddsFairBit_probability : IsProbabilityMeasure singularOddsFairBit where
  measure_univ := by
    simp only [singularOddsFairBit,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.add_halves 1

theorem singularOddsFairBit_singleton (b : Bool) : singularOddsFairBit {b}=1/2 := by
  cases b <;> simp [singularOddsFairBit,Measure.dirac_apply']

noncomputable def singularOddsFairTape : Measure (ℕ→Bool) :=
  Measure.infinitePi (fun _ : ℕ=>singularOddsFairBit)

instance singularOddsFairTape_probability : IsProbabilityMeasure singularOddsFairTape :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ=>singularOddsFairBit)))

def singularOddsPrefixCylinder (x : ℕ→Bool) (n : ℕ) : Set (ℕ→Bool) :=
  (↑(Finset.range n) : Set ℕ).pi (fun i=>{x i})

theorem singularOddsFairTape_cylinder (x : ℕ→Bool) (n : ℕ) :
    singularOddsFairTape (singularOddsPrefixCylinder x n)=(1/2:ℝ≥0∞)^n := by
  unfold singularOddsFairTape singularOddsPrefixCylinder
  rw [Measure.infinitePi_pi _ (fun i _=>measurableSet_singleton (x i))]
  simp only [singularOddsFairBit_singleton,Finset.prod_const,Finset.card_range]

theorem singularOddsFairTape_singleton (x : ℕ→Bool) : singularOddsFairTape {x}=0 := by
  apply le_antisymm ?_ zero_le
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0∞)<1)) ?_
  intro n
  rw [←singularOddsFairTape_cylinder x n]
  exact measure_mono (singleton_subset_iff.mpr (fun i _=>by simp))

noncomputable def slowSparseLaw (p : ℕ→ℕ) : Measure ℝ :=
  singularOddsFairTape.map (slowSparseCode p)

instance slowSparseLaw_probability (p : ℕ→ℕ) : IsProbabilityMeasure (slowSparseLaw p) :=
  ⟨by rw [slowSparseLaw,Measure.map_apply (slowSparseCode_measurable p) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem slowSparseLaw_atomless {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (x : ℝ) :
    slowSparseLaw p {x}=0 := by
  rw [slowSparseLaw,Measure.map_apply (slowSparseCode_measurable p) (measurableSet_singleton _)]
  classical
  by_cases he : ∃ y,slowSparseCode p y=x
  · obtain ⟨y,hy⟩ := he
    have hS : slowSparseCode p ⁻¹' ({x} : Set ℝ)={y} := by
      ext z
      simp only [mem_preimage,mem_singleton_iff]
      exact ⟨fun h=>slowSparseCode_injective hp (h.trans hy.symm),fun h=>h.symm ▸ hy⟩
    rw [hS,singularOddsFairTape_singleton]
  · have hS : slowSparseCode p ⁻¹' ({x} : Set ℝ)=∅ := by
      ext z
      simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      exact fun hz=>he ⟨z,hz⟩
    rw [hS,measure_empty]

theorem slowSparseLaw_on_unit_interval {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (h0 : 2≤p 0) :
    slowSparseLaw p (Icc (0:ℝ) 1)ᶜ=0 := by
  rw [slowSparseLaw,Measure.map_apply (slowSparseCode_measurable p) measurableSet_Icc.compl]
  have hS : slowSparseCode p ⁻¹' (Icc (0:ℝ) 1)ᶜ=∅ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false,not_not]
    have hW : slowSparseWeight p 0≤1/4 := by
      have h' := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) h0
      norm_num at h'
      exact h'
    have h := slow_sparse_tail_cap hp x 0
    change slowSparseCode p x∈Icc (0:ℝ) ((4/3)*slowSparseWeight p 0) at h
    exact ⟨h.1,by linarith [h.2]⟩
  rw [hS,measure_empty]

def slowSparseExtend (n : ℕ) (f : Fin n→Bool) (i : ℕ) : Bool :=
  if hi : i<n then f ⟨i,hi⟩ else false

noncomputable def slowSparseIntervalCover (p : ℕ→ℕ) (n : ℕ) : Set ℝ :=
  ⋃ f : Fin n→Bool,
    Icc (slowSparsePrefix p (slowSparseExtend n f) n)
      (slowSparsePrefix p (slowSparseExtend n f) n+(4/3)*slowSparseWeight p n)

theorem slowSparseIntervalCover_measurable (p : ℕ→ℕ) (n : ℕ) :
    MeasurableSet (slowSparseIntervalCover p n) :=
  MeasurableSet.iUnion (fun _=>measurableSet_Icc)

theorem slowSparseIntervalCover_carries_code {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (n : ℕ)
    (x : ℕ→Bool) : slowSparseCode p x∈slowSparseIntervalCover p n := by
  let f (i : Fin n) := x i.val
  refine mem_iUnion.mpr ⟨f,?_⟩
  have h : slowSparsePrefix p (slowSparseExtend n f) n=slowSparsePrefix p x n :=
    slowSparseCode_eq_prefix_of_eq (fun i hi=>by simp [slowSparseExtend,hi,f])
  rw [h,slow_sparse_prefix_tail hp x n]
  have cap := slow_sparse_tail_cap hp x n
  exact ⟨le_add_of_nonneg_right cap.1,add_le_add le_rfl cap.2⟩

theorem slowSparseIntervalCover_volume {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (n : ℕ) :
    volume (slowSparseIntervalCover p n)≤
      ENNReal.ofReal ((4/3)*slowSparseWeight p 0*(1/2:ℝ)^n) := by
  let a := (4/3)*slowSparseWeight p 0
  have ha : 0≤a := by dsimp [a,slowSparseWeight]; positivity
  have h := measure_iUnion_le (μ:=volume) (fun f : Fin n→Bool=>
    Icc (slowSparsePrefix p (slowSparseExtend n f) n)
      (slowSparsePrefix p (slowSparseExtend n f) n+(4/3)*slowSparseWeight p n))
  apply h.trans
  simp_rw [Real.volume_Icc,add_sub_cancel_left]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hcap : (4/3)*slowSparseWeight p n≤a*(1/4:ℝ)^n := by
    have hm := slow_sparse_weight_majorant hp 0 n
    rw [Nat.add_zero] at hm
    dsimp [a]
    nlinarith
  calc
    _≤(2:ℝ≥0∞)^n*ENNReal.ofReal (a*(1/4:ℝ)^n) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap) _
    _=ENNReal.ofReal (a*(1/2:ℝ)^n) := by
      rw [show (2:ℝ≥0∞)^n=ENNReal.ofReal ((2:ℝ)^n) by rw [ENNReal.ofReal_pow (by norm_num)];norm_num,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_left_comm,←mul_pow]
      norm_num

theorem slowSparseLaw_singular {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) :
    (slowSparseLaw p).MutuallySingular (volume : Measure ℝ) := by
  let C := ⋂ n,slowSparseIntervalCover p n
  have hC : MeasurableSet C := MeasurableSet.iInter (slowSparseIntervalCover_measurable p)
  refine ⟨Cᶜ,hC.compl,?_,?_⟩
  · rw [slowSparseLaw,Measure.map_apply (slowSparseCode_measurable p) hC.compl]
    have hS : slowSparseCode p ⁻¹' Cᶜ=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx=>hx (mem_iInter.mpr (fun n=>slowSparseIntervalCover_carries_code hp n x)))
    rw [hS,measure_empty]
  · rw [compl_compl]
    apply le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ=>ENNReal.ofReal ((4/3)*slowSparseWeight p 0*(1/2:ℝ)^n))
        atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).const_mul
        ((4/3)*slowSparseWeight p 0)
      simp only [mul_zero] at h
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      (fun n=>(measure_mono (iInter_subset (slowSparseIntervalCover p) n)).trans (slowSparseIntervalCover_volume hp n))
 
#print axioms slowSparseLaw_atomless
#print axioms slowSparseLaw_singular
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def oddsLatticeDist (a x : ℝ) : ℝ :=
  Metric.infDist x (AddSubgroup.zmultiples a : Set ℝ)

theorem oddsLatticeDist_nonneg (a x : ℝ) : 0≤oddsLatticeDist a x :=
  Metric.infDist_nonneg

theorem oddsLatticeDist_lipschitz (a : ℝ) : LipschitzWith 1 (oddsLatticeDist a) :=
  Metric.lipschitz_infDist_pt _

theorem oddsLatticeDist_period (a x : ℝ) {t : ℝ} (ht : t∈AddSubgroup.zmultiples a) :
    oddsLatticeDist a (x+t)=oddsLatticeDist a x := by
  let G := AddSubgroup.zmultiples a
  have hIso : Isometry (fun x : ℝ=>x+t) := isometry_add_right t
  have hImg : (fun x : ℝ=>x+t) '' (G:Set ℝ)=(G:Set ℝ) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact G.add_mem hy ht
    · intro hz
      exact ⟨z-t,G.sub_mem hz ht,sub_add_cancel _ _⟩
  have h := Metric.infDist_image (x:=x) (t:=(G : Set ℝ)) hIso
  simpa only [hImg,oddsLatticeDist,G] using h

theorem oddsLatticeDist_half {a : ℝ} (ha : 0≤a) : oddsLatticeDist a (a/2)=a/2 := by
  let G := AddSubgroup.zmultiples a
  have h₀ : (0:ℝ)∈G := G.zero_mem
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem h₀).trans_eq (by rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)])
  · apply (Metric.le_infDist ⟨0,h₀⟩).2
    intro x hx
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [Real.dist_eq,zsmul_eq_mul]
    by_cases hk : k≤0
    · have hK : (k:ℝ)≤0 := by exact_mod_cast hk
      have hka : (k:ℝ)*a≤0 := mul_nonpos_of_nonpos_of_nonneg hK ha
      linarith [le_abs_self (a/2-(k:ℝ)*a)]
    · have hK : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
      have hka := mul_le_mul_of_nonneg_right hK ha
      linarith [neg_le_abs (a/2-(k:ℝ)*a)]

theorem odds_lattice_proximity_gives_rate_lower
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B a z : ℝ} (ha : 0≤a) (hw : a/2≤B)
    (hz : 0<z) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (hDist : (∫ t,oddsLatticeDist a t ∂σ)≤z) :
    ENNReal.ofReal (a/2)≤distributedOddsRate σ B (ENNReal.ofReal z) := by
  let G := AddSubgroup.zmultiples a
  let f (x : ℝ) := min (oddsLatticeDist a x) B
  have hB : 0≤B := (div_nonneg ha (by norm_num)).trans hw
  have hF (x : ℝ) : f x∈Icc (0:ℝ) B :=
    ⟨le_min (oddsLatticeDist_nonneg _ _) hB,min_le_right _ _⟩
  have hF0 : f 0=0 := by
    unfold f oddsLatticeDist
    rw [Metric.infDist_zero_of_mem (G.zero_mem),min_eq_left hB]
  have hLip : LipschitzWith 1 f := (oddsLatticeDist_lipschitz a).min_const _
  have hPer (x : ℝ) {t : ℝ} (ht : t∈G) : f (x+t)=f x :=
    congrArg (fun x : ℝ=>min x B) (oddsLatticeDist_period a x ht)
  have hT (t : ℝ) : oddsTranslationModulus f t≤oddsLatticeDist a t := by
    unfold oddsTranslationModulus oddsLatticeDist
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    apply (Metric.le_infDist ⟨0,G.zero_mem⟩).2
    intro y hy
    change abs (f (x+t)-f x)≤dist t y
    rw [←hPer x hy]
    have h := hLip.dist_le_mul (x+t) (x+y)
    simpa only [Real.dist_eq,add_sub_add_left_eq_sub,NNReal.coe_one,one_mul] using h
  have hInt : Integrable (oddsLatticeDist a) σ := by
    have hMeas := (oddsLatticeDist_lipschitz a).continuous.measurable
    apply Integrable.of_bound hMeas.aestronglyMeasurable B
    filter_upwards [ae_iff.mpr hσ] with t ht
    have ht' : t∈Icc (0:ℝ) B := by simpa only [mem_compl_iff,not_not] using ht
    rw [Real.norm_of_nonneg (oddsLatticeDist_nonneg _ _)]
    exact (Metric.infDist_le_dist_of_mem G.zero_mem).trans (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht'.1]; exact ht'.2)
  have hδ : (∫ t,oddsTranslationModulus f t ∂σ)≤z :=
    (integral_mono (oddsTranslationModulus_integrable σ hF hLip) hInt hT).trans hDist
  rw [distributedOddsRate_eq_translation_dual σ hz hσ]
  apply le_sSup
  refine ⟨a/2,f,⟨by positivity,hw⟩,hLip,hF0,hF,hδ,?_⟩
  rw [show f (a/2)=a/2 by unfold f; rw [oddsLatticeDist_half ha,min_eq_left hw]]

#print axioms odds_lattice_proximity_gives_rate_lower
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
noncomputable section
set_option linter.style.haveILetI false

theorem slowSparseWeight_tendsto_zero {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) :
    Tendsto (slowSparseWeight p) atTop (𝓝 0) := by
  have h₀ : ∀ n,0≤slowSparseWeight p n := fun n=>by unfold slowSparseWeight;positivity
  have hU (n : ℕ) : slowSparseWeight p n≤slowSparseWeight p 0*(1/4:ℝ)^n :=
    (Nat.add_zero n) ▸ slow_sparse_weight_majorant hp 0 n
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)).const_mul
    (slowSparseWeight p 0)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h h₀ hU

theorem slowSparseCode_mem_support {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (x : ℕ→Bool) :
    slowSparseCode p x∈oddsLawSupport (slowSparseLaw p) := by
  intro ε hε
  have h := (slowSparseWeight_tendsto_zero hp).const_mul (4/3:ℝ)
  rw [mul_zero] at h
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h).2 ε hε).exists
  rw [slowSparseLaw,Measure.map_apply (slowSparseCode_measurable p) Metric.isOpen_ball.measurableSet]
  have hSub : singularOddsPrefixCylinder x n ⊆ slowSparseCode p ⁻¹' Metric.ball (slowSparseCode p x) ε := by
    intro y hy
    have hEq := slowSparseCode_eq_prefix_of_eq (p:=p) (x:=y) (y:=x)
      (fun i hi=>by
        have H := hy i (show i∈(↑(Finset.range n) : Set ℕ) from Finset.mem_range.mpr hi)
        exact H)
    change dist (slowSparseCode p y) (slowSparseCode p x)<ε
    rw [Real.dist_eq,slow_sparse_prefix_tail hp y n,slow_sparse_prefix_tail hp x n,hEq]
    have hTy := slow_sparse_tail_cap hp y n
    have hTx := slow_sparse_tail_cap hp x n
    exact abs_lt.mpr ⟨by linarith [hTy.1,hTx.2],by linarith [hTy.2,hTx.1]⟩
  apply lt_of_lt_of_le ?_ (measure_mono hSub)
  rw [singularOddsFairTape_cylinder]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

theorem slowSparseWeight_in_support {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (n : ℕ) :
    slowSparseWeight p n∈oddsLawSupport (slowSparseLaw p) := by
  let x (i : ℕ) : Bool := decide (i=n)
  have hx : slowSparseCode p x=slowSparseWeight p n := by
    unfold slowSparseCode
    rw [tsum_eq_single n]
    · simp [slowSparseTerm,x]
    · intro j hj
      simp [slowSparseTerm,x,hj]
  rw [←hx]
  exact slowSparseCode_mem_support hp x

theorem slowSparseLaw_positive_odds {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (hp₀ : 2≤p 0) :
    0<slowSparseLaw p (Ioc (0:ℝ) 1) := by
  let x := slowSparseWeight p 0
  have hx : 0<x := by dsimp [x,slowSparseWeight];positivity
  have hQ : x≤1/4 := by
    have h := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) hp₀
    norm_num at h
    exact h
  have hS : Metric.ball x (x/2)⊆Ioc (0:ℝ) 1 := by
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact (slowSparseWeight_in_support hp 0 (x/2) (by positivity)).trans_le (measure_mono hS)

theorem slowSparseLaw_dense_group {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) :
    Dense ((AddSubgroup.closure (oddsLawSupport (slowSparseLaw p)) : AddSubgroup ℝ) : Set ℝ) := by
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (slowSparseWeight_tendsto_zero hp)).2 ε hε).exists
  exact ⟨slowSparseWeight p n,AddSubgroup.subset_closure (slowSparseWeight_in_support hp n),
    ⟨by unfold slowSparseWeight;positivity,hn⟩⟩

theorem slowSparsePrefix_lattice {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (x : ℕ→Bool) (n : ℕ) :
    slowSparsePrefix p x (n+1)∈AddSubgroup.zmultiples (slowSparseWeight p n) := by
  classical
  apply AddSubgroup.sum_mem
  intro i hi
  have hin : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmono : Monotone p := monotone_nat_of_le_succ (fun n=>(Nat.le_add_right _ _).trans (hp n))
  have hn : p i≤p n := hmono hin
  by_cases hx : x i=true
  · rw [show slowSparseTerm p x i=slowSparseWeight p i by simp [slowSparseTerm,hx]]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(2:ℤ)^(p n-p i),?_⟩
    let d := p n-p i
    have he : (2:ℝ)^d*(1/2:ℝ)^d=1 := by rw [←mul_pow];norm_num
    have hw : slowSparseWeight p n=slowSparseWeight p i*(1/2:ℝ)^d := by
      unfold slowSparseWeight
      calc
        _=(1/2:ℝ)^(p i+d) := congrArg (fun k : ℕ=>(1/2:ℝ)^k) (Nat.add_sub_of_le hn).symm
        _=_ := pow_add _ _ _
    rw [zsmul_eq_mul,Int.cast_pow,Int.cast_ofNat,hw]
    change (2:ℝ)^d*(slowSparseWeight p i*(1/2:ℝ)^d)=slowSparseWeight p i
    rw [mul_left_comm,he,mul_one]
  · rw [show slowSparseTerm p x i=0 by simp [slowSparseTerm,hx]]
    exact AddSubgroup.zero_mem _

theorem slowSparseLaw_grid_distance {p : ℕ→ℕ} (hp : ∀ n,p n+2≤p (n+1)) (n : ℕ) :
    (∫ t,oddsLatticeDist (slowSparseWeight p n) t ∂(slowSparseLaw p))≤
      (4/3)*slowSparseWeight p (n+1) := by
  let a := slowSparseWeight p n
  let L := (4/3)*slowSparseWeight p (n+1)
  have hM : Measurable (oddsLatticeDist a) := (oddsLatticeDist_lipschitz a).continuous.measurable
  rw [slowSparseLaw,integral_map (slowSparseCode_measurable p).aemeasurable hM.aestronglyMeasurable]
  have hcap (x : ℕ→Bool) : oddsLatticeDist a (slowSparseCode p x)≤L := by
    refine (Metric.infDist_le_dist_of_mem (slowSparsePrefix_lattice hp x n)).trans ?_
    rw [Real.dist_eq,slow_sparse_prefix_tail hp x (n+1),add_sub_cancel_left,
      abs_of_nonneg (slow_sparse_tail_cap hp x (n+1)).1]
    exact (slow_sparse_tail_cap hp x (n+1)).2
  have hI : Integrable (fun x=>oddsLatticeDist a (slowSparseCode p x)) singularOddsFairTape :=
    Integrable.of_bound (hM.comp (slowSparseCode_measurable p)).aestronglyMeasurable L
      (ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (oddsLatticeDist_nonneg _ _)]
        exact hcap x)
  simpa using integral_mono hI (integrable_const L) hcap

#print axioms slowSparseLaw_dense_group
#print axioms slowSparseLaw_grid_distance
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups


namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
noncomputable section
set_option linter.style.haveILetI false

def cantorFourExponents (n : ℕ) : ℕ := 2*(n+1)

theorem cantorFourExponents_gap (n : ℕ) : cantorFourExponents n+2≤cantorFourExponents (n+1) := by
  unfold cantorFourExponents
  omega

noncomputable def cantorFourCode (b : ℕ→Bool) : ℝ :=
  3*slowSparseCode cantorFourExponents b

noncomputable def cantorFourLaw : Measure ℝ :=
  singularOddsFairTape.map cantorFourCode

theorem cantorFourCode_measurable : Measurable cantorFourCode :=
  measurable_const.mul (slowSparseCode_measurable _)

instance cantorFourLaw_probability : IsProbabilityMeasure cantorFourLaw :=
  ⟨by rw [cantorFourLaw,Measure.map_apply cantorFourCode_measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem cantorFourCode_eq_ofDigits (b : ℕ→Bool) :
    cantorFourCode b=Real.ofDigits (fun i=>(if b i then 3 else 0 : Fin 4)) := by
  unfold cantorFourCode slowSparseCode Real.ofDigits
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  have hw : (1/2:ℝ)^(2*(i+1))=((4:ℝ)^(i+1))⁻¹ := by
    rw [pow_mul]
    norm_num [←inv_pow]
  have h4 : slowSparseWeight cantorFourExponents i=((4:ℝ)^(i+1))⁻¹ := hw
  cases h : b i <;> norm_num [slowSparseTerm,h,h4,Real.ofDigitsTerm]

theorem cantorFourLaw_scaled_sparse :
    cantorFourLaw=(slowSparseLaw cantorFourExponents).map (fun t=>3*t) := by
  rw [slowSparseLaw,Measure.map_map (show Measurable (fun t : ℝ=>3*t) from measurable_const.mul measurable_id) (slowSparseCode_measurable _)]
  rfl

theorem cantorFourLaw_atomless (t : ℝ) : cantorFourLaw {t}=0 := by
  rw [cantorFourLaw_scaled_sparse,Measure.map_apply (show Measurable (fun t : ℝ=>3*t) from measurable_const.mul measurable_id) (measurableSet_singleton _)]
  have h : (fun x : ℝ=>3*x) ⁻¹' {t}={t/3} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [h]
  exact slowSparseLaw_atomless cantorFourExponents_gap _

theorem cantorFourLaw_singular : cantorFourLaw.MutuallySingular (volume : Measure ℝ) := by
  let e := Homeomorph.mulLeft₀ (3:ℝ) (by norm_num)
  have he : MeasurableEmbedding (fun t : ℝ=>3*t) := e.toMeasurableEquiv.measurableEmbedding
  have H := he.mutuallySingular_map (slowSparseLaw_singular cantorFourExponents_gap)
  rw [←cantorFourLaw_scaled_sparse,Real.map_volume_mul_left (by norm_num : (3:ℝ)≠0)] at H
  obtain ⟨C,hC,hμ,hν⟩ := H
  refine ⟨C,hC,hμ,?_⟩
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hν
  exact hν.resolve_left (by norm_num)

theorem cantorFourLaw_on_unit : cantorFourLaw (Icc (0:ℝ) 1)ᶜ=0 := by
  rw [cantorFourLaw,Measure.map_apply cantorFourCode_measurable measurableSet_Icc.compl]
  have h (x : ℕ→Bool) : cantorFourCode x∈Icc (0:ℝ) 1 := by
    rw [cantorFourCode_eq_ofDigits]
    exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩
  have hS : cantorFourCode ⁻¹' (Icc (0:ℝ) 1)ᶜ=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx=>hx (h x))
  rw [hS,measure_empty]

theorem cantorFourLaw_positive_odds : 0<cantorFourLaw (Ioc (0:ℝ) 1) := by
  have he : Icc (0:ℝ) 1=Ioc 0 1∪{0} := by
    ext x
    simp only [mem_Icc,mem_union,mem_Ioc,mem_singleton_iff]
    constructor
    · intro hx
      rcases hx.1.eq_or_lt with h|h
      · exact Or.inr h.symm
      · exact Or.inl ⟨h,hx.2⟩
    · rintro (h|rfl)
      · exact ⟨h.1.le,h.2⟩
      · norm_num
  have hM : cantorFourLaw (Icc (0:ℝ) 1)=1 := by
    rw [←measure_univ (μ:=cantorFourLaw)]
    exact measure_congr (ae_eq_univ.mpr (ae_iff.mpr cantorFourLaw_on_unit))
  have h := measure_union_le (μ:=cantorFourLaw) (Ioc (0:ℝ) 1) {0}
  rw [←he,hM,cantorFourLaw_atomless 0,add_zero] at h
  exact zero_lt_one.trans_le h

noncomputable def fourDigitUniform : Measure (Fin 4) :=
  scalarAtomic (fun _=>(1/4:ℝ≥0∞))

theorem fourDigitUniform_singleton (i : Fin 4) : fourDigitUniform {i}=1/4 :=
  scalarAtomic_singleton _ _

instance fourDigitUniform_probability : IsProbabilityMeasure fourDigitUniform :=
  ⟨by
    unfold fourDigitUniform
    rw [scalarAtomic_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

noncomputable def fourDigitTape : Measure (ℕ→Fin 4) :=
  Measure.infinitePi (fun _ : ℕ=>fourDigitUniform)

instance fourDigitTape_probability : IsProbabilityMeasure fourDigitTape :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ=>fourDigitUniform)))

def lowDigitBit (i : Fin 4) : Bool := decide (i.val%2=1)
def highDigitBit (i : Fin 4) : Bool := decide (2 ≤ i.val)

theorem fourDigitUniform_low_high (k : Bool) :
    fourDigitUniform.map (if k then highDigitBit else lowDigitBit)=singularOddsFairBit := by
  let f := if k then highDigitBit else lowDigitBit
  have hf : Measurable f := measurable_of_finite _
  rw [←scalarAtomic_reify (fourDigitUniform.map f),←scalarAtomic_reify singularOddsFairBit]
  congr 1
  funext y
  rw [singularOddsFairBit_singleton,Measure.map_apply hf (measurableSet_singleton _)]
  unfold fourDigitUniform
  simp only [scalarAtomic,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  have hH : (4:ℝ≥0∞)⁻¹+(4:ℝ≥0∞)⁻¹=(2:ℝ≥0∞)⁻¹ := by
    have he' : (2:ℝ≥0∞)⁻¹/2=(4:ℝ≥0∞)⁻¹ := by
      rw [div_eq_mul_inv,←ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [←he']
    exact ENNReal.add_halves _
  cases k <;> cases y <;> norm_num [f,lowDigitBit,highDigitBit,Set.indicator] <;> exact hH

theorem fourDigitTape_low_high (k : Bool) :
    fourDigitTape.map (fun d i=>(if k then highDigitBit else lowDigitBit) (d i))=singularOddsFairTape := by
  rw [fourDigitTape,Measure.infinitePi_map_pi _ (fun _=>measurable_of_finite _)]
  simp only [fourDigitUniform_low_high,singularOddsFairTape]

def fourDigitRowBit (j : Fin 3) (d : ℕ→Fin 4) (i : ℕ) : Bool :=
  (if decide (j.val≠0) then highDigitBit else lowDigitBit) (d i)

noncomputable def fourDigitRows (d : ℕ→Fin 4) (j : Fin 3) : ℝ :=
  cantorFourCode (fourDigitRowBit j d)

theorem fourDigitRows_measurable : Measurable fourDigitRows :=
  Measurable.of_eval fun _=>cantorFourCode_measurable.comp
    (Measurable.of_eval fun i=>(measurable_of_finite _).comp (measurable_pi_apply i))

theorem fourDigitRows_marginal (j : Fin 3) :
    fourDigitTape.map (fun d=>fourDigitRows d j)=cantorFourLaw := by
  have hm : Measurable (fourDigitRowBit j) :=
    Measurable.of_eval fun i=>(measurable_of_finite _).comp (measurable_pi_apply i)
  rw [show (fun d=>fourDigitRows d j)=cantorFourCode ∘ fourDigitRowBit j from rfl,
    ←Measure.map_map cantorFourCode_measurable hm]
  rw [show fourDigitTape.map (fourDigitRowBit j)=singularOddsFairTape from fourDigitTape_low_high (decide (j.val≠0))]
  rfl

theorem fourDigitRowCount (i : Fin 4) :
    (if lowDigitBit i then (1:ℝ) else 0)+2*(if highDigitBit i then 1 else 0)=i.val := by
  fin_cases i <;> norm_num [lowDigitBit,highDigitBit]

theorem fourDigitRows_sum (d : ℕ→Fin 4) :
    ∑ j,fourDigitRows d j=3*Real.ofDigits d := by
  let a (i : ℕ) := slowSparseTerm cantorFourExponents (fun i=>lowDigitBit (d i)) i
  let b (i : ℕ) := slowSparseTerm cantorFourExponents (fun i=>highDigitBit (d i)) i
  have ha : Summable a := by simpa [a] using
    slow_sparse_tail_summable cantorFourExponents_gap (fun i=>lowDigitBit (d i)) 0
  have hb : Summable b := by simpa [b] using
    slow_sparse_tail_summable cantorFourExponents_gap (fun i=>highDigitBit (d i)) 0
  have hEq (i : ℕ) : a i+b i+b i=Real.ofDigitsTerm d i := by
    have h := fourDigitRowCount (d i)
    have hw : slowSparseWeight cantorFourExponents i=((4:ℝ)^(i+1))⁻¹ := by
      rw [slowSparseWeight,cantorFourExponents,pow_mul]
      norm_num [←inv_pow]
    let w := ((4:ℝ)^(i+1))⁻¹
    have ha' : a i=(if lowDigitBit (d i) then 1 else 0)*w := by
      by_cases h' : lowDigitBit (d i)=true <;> simp [a,slowSparseTerm,h',hw,w]
    have hb' : b i=(if highDigitBit (d i) then 1 else 0)*w := by
      by_cases h' : highDigitBit (d i)=true <;> simp [b,slowSparseTerm,h',hw,w]
    rw [ha',hb',Real.ofDigitsTerm]
    change _=(((d i).val:ℕ):ℝ)*w
    rw [←h]
    ring
  rw [Fin.sum_univ_three]
  change 3*(∑' i,a i)+3*(∑' i,b i)+3*(∑' i,b i)=3*(∑' i,Real.ofDigitsTerm d i)
  rw [←mul_add,←mul_add,←ha.tsum_add hb,←(ha.add hb).tsum_add hb]
  congr 1
  exact tsum_congr hEq

#print axioms cantorFourLaw_singular
#print axioms fourDigitRows_marginal
#print axioms fourDigitRows_sum
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

def oddsTapeCons {A : Type*} (u : A×(ℕ→A)) : ℕ→A
  | 0 => u.1
  | n+1 => u.2 n

theorem oddsTapeCons_measurable {A : Type*} [MeasurableSpace A] : Measurable (@oddsTapeCons A) := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem oddsTapeCons_product {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi (fun _ : ℕ=>ρ))).map oddsTapeCons=
      Measure.infinitePi (fun _ : ℕ=>ρ) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let N : Finset ℕ := (s.erase 0).image Nat.pred
  let E : Set A := if 0∈s then t 0 else univ
  let F : Set (ℕ→A) := (↑N : Set ℕ).pi (fun j=>t (j+1))
  have hN (i : ℕ) : i∈N ↔ i+1∈s := by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hj0 := (Finset.mem_erase.mp hj).1
      rw [←Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj0)]
      exact (Finset.mem_erase.mp hj).2
    · intro hi
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_erase.mpr ⟨by omega,hi⟩,rfl⟩
  have hPre : oddsTapeCons ⁻¹' ((↑s : Set ℕ).pi t)=E×ˢF := by
    ext u
    constructor
    · intro hu
      refine ⟨?_,?_⟩
      · by_cases h0 : 0∈s
        · simpa only [E,ite_eq_left h0,oddsTapeCons] using hu 0 h0
        · simp [E,h0]
      · intro i hi
        exact (hu (i+1) ((hN i).mp hi) : u.2 i∈t (i+1))
    · rintro ⟨hU,hV⟩ n hn
      cases n with
      | zero =>
        have hn' : 0∈s := hn
        change u.1∈t 0
        change u.1∈(if 0∈s then t 0 else univ) at hU
        rwa [ite_eq_left hn'] at hU
      | succ n => exact hV n ((hN n).mpr hn)
  rw [Measure.map_apply oddsTapeCons_measurable (MeasurableSet.pi (Finset.finite_toSet s).countable (fun i _=>ht i)),
    hPre,Measure.prod_prod E F,show F=(↑N : Set ℕ).pi (fun j=>t (j+1)) from rfl,
    Measure.infinitePi_pi _ (fun j _=>ht (j+1))]
  have he : (∏ i∈N,ρ (t (i+1)))=∏ i∈s.erase 0,ρ (t i) := by
    unfold N
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [←Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)]
    · intro i hi j hj hij
      have h := congrArg Nat.succ hij
      rwa [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1),
        Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)] at h
  rw [he]
  by_cases h0 : 0∈s
  · rw [show E=t 0 by simp [E,h0]]
    calc
      _ = ∏ i∈insert 0 (s.erase 0),ρ (t i) := (Finset.prod_insert (Finset.notMem_erase _ _)).symm
      _ = _ := by rw [Finset.insert_erase h0]
  · rw [show E=univ by simp [E,h0],measure_univ,one_mul,Finset.erase_eq_of_notMem h0]

#print axioms oddsTapeCons_product
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

def uniformIccCDF (x : ℝ) : ℝ := min 1 (max 0 x)

theorem uniform_four_recurrence (x : ℝ) :
    uniformIccCDF x=(∑ i : Fin 4,uniformIccCDF (4*x-i.val))/4 := by
  have lo (t : ℝ) (ht : t≤0) : uniformIccCDF t=0 := by
    unfold uniformIccCDF
    rw [max_eq_left ht,min_eq_right zero_le_one]
  have hi (t : ℝ) (ht : 1≤t) : uniformIccCDF t=1 :=
    min_eq_left (ht.trans (le_max_right _ _))
  have md (t : ℝ) (ha : 0≤t) (hb : t≤1) : uniformIccCDF t=t := by
    unfold uniformIccCDF
    rw [max_eq_right ha,min_eq_right hb]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.val_succ]
  by_cases a : x≤0
  · rw [lo x a,lo (4*x) (by linarith),lo (4*x-1) (by linarith),lo (4*x-2) (by linarith),lo (4*x-3) (by linarith)]
    norm_num
  by_cases b : 1≤x
  · rw [hi x b,hi (4*x) (by linarith),hi (4*x-1) (by linarith),hi (4*x-2) (by linarith),hi (4*x-3) (by linarith)]
    norm_num
  rw [md x (by linarith) (by linarith)]
  by_cases c : x≤1/4
  · rw [md (4*x) (by linarith) (by linarith),lo (4*x-1) (by linarith),lo (4*x-2) (by linarith),
      lo (4*x-3) (by linarith)]
    ring
  by_cases e : x≤1/2
  · rw [hi (4*x) (by linarith),md (4*x-1) (by linarith) (by linarith),lo (4*x-2) (by linarith),
      lo (4*x-3) (by linarith)]
    ring
  by_cases f : x≤3/4
  · rw [hi (4*x) (by linarith),hi (4*x-1) (by linarith),md (4*x-2) (by linarith) (by linarith),
      lo (4*x-3) (by linarith)]
    ring
  rw [hi (4*x) (by linarith),hi (4*x-1) (by linarith),hi (4*x-2) (by linarith),
    md (4*x-3) (by linarith) (by linarith)]
  ring

theorem fourCDF_unique (F G : ℝ→ℝ)
    (hF : ∀ x,F x∈Icc (0:ℝ) 1) (hG : ∀ x,G x∈Icc (0:ℝ) 1)
    (hLeft : ∀ x<0,F x=G x) (hRight : ∀ x≥1,F x=G x)
    (hFrec : ∀ x,F x=(∑ i : Fin 4,F (4*x-i.val))/4)
    (hGrec : ∀ x,G x=(∑ i : Fin 4,G (4*x-i.val))/4) : F=G := by
  classical
  let D := sSup (range fun x=>abs (F x-G x))
  have hBd : BddAbove (range fun x=>abs (F x-G x)) :=
    ⟨1,by rintro _ ⟨x,rfl⟩;exact abs_le.mpr ⟨by linarith [(hF x).1,(hG x).2],
      by linarith [(hF x).2,(hG x).1]⟩⟩
  have hD (x : ℝ) : abs (F x-G x)≤D := le_csSup hBd (mem_range_self x)
  have hD0 : 0≤D := (abs_nonneg _).trans (hD 0)
  have hS (x : ℝ) :
      (∑ i : Fin 4,abs (F (4*x-i.val)-G (4*x-i.val)))≤D := by
    let t (i : Fin 4) := 4*x-(i.val:ℝ)
    have hUnique (i j : Fin 4) (hi : t i∈Ico (0:ℝ) 1) (hj : t j∈Ico (0:ℝ) 1) : i=j := by
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have h' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        dsimp [t] at *
        linarith [hi.2,hj.1]
      · have h' : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        dsimp [t] at *
        linarith [hj.2,hi.1]
    have hOff (i : Fin 4) (hi : t i∉Ico (0:ℝ) 1) : abs (F (t i)-G (t i))=0 := by
      have h : F (t i)=G (t i) := by
        by_cases a : t i<0
        · exact hLeft _ a
        · exact hRight _ (le_of_not_gt (fun hh=>hi ⟨le_of_not_gt a,hh⟩))
      rw [h,sub_self,abs_zero]
    by_cases he : ∃ i,t i∈Ico (0:ℝ) 1
    · obtain ⟨i,hi⟩ := he
      change (∑ j,abs (F (t j)-G (t j)))≤D
      rw [Finset.sum_eq_single i]
      · exact hD (t i)
      · intro j _ hj
        exact hOff j (fun h=>hj (hUnique j i h hi))
      · simp
    · push Not at he
      change (∑ j,abs (F (t j)-G (t j)))≤D
      simp only [hOff _ (he _),Finset.sum_const_zero]
      exact hD0
  have hSmall (x : ℝ) : abs (F x-G x)≤D/4 := by
    rw [hFrec,hGrec,←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4),←Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (hS x)) (by norm_num)
  have H : D≤D/4 := csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩;exact hSmall x)
  have hz : D=0 := by linarith
  funext x
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hD x).trans_eq hz) (abs_nonneg _)))

#print axioms fourCDF_unique
end InvariantsUniversality.MeasureGeometry.OddsSubgroups


namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false

noncomputable def fourDigitRealLaw : Measure ℝ := fourDigitTape.map (@Real.ofDigits 4)

theorem ofDigitsFour_measurable : Measurable (@Real.ofDigits 4) :=
  Real.continuous_ofDigits.measurable

instance fourDigitRealLaw_probability : IsProbabilityMeasure fourDigitRealLaw :=
  ⟨by rw [fourDigitRealLaw,Measure.map_apply ofDigitsFour_measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem fourDigitRealLaw_on_unit : fourDigitRealLaw (Icc (0:ℝ) 1)ᶜ=0 := by
  rw [fourDigitRealLaw,Measure.map_apply ofDigitsFour_measurable measurableSet_Icc.compl]
  have hE : (@Real.ofDigits 4) ⁻¹' (Icc (0:ℝ) 1)ᶜ=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx=>hx ⟨Real.ofDigits_nonneg x,Real.ofDigits_le_one x⟩)
  rw [hE,measure_empty]

theorem ofDigitsFour_cons (u : Fin 4×(ℕ→Fin 4)) :
    Real.ofDigits (oddsTapeCons u)=((u.1.val:ℝ)+Real.ofDigits u.2)/4 := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (oddsTapeCons u) 1,Finset.sum_range_one]
  change (((u.1.val:ℕ):ℝ)*((4:ℝ)^1)⁻¹)+((4:ℝ)^1)⁻¹*Real.ofDigits u.2=_
  norm_num
  ring

theorem fourDigitRealLaw_CDF_recurrence (x : ℝ) :
    fourDigitRealLaw.real (Iic x)=(∑ j : Fin 4,fourDigitRealLaw.real (Iic (4*x-j.val)))/4 := by
  classical
  let F (j : Fin 4) := (@Real.ofDigits 4) ⁻¹' Iic (4*x-(j.val:ℝ))
  let E (j : Fin 4) := ({j}:Set (Fin 4))×ˢF j
  have hF (j : Fin 4) : MeasurableSet (F j) := ofDigitsFour_measurable measurableSet_Iic
  have hE (j : Fin 4) : MeasurableSet (E j) := (measurableSet_singleton j).prod (hF j)
  have hDis : Pairwise (Disjoint on E) := by
    intro i j h
    apply disjoint_left.mpr
    intro x h₀ h₁
    exact h (h₀.1.symm.trans h₁.1)
  have hPre : (Real.ofDigits ∘ oddsTapeCons) ⁻¹' Iic x=⋃ j,E j := by
    ext u
    change Real.ofDigits (oddsTapeCons u)≤x ↔ u∈⋃ j,E j
    rw [ofDigitsFour_cons,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨u.1,rfl,by change Real.ofDigits u.2≤4*x-(u.1.val:ℝ);linarith⟩
    · intro h
      obtain ⟨j,hj,h⟩ := (mem_iUnion.mp h)
      change u.1=j at hj
      change Real.ofDigits u.2≤4*x-(j.val:ℝ) at h
      rw [hj]
      linarith
  have H : fourDigitRealLaw (Iic x)=∑ j : Fin 4,(1/4:ℝ≥0∞)*fourDigitRealLaw (Iic (4*x-j.val)) := by
    have hL : fourDigitRealLaw (Iic x)=(fourDigitUniform.prod fourDigitTape) (⋃ j,E j) := by
      calc
        _=((fourDigitUniform.prod fourDigitTape).map oddsTapeCons |>.map Real.ofDigits) (Iic x) :=
          congrArg (fun ρ : Measure (ℕ → Fin 4) => ρ.map Real.ofDigits (Iic x))
            (oddsTapeCons_product fourDigitUniform).symm
        _=_ := by rw [Measure.map_map ofDigitsFour_measurable oddsTapeCons_measurable,
          Measure.map_apply (ofDigitsFour_measurable.comp oddsTapeCons_measurable) measurableSet_Iic,hPre]
    rw [hL,measure_iUnion hDis hE,tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [show E i={i}×ˢF i from rfl,Measure.prod_prod,fourDigitUniform_singleton]
    have he := Measure.map_apply (μ:=fourDigitTape) ofDigitsFour_measurable
      (s:=Iic (4*x-(i.val:ℝ))) measurableSet_Iic
    change _*(fourDigitTape (F i))=_*_
    rw [show fourDigitTape (F i)=fourDigitRealLaw (Iic (4*x-i.val)) from he.symm]
  unfold Measure.real
  rw [H,ENNReal.toReal_sum (fun j _=>ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul]
  rw [←Finset.mul_sum]
  norm_num
  ring

noncomputable def unitUniformVolume : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)

instance unitUniformVolume_probability : IsProbabilityMeasure unitUniformVolume :=
  ⟨by rw [unitUniformVolume,Measure.restrict_apply_univ,Real.volume_Icc];norm_num⟩

theorem unitUniformVolume_CDF (x : ℝ) :
    unitUniformVolume.real (Iic x)=uniformIccCDF x := by
  rw [measureReal_def,unitUniformVolume,Measure.restrict_apply measurableSet_Iic]
  have h : Iic x∩Icc (0:ℝ) 1=Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [h,Real.volume_Icc,sub_zero]
  unfold uniformIccCDF
  by_cases hx : x<0
  · rw [min_eq_left (hx.le.trans zero_le_one),max_eq_left hx.le,ENNReal.ofReal_eq_zero.mpr hx.le,
      ENNReal.toReal_zero,min_eq_right zero_le_one]
  · rw [max_eq_right (le_of_not_gt hx),ENNReal.toReal_ofReal
      (le_min (le_of_not_gt hx) zero_le_one),min_comm]

theorem unitMeasureCDF_zero_ge_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ρ (Icc (0:ℝ) 1)ᶜ=0) :
    (∀ x<0,ρ.real (Iic x)=0) ∧ (∀ x≥1,ρ.real (Iic x)=1) := by
  refine ⟨fun x hx=>?_,fun x hx=>?_⟩
  · have hh : ρ (Iic x)=0 :=
      measure_mono_null (show Iic x⊆(Icc (0:ℝ) 1)ᶜ from fun y hy h=>not_lt_of_ge (h.1.trans hy) hx) hρ
    rw [measureReal_def,hh,ENNReal.toReal_zero]
  · have hh : ρ (Iic x)ᶜ=0 :=
      measure_mono_null (compl_subset_compl.mpr (fun y hy=>hy.2.trans hx)) hρ
    have he : ρ (Iic x)=ρ univ := measure_congr (ae_eq_univ.mpr (ae_iff.mpr hh))
    rw [measureReal_def,he,measure_univ,ENNReal.toReal_one]

theorem fourDigitRealLaw_is_uniform : fourDigitRealLaw=unitUniformVolume := by
  have hL := unitMeasureCDF_zero_ge_one fourDigitRealLaw fourDigitRealLaw_on_unit
  have hR := unitMeasureCDF_zero_ge_one unitUniformVolume (by
    rw [unitUniformVolume,Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty])
  have hRange (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
      ρ.real (Iic x)∈Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono (subset_univ (Iic x)))
  have hGrec (x : ℝ) :
      unitUniformVolume.real (Iic x)=(∑ i : Fin 4,unitUniformVolume.real (Iic (4*x-i.val)))/4 := by
    simp only [unitUniformVolume_CDF,uniform_four_recurrence x]
  have H := fourCDF_unique _ _ (hRange fourDigitRealLaw) (hRange unitUniformVolume)
    (fun x h=>(hL.1 x h).trans (hR.1 x h).symm)
    (fun x h=>(hL.2 x h).trans (hR.2 x h).symm) fourDigitRealLaw_CDF_recurrence hGrec
  apply Measure.ext_of_Iic
  intro x
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (congrFun H x)

theorem cantorFour_has_AC_correlated_signed_sum : HasNonzeroACSignedCoupling cantorFourLaw := by
  let C := fourDigitTape.map fourDigitRows
  letI : IsProbabilityMeasure C :=
    ⟨by rw [show C=fourDigitTape.map fourDigitRows from rfl,Measure.map_apply fourDigitRows_measurable
      MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨2,fun _=>true,C,inferInstance,?_,?_⟩
  · intro j
    rw [show C=fourDigitTape.map fourDigitRows from rfl,Measure.map_map (measurable_pi_apply j)
      fourDigitRows_measurable]
    exact fourDigitRows_marginal j
  let S := C.map (signedSum (fun _=>true))
  have hm : Measurable (@signedSum 3 (fun _=>true)) := (continuous_signedSum _).measurable
  have hs : S=fourDigitRealLaw.map (fun t=>3*t) := by
    dsimp [S,C]
    rw [Measure.map_map hm fourDigitRows_measurable,fourDigitRealLaw,
      Measure.map_map (show Measurable (fun t : ℝ=>3*t) from measurable_const.mul measurable_id)
        ofDigitsFour_measurable]
    congr 1
    funext d
    exact (show signedSum (fun _=>true) (fourDigitRows d)=∑ j,fourDigitRows d j by simp [signedSum]).trans
      (fourDigitRows_sum d)
  have hS1 : S univ=1 := by
    rw [show S=C.map (signedSum (fun _=>true)) from rfl,Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,measure_univ]
  refine ⟨S,?_,?_,le_rfl⟩
  · exact fun he=>by simp [he] at hS1
  · rw [hs,fourDigitRealLaw_is_uniform]
    refine (Measure.absolutelyContinuous_of_le (ν:=(volume : Measure ℝ).map (fun t=>3*t)) ?_).trans ?_
    · exact Measure.map_mono Measure.restrict_le_self
        (show Measurable (fun t : ℝ=>3*t) from measurable_const.mul measurable_id)
    · rw [Real.map_volume_mul_left (by norm_num : (3:ℝ)≠0)]
      exact Measure.smul_absolutelyContinuous

#print axioms fourDigitRealLaw_is_uniform
#print axioms cantorFour_has_AC_correlated_signed_sum
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

def oddsTapePrefix {A : Type*} (t : ℕ→Set A) (n : ℕ) : Set (ℕ→A) :=
  (Iio n : Set ℕ).pi t

theorem oddsTapePrefix_measurable {A : Type*} [MeasurableSpace A]
    (t : ℕ→Set A) (ht : ∀ i, MeasurableSet (t i)) (n : ℕ) :
    MeasurableSet (oddsTapePrefix t n) :=
  MeasurableSet.pi (to_countable _) (fun i _=>ht i)

theorem oddsTapePrefix_cons {A : Type*} (t : ℕ→Set A) (n : ℕ) :
    oddsTapeCons ⁻¹' oddsTapePrefix t (n+1) =
      t 0 ×ˢ oddsTapePrefix (fun i=>t (i+1)) n := by
  ext u
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _),fun i hi=>h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h₁,h₂⟩ i hi
    cases i with
    | zero => exact h₁
    | succ i => exact h₂ i (Nat.lt_of_succ_lt_succ hi)

def OddsTailEvent {A : Type*} (E : Set (ℕ→A)) : Prop :=
  ∀ u v : ℕ→A, (∃ N : ℕ, ∀ i≥N, u i=v i) → (u∈E ↔ v∈E)

theorem oddsTapePrefix_indep_event {A : Type*} [MeasurableSpace A] [Nonempty A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (n : ℕ) (t : ℕ→Set A) (ht : ∀ i, MeasurableSet (t i))
    (E : Set (ℕ→A)) (hE : MeasurableSet E) (hTail : OddsTailEvent E) :
    let P := Measure.infinitePi (fun _ : ℕ=>ρ)
    P (oddsTapePrefix t n∩E)=(P (oddsTapePrefix t n))*(P E) := by
  let P := Measure.infinitePi (fun _ : ℕ=>ρ)
  change P (oddsTapePrefix t n∩E)=(P (oddsTapePrefix t n))*(P E)
  induction n generalizing t E with
  | zero =>
    simp [oddsTapePrefix]
  | succ n ih =>
    let a : A := Classical.choice inferInstance
    let E' := (fun u : ℕ→A=>oddsTapeCons (a,u)) ⁻¹' E
    have hE' : MeasurableSet E' :=
      (oddsTapeCons_measurable.comp (measurable_const.prodMk measurable_id)) hE
    have hTail' : OddsTailEvent E' := by
      intro u v h
      obtain ⟨N,hN⟩ := h
      apply hTail
      refine ⟨N+1,fun i hi=>?_⟩
      cases i with
      | zero => omega
      | succ i => exact hN i (by omega)
    have hEP : oddsTapeCons ⁻¹' E=univ×ˢE' := by
      ext u
      simp only [mem_preimage,mem_prod,mem_univ,true_and,E']
      apply hTail
      refine ⟨1,fun i hi=>?_⟩
      cases i with
      | zero => omega
      | succ i => rfl
    have hMap (D : Set (ℕ→A)) (hD : MeasurableSet D) :
        P D=(ρ.prod P) (oddsTapeCons ⁻¹' D) := by
      have he : (ρ.prod P).map oddsTapeCons=P := oddsTapeCons_product ρ
      calc
        _=((ρ.prod P).map oddsTapeCons) D := congrArg (fun μ : Measure (ℕ→A)=>μ D) he.symm
        _=_ := Measure.map_apply oddsTapeCons_measurable hD
    have hSingle : P E=P E' := by
      rw [hMap E hE,hEP,Measure.prod_prod,measure_univ,one_mul]
    rw [hMap (oddsTapePrefix t (n+1) ∩ E) ((oddsTapePrefix_measurable t ht _).inter hE),
        preimage_inter,oddsTapePrefix_cons,hEP,Set.prod_inter_prod,inter_univ,Measure.prod_prod,
        hMap (oddsTapePrefix t (n+1)) (oddsTapePrefix_measurable t ht _),
        oddsTapePrefix_cons,Measure.prod_prod,hSingle]
    rw [ih (fun i=>t (i+1)) (fun i=>ht (i+1)) E' hE' hTail',mul_assoc]


theorem oddsTailEvent_zero_one {A : Type*} [MeasurableSpace A] [Nonempty A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (E : Set (ℕ→A)) (hE : MeasurableSet E) (hTail : OddsTailEvent E) :
    let P := Measure.infinitePi (fun _ : ℕ=>ρ)
    P E=0 ∨ P E=1 := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ=>ρ)
  change P E=0 ∨ P E=1
  by_cases hz : P E=0
  · exact Or.inl hz
  right
  let Q := (P E)⁻¹ • P.restrict E
  have hQ : Q=P := by
    apply Measure.eq_infinitePi
    intro s t ht
    let n : ℕ := s.sup id + 1
    let u : ℕ→Set A := fun i=>if i∈s then t i else univ
    have hu (i : ℕ) : MeasurableSet (u i) := by
      by_cases h : i∈s
      · simpa [u,h] using ht i
      · simp [u,h]
    have hh : (↑s : Set ℕ).pi t=oddsTapePrefix u n := by
      ext v
      constructor
      · intro hv i hi
        by_cases h : i∈s
        · simpa [u,h] using hv i h
        · simp [u,h]
      · intro hv i hi
        have h : i∈s := hi
        have hlt : i<n := Nat.lt_succ_of_le (Finset.le_sup (f:=id) h)
        simpa [u,h] using hv i hlt
    calc
      _ = (P E)⁻¹ * P (((↑s : Set ℕ).pi t)∩E) := by
        rw [show Q=(P E)⁻¹ • P.restrict E from rfl,Measure.smul_apply,Measure.restrict_apply
          (MeasurableSet.pi (Finset.finite_toSet s).countable (fun i _=>ht i))]
        rfl
      _ = P ((↑s : Set ℕ).pi t) := by
        rw [hh,oddsTapePrefix_indep_event ρ n u hu E hE hTail]
        calc
          _ = (P (oddsTapePrefix u n)) * ((P E)⁻¹ * P E) := by ac_rfl
          _ = _ := by rw [ENNReal.inv_mul_cancel hz (measure_ne_top _ _),mul_one]
      _ = _ := Measure.infinitePi_pi _ (fun i _=>ht i)
  have he := congrArg (fun μ : Measure (ℕ→A)=>μ E) hQ
  change Q E=P E at he
  rw [show Q=(P E)⁻¹ • P.restrict E from rfl,Measure.smul_apply,Measure.restrict_apply_self] at he
  exact he.symm.trans (ENNReal.inv_mul_cancel hz (measure_ne_top _ _))

#print axioms oddsTapePrefix_indep_event
#print axioms oddsTailEvent_zero_one
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

def transposeOddsTape {m : ℕ} (u : ℕ→Fin m→Bool) (i : Fin m) (n : ℕ) : Bool := u n i

noncomputable def cantorFourWordLaw (m : ℕ) : Measure (Fin m→Bool) :=
  Measure.infinitePi (fun _ : Fin m=>singularOddsFairBit)

instance cantorFourWordLaw_probability (m : ℕ) : IsProbabilityMeasure (cantorFourWordLaw m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Fin m=>singularOddsFairBit)))

noncomputable def cantorFourWordTape (m : ℕ) : Measure (ℕ→Fin m→Bool) :=
  Measure.infinitePi (fun _ : ℕ=>cantorFourWordLaw m)

instance cantorFourWordTape_probability (m : ℕ) : IsProbabilityMeasure (cantorFourWordTape m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ=>cantorFourWordLaw m)))

theorem transposeOddsTape_measurable (m : ℕ) : Measurable (@transposeOddsTape m) :=
  Measurable.of_eval fun i=>Measurable.of_eval fun n=>(measurable_pi_apply i).comp (measurable_pi_apply n)

theorem transposeOddsTape_independent (m : ℕ) :
    (cantorFourWordTape m).map transposeOddsTape=
      Measure.infinitePi (fun _ : Fin m=>singularOddsFairTape) := by
  let ρ := singularOddsFairBit
  let μ : Measure (ℕ×Fin m→Bool) := Measure.infinitePi (fun _=>ρ)
  let ν : Measure (Fin m×ℕ→Bool) := Measure.infinitePi (fun _=>ρ)
  have hμ : μ.map (MeasurableEquiv.curry ℕ (Fin m) Bool)=cantorFourWordTape m :=
    Measure.infinitePi_map_curry (fun _ _=>ρ)
  have hν : ν.map (MeasurableEquiv.curry (Fin m) ℕ Bool)=
      Measure.infinitePi (fun _ : Fin m=>singularOddsFairTape) :=
    Measure.infinitePi_map_curry (fun _ _=>ρ)
  let sw := MeasurableEquiv.piCongrLeft (fun _ : Fin m×ℕ=>Bool) (Equiv.prodComm ℕ (Fin m))
  have hSw : μ.map sw=ν := Measure.infinitePi_map_piCongrLeft (fun _ : Fin m×ℕ=>ρ) (Equiv.prodComm ℕ (Fin m))
  calc
    _ = (μ.map (MeasurableEquiv.curry ℕ (Fin m) Bool)).map transposeOddsTape :=
      congrArg (fun P : Measure (ℕ→Fin m→Bool)=>P.map transposeOddsTape) hμ.symm
    _ = (μ.map sw).map (MeasurableEquiv.curry (Fin m) ℕ Bool) := by
      rw [Measure.map_map (transposeOddsTape_measurable m) (MeasurableEquiv.measurable _),
        Measure.map_map (MeasurableEquiv.measurable _) sw.measurable]
      rfl
    _ = _ := by rw [hSw,hν]

noncomputable def cantorFourSignedTapeReadout {m : ℕ} (z : Fin m→Bool) (u : ℕ→Fin m→Bool) : ℝ :=
  signedSum z (fun i=>cantorFourCode (transposeOddsTape u i))

theorem cantorFourSignedTapeReadout_measurable {m : ℕ} (z : Fin m→Bool) :
    Measurable (cantorFourSignedTapeReadout z) :=
  (continuous_signedSum z).measurable.comp
    (Measurable.of_eval fun i=>cantorFourCode_measurable.comp ((measurable_pi_apply i).comp
      (transposeOddsTape_measurable m)))

noncomputable def cantorFourIndependentSignedLaw {m : ℕ} (z : Fin m→Bool) : Measure ℝ :=
  (Measure.pi (fun _ : Fin m=>cantorFourLaw)).map (signedSum z)

theorem cantorFourIndependentSignedLaw_tape {m : ℕ} (z : Fin m→Bool) :
    cantorFourIndependentSignedLaw z=(cantorFourWordTape m).map (cantorFourSignedTapeReadout z) := by
  have h₁ : Measurable (fun x : Fin m→ℕ→Bool=>fun i=>cantorFourCode (x i)) :=
    Measurable.of_eval fun i=>cantorFourCode_measurable.comp (measurable_pi_apply i)
  have h₂ := (continuous_signedSum z).measurable
  calc
    _ = ((Measure.infinitePi (fun _ : Fin m=>singularOddsFairTape)).map
        (fun x : Fin m→ℕ→Bool=>fun i=>cantorFourCode (x i))).map (signedSum z) := by
      rw [Measure.infinitePi_map_pi _ fun _=>cantorFourCode_measurable,Measure.infinitePi_eq_pi]
      rfl
    _ = (((cantorFourWordTape m).map transposeOddsTape).map
        (fun x : Fin m→ℕ→Bool=>fun i=>cantorFourCode (x i))).map (signedSum z) := by
      rw [transposeOddsTape_independent]
    _ = _ := by
      rw [Measure.map_map h₁ (transposeOddsTape_measurable m),Measure.map_map h₂ (h₁.comp (transposeOddsTape_measurable m))]
      rfl

instance cantorFourIndependentSignedLaw_probability {m : ℕ} (z : Fin m→Bool) :
    IsProbabilityMeasure (cantorFourIndependentSignedLaw z) :=
  ⟨by rw [cantorFourIndependentSignedLaw_tape,
    Measure.map_apply (cantorFourSignedTapeReadout_measurable z) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def cantorFourHead {m : ℕ} (z : Fin m→Bool) (a : Fin m→Bool) : ℤ :=
  ∑ i, if a i then if z i then 3 else -3 else 0

theorem cantorFourCode_cons (u : Bool×(ℕ→Bool)) :
    cantorFourCode (oddsTapeCons u)=((if u.1 then 3 else 0 : ℝ)+cantorFourCode u.2)/4 := by
  rw [cantorFourCode_eq_ofDigits,cantorFourCode_eq_ofDigits]
  let v := ((if u.1 then 3 else 0 : Fin 4),fun i=>(if u.2 i then 3 else 0 : Fin 4))
  have h : (fun i=>(if oddsTapeCons u i then 3 else 0 : Fin 4))=oddsTapeCons v := by
    funext i
    cases i <;> rfl
  rw [h,ofDigitsFour_cons]
  cases hu : u.1 <;> simp [v,hu]

theorem cantorFourSignedTapeReadout_cons {m : ℕ} (z : Fin m→Bool)
    (u : (Fin m→Bool)×(ℕ→Fin m→Bool)) :
    4*cantorFourSignedTapeReadout z (oddsTapeCons u) =
      (cantorFourHead z u.1:ℝ)+cantorFourSignedTapeReadout z u.2 := by
  unfold cantorFourSignedTapeReadout signedSum cantorFourHead
  rw [Int.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : transposeOddsTape (oddsTapeCons u) i =
      oddsTapeCons (u.1 i,transposeOddsTape u.2 i) := by
    funext j
    cases j <;> rfl
  dsimp only
  rw [h,cantorFourCode_cons]
  cases z i <;> cases u.1 i <;> simp <;> ring

#print axioms transposeOddsTape_independent
#print axioms cantorFourIndependentSignedLaw_tape
#print axioms cantorFourSignedTapeReadout_cons
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem cantorFourSignedTapeReadout_eventual_rat {m : ℕ} (z : Fin m→Bool)
    (u v : ℕ→Fin m→Bool) (N : ℕ) (h : ∀ i≥N,u i=v i) :
    ∃ q : ℚ, cantorFourSignedTapeReadout z u=cantorFourSignedTapeReadout z v+(q:ℝ) := by
  induction N generalizing u v with
  | zero =>
    have he : u=v := funext fun i=>h i (Nat.zero_le _)
    exact ⟨0,by simp [he]⟩
  | succ n ih =>
    let U := fun i=>u (i+1)
    let V := fun i=>v (i+1)
    obtain ⟨q,hq⟩ := ih U V (fun i hi=>h (i+1) (Nat.succ_le_succ hi))
    have hu : oddsTapeCons (u 0,U)=u := by funext i;cases i <;> rfl
    have hv : oddsTapeCons (v 0,V)=v := by funext i;cases i <;> rfl
    have hU := cantorFourSignedTapeReadout_cons z (u 0,U)
    have hV := cantorFourSignedTapeReadout_cons z (v 0,V)
    rw [hu] at hU
    rw [hv] at hV
    refine ⟨((cantorFourHead z (u 0):ℚ)-(cantorFourHead z (v 0):ℚ)+q)/4,?_⟩
    push_cast
    dsimp only at hU hV
    linarith

theorem cantorFourIndependentSignedLaw_pure {m : ℕ} (z : Fin m→Bool) :
    cantorFourIndependentSignedLaw z ≪ (volume : Measure ℝ) ∨
    cantorFourIndependentSignedLaw z ⟂ₘ (volume : Measure ℝ) := by
  classical
  by_cases h : cantorFourIndependentSignedLaw z ≪ (volume : Measure ℝ)
  · exact Or.inl h
  right
  have H : ∃ B : Set ℝ, MeasurableSet B ∧ (volume : Measure ℝ) B=0 ∧
      cantorFourIndependentSignedLaw z B≠0 := by
    by_contra! hh
    apply h
    intro B hB
    have hg : (volume : Measure ℝ) (toMeasurable volume B)=0 := by rwa [measure_toMeasurable]
    exact measure_mono_null (subset_toMeasurable volume B) (hh _ (measurableSet_toMeasurable _ _) hg)
  obtain ⟨B,hB,hBV,hBM⟩ := H
  let D := ⋃ q : ℚ, (fun x : ℝ=>x+(q:ℝ)) ⁻¹' B
  have hD : MeasurableSet D :=
    MeasurableSet.iUnion fun _=>hB.preimage (measurable_id.add measurable_const)
  have hDV : (volume : Measure ℝ) D=0 := by
    apply measure_iUnion_null
    intro q
    rw [measure_preimage_add_right, hBV]
  have hDB : B⊆D := fun x hx=>mem_iUnion.mpr ⟨0,by simpa using hx⟩
  have hInv (x y : ℝ) (q : ℚ) (hq : x=y+(q:ℝ)) : x∈D ↔ y∈D := by
    constructor
    · intro hx
      obtain ⟨r,hr⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨q+r,?_⟩
      change y+((q+r:ℚ):ℝ)∈B
      change x+(r:ℝ)∈B at hr
      simpa only [hq,Rat.cast_add,add_assoc] using hr
    · intro hy
      obtain ⟨r,hr⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨r-q,?_⟩
      change x+((r-q:ℚ):ℝ)∈B
      change y+(r:ℝ)∈B at hr
      rw [hq,Rat.cast_sub,show y+(q:ℝ)+((r:ℝ)-(q:ℝ))=y+(r:ℝ) by ring]
      exact hr
  let E := (cantorFourSignedTapeReadout z) ⁻¹' D
  have hTail : OddsTailEvent E := by
    intro u v he
    obtain ⟨N,hN⟩ := he
    obtain ⟨q,hq⟩ := cantorFourSignedTapeReadout_eventual_rat z u v N hN
    exact hInv _ _ q hq
  have hMe := oddsTailEvent_zero_one (cantorFourWordLaw m) E
    (hD.preimage (cantorFourSignedTapeReadout_measurable z)) hTail
  change cantorFourWordTape m E=0 ∨ cantorFourWordTape m E=1 at hMe
  have hLaw : cantorFourIndependentSignedLaw z D=cantorFourWordTape m E := by
    rw [cantorFourIndependentSignedLaw_tape,Measure.map_apply (cantorFourSignedTapeReadout_measurable z) hD]
  have hM : cantorFourIndependentSignedLaw z D=1 := by
    rcases hMe with h0|h1
    · exact (hBM (measure_mono_null hDB (hLaw.trans h0))).elim
    · exact hLaw.trans h1
  refine ⟨Dᶜ,hD.compl,?_ ,?_⟩
  · rw [measure_compl hD (measure_ne_top _ _),hM,measure_univ,tsub_self]
  · simpa using hDV

#print axioms cantorFourIndependentSignedLaw_pure
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def oddsCharacter (r x : ℝ) : ℂ :=
  Complex.exp ((↑(2*Real.pi*(r*x)) : ℂ)*Complex.I)

theorem oddsCharacter_norm (r x : ℝ) : ‖oddsCharacter r x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oddsCharacter_continuous (r : ℝ) : Continuous (oddsCharacter r) := by
  unfold oddsCharacter
  fun_prop

theorem oddsCharacter_integrable {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsFiniteMeasure ρ] {f : A→ℝ} (hf : Measurable f) (r : ℝ) :
    Integrable (fun x=>oddsCharacter r (f x)) ρ :=
  Integrable.of_bound ((oddsCharacter_continuous r).measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x=>(oddsCharacter_norm r (f x)).le)

theorem oddsCharacter_add (r x y : ℝ) :
    oddsCharacter r (x+y)=oddsCharacter r x*oddsCharacter r y := by
  unfold oddsCharacter
  rw [←Complex.exp_add]
  push_cast
  ring

theorem oddsCharacter_freq (r x : ℝ) : oddsCharacter r x=oddsCharacter 1 (r*x) := by
  rw [oddsCharacter,oddsCharacter,one_mul]

theorem oddsCharacter_int (n : ℤ) : oddsCharacter 1 (n:ℝ)=1 := by
  unfold oddsCharacter
  convert Complex.exp_int_mul_two_pi_mul_I n using 1
  congr 1
  push_cast
  ring

theorem oddsCharacter_neg (r x : ℝ) : oddsCharacter r (-x)=star (oddsCharacter r x) := by
  unfold oddsCharacter
  change _=(starRingEnd ℂ) (Complex.exp _)
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem cantorFourCode_interval (u : ℕ→Bool) : cantorFourCode u∈Icc (0:ℝ) 1 := by
  rw [cantorFourCode_eq_ofDigits]
  exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

theorem cantorFourCode_quartiles (u : ℕ→Bool) :
    cantorFourCode u∈Icc (0:ℝ) (1/4) ∪ Icc (3/4) 1 := by
  let v := fun i=>u (i+1)
  have h : oddsTapeCons (u 0,v)=u := by funext i;cases i <;> rfl
  have hu := cantorFourCode_cons (u 0,v)
  rw [h] at hu
  have hv := cantorFourCode_interval v
  have hU := cantorFourCode_interval u
  by_cases h1 : u 0
  · right
    refine ⟨?_,hU.2⟩
    dsimp only at hu
    rw [ite_eq_left h1] at hu
    linarith [hv.1]
  · left
    refine ⟨hU.1,?_⟩
    dsimp only at hu
    rw [ite_eq_right h1] at hu
    linarith [hv.2]

theorem cantorFourCode_two_zero (u : ℕ→Bool) (h₀ : u 0=false) (h₁ : u 1=false) :
    cantorFourCode u≤1/16 := by
  let v := fun i=>u (i+1)
  let w := fun i=>u (i+2)
  have h : oddsTapeCons (u 0,v)=u := by funext i;cases i <;> rfl
  have h' : oddsTapeCons (u 1,w)=v := by funext i;cases i <;> rfl
  have hu := cantorFourCode_cons (u 0,v)
  have hv := cantorFourCode_cons (u 1,w)
  rw [h] at hu
  rw [h'] at hv
  dsimp only at hu hv
  simp only [h₀,h₁,Bool.false_eq_true,ite_false,zero_add] at hu hv
  linarith [(cantorFourCode_interval w).2]

theorem cantorFourCharacter_real_positive :
    0 < (∫ x, oddsCharacter 1 x ∂cantorFourLaw).re := by
  rw [cantorFourLaw,integral_map cantorFourCode_measurable.aemeasurable
    (oddsCharacter_continuous 1).aestronglyMeasurable]
  have hI := oddsCharacter_integrable singularOddsFairTape cantorFourCode_measurable 1
  change 0<Complex.reCLM (∫ u, oddsCharacter 1 (cantorFourCode u) ∂singularOddsFairTape)
  rw [←Complex.reCLM.integral_comp_comm hI]
  change 0<∫ u, (oddsCharacter 1 (cantorFourCode u)).re ∂singularOddsFairTape
  have htrig (u : ℕ→Bool) : (oddsCharacter 1 (cantorFourCode u)).re =
      Real.cos (2*Real.pi*cantorFourCode u) := by
    simp only [oddsCharacter,one_mul,Complex.exp_ofReal_mul_I_re]
  apply (integral_pos_iff_support_of_nonneg (f:=fun u=>(oddsCharacter 1 (cantorFourCode u)).re) ?_
    (Complex.reCLM.integrable_comp hI)).2
  · have hbase (u : ℕ→Bool) (hx : u∈singularOddsPrefixCylinder (fun _=>false) 2) :
        u∈Function.support (fun u=>(oddsCharacter 1 (cantorFourCode u)).re) := by
      have h₀ : u 0=false := hx 0 (by decide)
      have h₁ : u 1=false := hx 1 (by decide)
      change (oddsCharacter 1 (cantorFourCode u)).re≠0
      rw [htrig]
      have hπ := Real.pi_pos
      have hl := (cantorFourCode_interval u).1
      have hr := cantorFourCode_two_zero u h₀ h₁
      exact ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [mul_nonneg hπ.le hl],by nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hr)]⟩)
    calc
      _ < singularOddsFairTape (singularOddsPrefixCylinder (fun _=>false) 2) := by
        rw [singularOddsFairTape_cylinder,one_div]
        exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
      _ ≤ _ := measure_mono hbase
  · intro u
    change 0 ≤ (oddsCharacter 1 (cantorFourCode u)).re
    rw [htrig]
    have hπ := Real.pi_pos
    rcases cantorFourCode_quartiles u with h | h
    · exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [mul_nonneg hπ.le h.1],by nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr h.2)]⟩
    · rw [←Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr h.1)],by nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr h.2)]⟩

theorem cantorFourCharacter_ne_zero :
    (∫ x, oddsCharacter 1 x ∂cantorFourLaw)≠0 := by
  intro h
  have hp := cantorFourCharacter_real_positive
  rw [h] at hp
  exact (lt_irrefl 0) hp

#print axioms cantorFourCharacter_real_positive
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators ComplexConjugate Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

/-- The constant-physical-factor instance of Mathlib Integral.Pi's finite product integral. -/
theorem odds_integral_fin_product {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (m : ℕ) (G : Fin m→A→ℂ) :
    (∫ x, ∏ i, G i (x i) ∂Measure.pi (fun _ : Fin m=>ρ)) =
      ∏ i, ∫ x, G i x ∂ρ := by
  induction m with
  | zero => simp [measureReal_def]
  | succ m ih =>
    calc
      _ = ∫ x : A×(Fin m→A), G 0 x.1 * ∏ i : Fin m, G i.succ (x.2 i)
          ∂(ρ.prod (Measure.pi (fun _ : Fin m=>ρ))) := by
        rw [←((measurePreserving_piFinSuccAbove (fun _ : Fin (m+1)=>ρ) 0).symm).integral_comp']
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
      _ = (∫ x, G 0 x ∂ρ) * ∏ i : Fin m, ∫ x, G i.succ x ∂ρ := by
        calc
          _=(∫ x, G 0 x ∂ρ)*(∫ u : Fin m→A, ∏ i,G i.succ (u i) ∂Measure.pi (fun _ : Fin m=>ρ)) :=
            integral_prod_mul (G 0) (fun u : Fin m→A=>∏ i,G i.succ (u i))
          _=_ := by rw [ih]
      _ = _ := by rw [Fin.prod_univ_succ]

theorem cantorFourIndependentSignedLaw_character_ne_zero {m : ℕ} (z : Fin m→Bool) :
    (∫ x, oddsCharacter 1 x ∂cantorFourIndependentSignedLaw z)≠0 := by
  rw [cantorFourIndependentSignedLaw,integral_map (continuous_signedSum z).measurable.aemeasurable
    (oddsCharacter_continuous 1).aestronglyMeasurable]
  let F := fun (i : Fin m) (x : ℝ)=>oddsCharacter 1 (if z i then x else -x)
  have hF (x : Fin m→ℝ) : oddsCharacter 1 (signedSum z x)=∏ i,F i (x i) := by
    unfold signedSum
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [oddsCharacter]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,oddsCharacter_add,ih]
  simp_rw [hF,odds_integral_fin_product]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  dsimp only [F]
  by_cases hi : z i
  · simpa only [ite_eq_left hi] using cantorFourCharacter_ne_zero
  · simp only [ite_eq_right hi,oddsCharacter_neg]
    change (∫ x, conj (oddsCharacter 1 x) ∂cantorFourLaw)≠0
    rw [integral_conj]
    simpa using cantorFourCharacter_ne_zero

theorem cantorFourIndependentSignedLaw_character_powers {m : ℕ} (z : Fin m→Bool) (n : ℕ) :
    (∫ x, oddsCharacter ((4:ℝ)^n) x ∂cantorFourIndependentSignedLaw z) =
    (∫ x, oddsCharacter 1 x ∂cantorFourIndependentSignedLaw z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Q := cantorFourWordTape m
    let ρ := cantorFourWordLaw m
    let f := cantorFourSignedTapeReadout z
    have hf := cantorFourSignedTapeReadout_measurable z
    have hQ : (ρ.prod Q).map oddsTapeCons=Q := oddsTapeCons_product ρ
    calc
      _=(∫ u, oddsCharacter ((4:ℝ)^(n+1)) (f u) ∂Q) := by
        rw [cantorFourIndependentSignedLaw_tape,integral_map hf.aemeasurable
          (oddsCharacter_continuous _).aestronglyMeasurable]
      _=(∫ u, oddsCharacter ((4:ℝ)^(n+1)) (f (oddsTapeCons u)) ∂ρ.prod Q) := by
        calc
          _=(∫ u, oddsCharacter ((4:ℝ)^(n+1)) (f u) ∂(ρ.prod Q).map oddsTapeCons) :=
            congrArg (fun P : Measure (ℕ→Fin m→Bool)=>∫ u, oddsCharacter ((4:ℝ)^(n+1)) (f u) ∂P) hQ.symm
          _=_ := integral_map oddsTapeCons_measurable.aemeasurable
            ((oddsCharacter_continuous _).measurable.comp hf).aestronglyMeasurable
      _=(∫ u, oddsCharacter ((4:ℝ)^n) (f u.2) ∂ρ.prod Q) := by
        apply integral_congr_ae
        filter_upwards with u
        have h := cantorFourSignedTapeReadout_cons z u
        change 4*f (oddsTapeCons u)=(cantorFourHead z u.1:ℝ)+f u.2 at h
        rw [oddsCharacter_freq,pow_succ,mul_assoc,h,mul_add,oddsCharacter_add]
        have hκ : (4:ℝ)^n * (cantorFourHead z u.1:ℝ)=
            (((4:ℤ)^n * cantorFourHead z u.1 : ℤ):ℝ) := by push_cast; rfl
        rw [hκ,oddsCharacter_int,one_mul,←oddsCharacter_freq]
      _=(∫ u, oddsCharacter ((4:ℝ)^n) (f u) ∂Q) := by
        calc
          _=ρ.real univ • (∫ u, oddsCharacter ((4:ℝ)^n) (f u) ∂Q) :=
            integral_fun_snd (μ:=ρ) (ν:=Q) (fun u=>oddsCharacter ((4:ℝ)^n) (f u))
          _=_ := by simp [measureReal_def]
      _=(∫ x, oddsCharacter ((4:ℝ)^n) x ∂cantorFourIndependentSignedLaw z) := by
        rw [cantorFourIndependentSignedLaw_tape,integral_map hf.aemeasurable
          (oddsCharacter_continuous _).aestronglyMeasurable]
      _=_ := ih

#print axioms cantorFourIndependentSignedLaw_character_ne_zero
#print axioms cantorFourIndependentSignedLaw_character_powers
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem odds_integrable_translate_L1 (f : ℝ→ℝ) (hf : Integrable f volume) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ h : ℝ, |h|<δ → (∫ x, ‖f (x+h)-f x‖)≤ε := by
  obtain ⟨g,hgK,hfg,hgC,hgI⟩ := hf.exists_hasCompactSupport_integral_sub_le (show 0<ε/4 by positivity)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hgK.isBounded
  let R := max 0 r+1
  have hR : 1≤R := by dsimp [R];linarith [le_max_left 0 r]
  let K := Icc (-R) R
  let a := ε/(4*R)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨d,hd,hUC⟩ := Metric.uniformContinuous_iff.mp
    (hgK.uniformContinuous_of_continuous hgC) a ha
  refine ⟨min 1 d,lt_min zero_lt_one hd,fun h hh=>?_⟩
  have hh₁ : |h|<1 := hh.trans_le (min_le_left _ _)
  have hhd : |h|<d := hh.trans_le (min_le_right _ _)
  let V : ℝ→ℝ := fun x=>‖g (x+h)-g x‖
  have hVK (x : ℝ) (hx : x∉K) : V x=0 := by
    have h0 (y : ℝ) (hy : g y≠0) : |y|≤r := by
      have hy' : y∈Metric.closedBall (0:ℝ) r :=
        hr (subset_tsupport g (show y∈Function.support g from hy))
      simpa [Metric.mem_closedBall,Real.dist_eq] using hy'
    have hx' : R < |x| := by
      by_contra! H
      exact hx (abs_le.mp H)
    have h1 : g x=0 := by
      by_contra ht
      have hrR : r<R := by dsimp [R];linarith [le_max_right 0 r]
      exact (not_lt_of_ge ((h0 x ht).trans hrR.le)) hx'
    have h2 : g (x+h)=0 := by
      by_contra ht
      have hb := h0 (x+h) ht
      have htriangle : |x|≤|x+h|+|h| := by
        calc
          |x|=|(x+h)+(-h)| := by rw [add_neg_cancel_right]
          _≤_ := (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hrR : r+1≤R := by dsimp [R];linarith [le_max_right 0 r]
      linarith
    simp [V,h1,h2]
  have hVa (x : ℝ) : V x ≤ K.indicator (fun _=>a) x := by
    by_cases hX : x∈K
    · rw [Set.indicator_of_mem hX]
      exact (hUC (show dist (x+h) x<d by simpa [Real.dist_eq,add_sub_cancel_left] using hhd)).le
    · rw [hVK x hX,Set.indicator_of_notMem hX]
  have hp := measurePreserving_add_right (volume : Measure ℝ) h
  have hVI : Integrable V volume :=
    ((hp.integrable_comp_of_integrable hgI).sub hgI).norm
  have hI : Integrable (K.indicator fun _=>a) volume :=
    (integrable_indicator_iff (show MeasurableSet K from measurableSet_Icc)).mpr
      (integrableOn_const (C:=a) (isCompact_Icc.measure_ne_top (μ:=volume)))
  have hV : (∫ x, V x)≤ε/2 := by
    calc
      _ ≤ (∫ x, K.indicator (fun _=>a) x) := integral_mono hVI hI hVa
      _ = _ := by
        rw [integral_indicator_const _ measurableSet_Icc]
        change ((volume : Measure ℝ).real (Icc (-R) R))*a=ε/2
        rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
        dsimp [a]
        field_simp
        linarith
  let D := fun x=>‖f x-g x‖
  have hDI : Integrable D volume := (hf.sub hgI).norm
  have hShift : (∫ x, D (x+h)) = ∫ x, D x := by
    have H := integral_map hp.measurable.aemeasurable (f:=D) (hp.map_eq.symm ▸ hDI.aestronglyMeasurable)
    rw [hp.map_eq] at H
    exact H.symm
  have hDF (x : ℝ) : ‖f (x+h)-f x‖≤D (x+h)+V x+D x := by
    have hEq : f (x+h)-f x = ((f (x+h)-g (x+h))+(g (x+h)-g x))+(g x-f x) := by ring
    rw [hEq]
    calc
      _ ≤ ‖(f (x+h)-g (x+h))+(g (x+h)-g x)‖+‖g x-f x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) (by rw [norm_sub_rev])
  have hDi : Integrable (fun x=>D (x+h)) volume := hp.integrable_comp_of_integrable hDI
  have hFi : Integrable (fun x=>f (x+h)) volume := hp.integrable_comp_of_integrable hf
  calc
    _ ≤ (∫ x, D (x+h)+V x+D x) := integral_mono (hFi.sub hf).norm ((hDi.add hVI).add hDI) hDF
    _ = (∫ x, D x)+(∫ x,V x)+(∫ x,D x) := by
      calc
        _ = (∫ x, D (x+h)+V x)+(∫ x,D x) := integral_add (hDi.add hVI) hDI
        _ = _ := by rw [integral_add hDi hVI,hShift]
    _ ≤ ε := by linarith

#print axioms odds_integrable_translate_L1
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem oddsCharacter_half_step (r h x : ℝ) (hh : r*h=1/2) :
    oddsCharacter r (x+h)=-oddsCharacter r x := by
  rw [oddsCharacter_add,show oddsCharacter r h=(-1:ℂ) from ?_,mul_neg_one]
  unfold oddsCharacter
  rw [hh]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  push_cast
  ring

theorem odds_probability_of_persistent_character_not_ac (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (c : ℂ) (hc : c≠0)
    (hChar : ∀ n : ℕ,(∫ x, oddsCharacter ((4:ℝ)^n) x ∂μ)=c) :
    ¬ μ ≪ (volume : Measure ℝ) := by
  intro hAC
  let f : ℝ→ℝ := fun x=>(μ.rnDeriv volume x).toReal
  have hf : Integrable f volume := by
    simpa [f] using (integrable_rnDeriv_smul_iff (f:=fun _ : ℝ=>(1:ℝ)) hAC).mpr
      (integrable_const _)
  obtain ⟨δ,hδ,hSmall⟩ := odds_integrable_translate_L1 f hf ‖c‖ (norm_pos_iff.mpr hc)
  have h0 : Tendsto (fun n : ℕ=>(1/2:ℝ)*(1/4)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).const_mul (1/2:ℝ)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h0).2 _ hδ).exists
  let h := (1/2:ℝ)*(1/4)^n
  let r := (4:ℝ)^n
  have hrh : r*h=1/2 := by
    dsimp [r,h]
    rw [mul_left_comm,←mul_pow]
    norm_num
  have hH : |h|<δ := by rw [abs_of_nonneg (by dsimp [h]; positivity)];exact hn
  let F := fun x=>f x • oddsCharacter r x
  have hFI : Integrable F volume :=
    (integrable_rnDeriv_smul_iff hAC).mpr (oddsCharacter_integrable μ measurable_id r)
  have hC : (∫ x, F x)=c := (integral_rnDeriv_smul hAC).trans (hChar n)
  have hp := measurePreserving_add_right (volume : Measure ℝ) h
  have hShift : (∫ x, F (x+h))=c := by
    have H := integral_map hp.measurable.aemeasurable (f:=F) (hp.map_eq.symm ▸ hFI.aestronglyMeasurable)
    rw [hp.map_eq] at H
    exact H.symm.trans hC
  have ht : ∀ x, F x+F (x+h)=(f x-f (x+h)) • oddsCharacter r x := by
    intro x
    dsimp [F]
    rw [oddsCharacter_half_step r h x hrh]
    push_cast
    ring
  have hleft : (∫ x,F x+F (x+h))=c+c := by
    calc
      _=(∫ x,F x)+(∫ x,F (x+h)) := integral_add hFI (hp.integrable_comp_of_integrable hFI)
      _=_ := by rw [hC,hShift]
  have hb : ‖c+c‖≤(∫ x,‖f (x+h)-f x‖) := by
    rw [←hleft]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with x
    rw [ht,norm_smul,oddsCharacter_norm,mul_one,norm_sub_rev]
  have hl := hb.trans (hSmall h hH)
  have HH : ‖c+c‖=2*‖c‖ := by
    rw [←two_smul ℝ c,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [HH] at hl
  linarith [norm_pos_iff.mpr hc]

theorem cantorFourIndependentSignedLaw_singular {m : ℕ} (z : Fin m→Bool) :
    cantorFourIndependentSignedLaw z ⟂ₘ (volume : Measure ℝ) := by
  exact (cantorFourIndependentSignedLaw_pure z).resolve_left
    (odds_probability_of_persistent_character_not_ac _ _
      (cantorFourIndependentSignedLaw_character_ne_zero z)
      (cantorFourIndependentSignedLaw_character_powers z))

#print axioms cantorFourIndependentSignedLaw_singular
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
noncomputable section
set_option linter.style.haveILetI false

theorem slowOddsTolerances_exist (ψ : ℝ→ℝ) (hψ : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ z : ℕ→ℝ,∀ k,0<z k ∧ z k<(1/2:ℝ)^k ∧ ψ (z k)<((1/2:ℝ)^k)^2 := by
  have h (k : ℕ) : ∃ t : ℝ,0<t ∧ t<(1/2:ℝ)^k ∧ ψ t<((1/2:ℝ)^k)^2 := by
    have hP : 0<(1/2:ℝ)^k := by positivity
    have hOn : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioi 0 := self_mem_nhdsWithin
    have hSmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t<(1/2:ℝ)^k :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hP)
    have hPsi := (tendsto_order.mp hψ).2 (((1/2:ℝ)^k)^2) (pow_pos hP 2)
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t ∧ t<(1/2:ℝ)^k ∧ ψ t<((1/2:ℝ)^k)^2 :=
      hOn.and (hSmall.and hPsi)
    exact hh.exists
  choose z hz using h
  exact ⟨z,hz⟩

theorem slowOddsExponents_exist (z : ℕ→ℝ) (hz : ∀ n,0<z n) :
    ∃ p : ℕ→ℕ,p 0=2 ∧ ∀ n,p n+2≤p (n+1) ∧
      (4/3)*slowSparseWeight p (n+1)<z (p n) := by
  have hg : Tendsto (fun n : ℕ=>(4/3:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul (4/3:ℝ)
  have hl (j : ℕ) : ∃ k : ℕ,j+2≤k ∧ (4/3:ℝ)*(1/2:ℝ)^k<z j := by
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hg).2 (z j) (hz j))
    exact ⟨max N (j+2),le_max_right _ _,hN _ (le_max_left _ _)⟩
  choose k hk using hl
  let p : ℕ→ℕ := fun n=>Nat.rec 2 (fun _ r=>k r) n
  exact ⟨p,rfl,fun n=>(hk (p n))⟩

def SingularOddsArbitrarilySlow (σ : Measure ℝ) (ψ : ℝ→ℝ) : Prop :=
  ∀ C≥(0:ℝ),∀ δ>0,∃ z∈Ioo (0:ℝ) δ,
    C*ψ z<(distributedOddsRate σ 1 (ENNReal.ofReal z)).toReal

theorem singular_continuous_arbitrarily_slow_odds
    (ψ : ℝ→ℝ) (hψ : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0:ℝ) 1)ᶜ=0 ∧
      0<σ (Ioc (0:ℝ) 1) ∧ (∀ t,σ {t}=0) ∧ σ.MutuallySingular (volume : Measure ℝ) ∧
      DistributedOddsTendsToZero σ 1 ∧ SingularOddsArbitrarilySlow σ ψ := by
  obtain ⟨z,hz⟩ := slowOddsTolerances_exist ψ hψ
  obtain ⟨p,hp₀,hp⟩ := slowOddsExponents_exist z (fun n=>(hz n).1)
  have hGap (n : ℕ) := (hp n).1
  let σ := slowSparseLaw p
  letI : IsProbabilityMeasure σ := slowSparseLaw_probability p
  have hσ : σ (Icc (0:ℝ) 1)ᶜ=0 := slowSparseLaw_on_unit_interval hGap hp₀.ge
  refine ⟨σ,inferInstance,hσ,slowSparseLaw_positive_odds hGap hp₀.ge,
    slowSparseLaw_atomless hGap,slowSparseLaw_singular hGap,
    (distributed_odds_limit_iff_dense_support σ 1 zero_lt_one hσ).mpr (slowSparseLaw_dense_group hGap),?_⟩
  intro C hC δ hδ
  have hSmall : 0<min δ (1/(2*(C+1))) := lt_min hδ (by positivity)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (slowSparseWeight_tendsto_zero hGap)).2 _ hSmall).exists
  let w := slowSparseWeight p n
  let t := z (p n)
  have hw : 0<w := by dsimp [w,slowSparseWeight];positivity
  have hW : w≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0<t := (hz _).1
  have ht' : t<w := (hz _).2.1
  refine ⟨t,⟨ht,ht'.trans (hn.trans_le (min_le_left _ _))⟩,?_⟩
  have hu : w/2≤(distributedOddsRate σ 1 (ENNReal.ofReal t)).toReal := by
    have H := odds_lattice_proximity_gives_rate_lower σ hw.le (by linarith) ht hσ
      ((slowSparseLaw_grid_distance hGap n).trans (hp n).2.le)
    have htTop : distributedOddsRate σ 1 (ENNReal.ofReal t)≠∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder.distributedOddsRate_le_empty_word σ (show (0:ℝ)≤1 from zero_le_one) _)
    exact (ENNReal.toReal_ofReal (by linarith : 0≤w/2)) ▸ (ENNReal.toReal_mono htTop H)
  have hψt : ψ t<w^2 := (hz (p n)).2.2
  have H := hn.trans_le (min_le_right δ (1/(2*(C+1))))
  have h' := (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp H
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hψt.le hC) (lt_of_lt_of_le ?_ hu)
  have hh := mul_lt_mul_of_pos_left h' hw
  nlinarith

#print axioms singular_continuous_arbitrarily_slow_odds
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
set_option linter.style.haveILetI false

def HasActualBinaryArbitrarilySlowRate (σ : Measure ℝ) (ψ : ℝ→ℝ) : Prop :=
  ∀ C≥(0:ℝ),∀ δ>0,∃ ε∈Ioo (0:ℝ) δ,∃ T : UnitOddsRow→Measure BinaryTagSurface,
    (∀ x,IsProbabilityMeasure (T x)) ∧
    (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) ∧
    (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε ∧
    ∀ (J : UnitOddsRow→Measure BinaryTagSurface) [∀ x,IsProbabilityMeasure (J x)],
      (∀ x,J x=binaryAffineEndpointMixture J x) →
      ∃ x : UnitOddsRow, C*ψ ε<overlapDistance (T x) (J x)

theorem singular_continuous_arbitrarily_slow_actual_binary
    (ψ : ℝ→ℝ) (hψ : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0:ℝ) 1)ᶜ=0 ∧
      0<σ (Ioc (0:ℝ) 1) ∧ (∀ t,σ {t}=0) ∧ σ.MutuallySingular (volume : Measure ℝ) ∧
      HasActualUniformBinaryConvergence σ ∧ HasActualBinaryArbitrarilySlowRate σ ψ := by
  obtain ⟨z,hz⟩ := slowOddsTolerances_exist ψ hψ
  let a := oddsTagAmplitude 1
  have ha : 0<a := oddsTagAmplitude_pos zero_le_one
  obtain ⟨p,hp₀,hp⟩ := slowOddsExponents_exist (fun n=>z n/(2*a)) (fun n=>div_pos (hz n).1 (by positivity))
  have hGap (n : ℕ) := (hp n).1
  let σ := slowSparseLaw p
  letI : IsProbabilityMeasure σ := slowSparseLaw_probability p
  have hσ : σ (Icc (0:ℝ) 1)ᶜ=0 := slowSparseLaw_on_unit_interval hGap hp₀.ge
  refine ⟨σ,inferInstance,hσ,slowSparseLaw_positive_odds hGap hp₀.ge,
    slowSparseLaw_atomless hGap,slowSparseLaw_singular hGap,
    (binary_actual_convergence_iff_dense_support σ zero_lt_one hσ).mpr (slowSparseLaw_dense_group hGap),?_⟩
  intro C hC δ hδ
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (slowSparseWeight_tendsto_zero hGap)).2 _
    (lt_min hδ (show 0<a*Real.exp (-1)/(4*(C+1)) by positivity))).exists
  let w := slowSparseWeight p n
  have hw : 0<w := by dsimp [w,slowSparseWeight];positivity
  have hW : w≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  let f (x : ℝ) := min (oddsLatticeDist w x) 1
  let c := oddsLatticeDist w
  have hF (x : ℝ) : f x∈Icc (0:ℝ) 1 :=
    ⟨le_min (oddsLatticeDist_nonneg w x) zero_le_one,min_le_right _ _⟩
  have hFL : LipschitzWith 1 f := (oddsLatticeDist_lipschitz w).min_const _
  let G := AddSubgroup.zmultiples w
  have hF₀ : f 0=0 := by
    unfold f oddsLatticeDist
    rw [Metric.infDist_zero_of_mem (G.zero_mem),min_eq_left zero_le_one]
  let T := binaryTagPhysical 1 f
  letI (x : UnitOddsRow) : IsProbabilityMeasure (T x) :=
    binaryTagPhysical_probability zero_le_one hF x
  refine ⟨z (p n),⟨(hz _).1,(hz _).2.1.trans (hn.trans_le (min_le_left _ _))⟩,T,
    inferInstance,binaryTagPhysical_isometry zero_le_one hF hFL,?_,?_⟩
  · have hmg : ∀ t, binaryOddsWorstGain T t≤2*a*c t := by
      intro t
      apply binaryTag_worst_odds_gain_bound zero_le_one hF hFL c t (oddsLatticeDist_nonneg _ _)
      intro x
      apply (Metric.le_infDist ⟨0,G.zero_mem⟩).2
      intro y hy
      have hPer : f (x+y)=f x := congrArg (fun v : ℝ=>min v 1) (oddsLatticeDist_period w x hy)
      rw [←hPer]
      have H := hFL.dist_le_mul (x+t) (x+y)
      simpa only [Real.dist_eq,add_sub_add_left_eq_sub,NNReal.coe_one,one_mul] using H
    have hfI : Integrable c σ := by
      apply Integrable.of_bound (oddsLatticeDist_lipschitz w).continuous.measurable.aestronglyMeasurable 1
      filter_upwards [ae_iff.mpr hσ] with t ht
      have ht' : t∈Icc (0:ℝ) 1 := by simpa only [mem_compl_iff,not_not] using ht
      rw [Real.norm_of_nonneg (oddsLatticeDist_nonneg w t)]
      exact (Metric.infDist_le_dist_of_mem G.zero_mem).trans
        (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht'.1];exact ht'.2)
    calc
      _ ≤ ∫⁻ t,ENNReal.ofReal (2*a)*ENNReal.ofReal (c t) ∂σ := by
        apply lintegral_mono
        intro t
        change ENNReal.ofReal (binaryOddsWorstGain T t)≤ENNReal.ofReal (2*a)*ENNReal.ofReal (c t)
        rw [←ENNReal.ofReal_mul (by positivity : 0≤2*a)]
        exact ENNReal.ofReal_le_ofReal (hmg t)
      _ = ENNReal.ofReal ((2*a)*(∫ t,c t ∂σ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ←ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall fun t=>oddsLatticeDist_nonneg w t),
          ←ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hi := (slowSparseLaw_grid_distance hGap n).trans (hp n).2.le
        change (∫ t,c t ∂σ)≤z (p n)/(2*a) at hi
        have H := (le_div_iff₀ (show 0<2*a by positivity)).mp hi
        simpa only [mul_comm] using H
  · intro J _ hJ
    by_contra! hJ0
    have hL := binaryTagPhysical_affine_lower (B:=1) (w:=w/2)
      ⟨by positivity,by linarith⟩ hF hF₀ J hJ (C*ψ (z (p n))) hJ0
    change a*Real.exp (-1)*f (w/2)≤_ at hL
    rw [show f (w/2)=w/2 by unfold f;rw [oddsLatticeDist_half hw.le,min_eq_left (by linarith)]] at hL
    have hB := (lt_div_iff₀ (show 0<4*(C+1) by positivity)).mp
      (hn.trans_le (min_le_right δ (a*Real.exp (-1)/(4*(C+1)))))
    have hψz : ψ (z (p n))<w^2 := (hz _).2.2
    have hZ := mul_le_mul_of_nonneg_left hψz.le hC
    have hBW := mul_lt_mul_of_pos_left hB hw
    nlinarith [mul_nonneg hw.le hw.le]

#print axioms singular_continuous_arbitrarily_slow_actual_binary
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

public section
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

theorem singular_continuous_actual_binary_linear_with_singular_independent_powers :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0:ℝ) 1)ᶜ=0 ∧
      0<σ (Ioc (0:ℝ) 1) ∧ (∀ t,σ {t}=0) ∧ σ.MutuallySingular (volume : Measure ℝ) ∧
      HasActualUniformBinaryLinearRate σ ∧
      ∀ (m : ℕ),0<m → ∀ z : Fin m→Bool,
        ((Measure.pi (fun _ : Fin m=>σ)).map (signedSum z)) ⟂ₘ (volume : Measure ℝ) := by
  refine ⟨cantorFourLaw,inferInstance,cantorFourLaw_on_unit,cantorFourLaw_positive_odds,
    cantorFourLaw_atomless,cantorFourLaw_singular,
    (binary_actual_linear_rate_iff_ac_coupling cantorFourLaw zero_lt_one cantorFourLaw_on_unit).mpr
      cantorFour_has_AC_correlated_signed_sum,fun _ _ z=>?_⟩
  exact cantorFourIndependentSignedLaw_singular z

theorem printed_singular_priors_12_4_5 :
    (∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0:ℝ) 1)ᶜ=0 ∧
      0<σ (Ioc (0:ℝ) 1) ∧ (∀ t,σ {t}=0) ∧ σ.MutuallySingular (volume : Measure ℝ) ∧
      HasActualUniformBinaryLinearRate σ ∧
      ∀ (m : ℕ), 0<m → ∀ z : Fin m→Bool,
        ((Measure.pi (fun _ : Fin m=>σ)).map (signedSum z)) ⟂ₘ (volume : Measure ℝ)) ∧
    (∀ (ψ : ℝ→ℝ), Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0) →
      ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0:ℝ) 1)ᶜ=0 ∧
        0<σ (Ioc (0:ℝ) 1) ∧ (∀ t,σ {t}=0) ∧ σ.MutuallySingular (volume : Measure ℝ) ∧
        HasActualUniformBinaryConvergence σ ∧ HasActualBinaryArbitrarilySlowRate σ ψ) :=
  ⟨singular_continuous_actual_binary_linear_with_singular_independent_powers,
    singular_continuous_arbitrarily_slow_actual_binary⟩

#print axioms singular_continuous_actual_binary_linear_with_singular_independent_powers
#print axioms printed_singular_priors_12_4_5
end InvariantsUniversality.MeasureGeometry.OddsSubgroups
