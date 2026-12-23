module
public import SharpRepairBandPreservingStep
import all SharpRepairBandPreservingStep
import all SharpRepairPhysicalAccount
import all SharpRepairParametricBorelAccount
public import Mathlib.MeasureTheory.Measure.SubFinite
public import SharpRepairParametricBorelAccount
public import SharpRepairPhysicalAccount
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators
namespace InvariantsUniversality.Transport.SharpRepair

variable {U : Type*} [MeasurableSpace U]

theorem measure_sum_le_of_initial (μ : ℕ → Measure U) (ν : Measure U)
    (h : ∀ n, ∑ i ∈ Finset.range n, μ i ≤ ν) : Measure.sum μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.sum_apply _ hs]
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hn := h n s
  rwa [Measure.finsetSum_apply] at hn

theorem add_measure_sum_le_of_initial (ρ : Measure U) (μ : ℕ → Measure U) (ν : Measure U)
    (h : ∀ n, ρ + ∑ i ∈ Finset.range n, μ i ≤ ν) : ρ + Measure.sum μ ≤ ν := by
  have he : ρ + Measure.sum μ = Measure.sum (fun
    | 0 => ρ
    | n+1 => μ n) := by
    ext s hs
    rw [Measure.add_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [he]
  apply measure_sum_le_of_initial
  intro n
  cases n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Measure.zero_le _
  | succ n =>
    rw [Finset.sum_range_succ']
    simpa only [add_comm] using h n

/-- Exact telescoping of the entire positive correction law. -/
theorem balanced_prefix (π F D : ℕ → Measure U)
    (h : ∀ n, π (n+1) + D n = π n + F n) (n : ℕ) :
    π n + (∑ i ∈ Finset.range n, D i) = π 0 + ∑ i ∈ Finset.range n, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc
      _ = (π (n+1) + D n) + (∑ i ∈ Finset.range n, D i) := by ac_rfl
      _ = (π n + (∑ i ∈ Finset.range n, D i)) + F n := by rw [h]; ac_rfl
      _ = _ := by rw [ih,add_assoc]

/-- If no finite sequence overspends a positive account, its entire
countable expenditure also fits that original physical account. -/
theorem balanced_total_le (π F D : ℕ → Measure U)
    (h : ∀ n, π (n+1) + D n = π n + F n) :
    Measure.sum D ≤ π 0 + Measure.sum F := by
  apply measure_sum_le_of_initial
  intro n
  calc
    _ ≤ π n + ∑ i ∈ Finset.range n, D i := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.add_apply]
      exact le_add_left le_rfl
    _ = π 0 + ∑ i ∈ Finset.range n, F i := balanced_prefix π F D h n
    _ ≤ π 0 + Measure.sum F := by
      gcongr
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.finsetSum_apply,Measure.sum_apply _ hs]
      exact ENNReal.sum_le_tsum (Finset.range n)

#print axioms balanced_total_le

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem measure_sum_fst_commute (F : ℕ → Measure (X × Y)) :
    (Measure.sum F).fst = Measure.sum (fun n => (F n).fst) :=
  Measure.map_sum measurable_fst.aemeasurable

private theorem measure_sum_snd_commute (F : ℕ → Measure (X × Y)) :
    (Measure.sum F).snd = Measure.sum (fun n => (F n).snd) :=
  Measure.map_sum measurable_snd.aemeasurable

theorem physical_ledger_converges (π F D : ℕ → Measure (X × Y))
    [hπFin : IsFiniteMeasure (π 0)] [IsFiniteMeasure (Measure.sum F)]
    (A : ℕ → Measure X) (B : ℕ → Measure Y) (a : Measure X) (b : Measure Y)
    (h : ∀ n, π (n+1) + D n = π n + F n)
    (hA : ∀ n, (F n).fst = A n + (D n).fst)
    (hB : ∀ n, (F n).snd = B n + (D n).snd)
    (hπA : ∀ n, (π n).fst ≤ a) (hπB : ∀ n, (π n).snd ≤ b)
    (S : Set (X × Y)) (hπS : ∀ᵐ z ∂π 0, z ∈ S)
    (hFS : ∀ n, ∀ᵐ z ∂F n, z ∈ S) :
    let ρ := π 0 + Measure.sum F - Measure.sum D
    ∃ fin : IsFiniteMeasure ρ, letI := fin
      ρ.fst = (π 0).fst + Measure.sum A ∧ ρ.snd = (π 0).snd + Measure.sum B ∧
      ρ.fst ≤ a ∧ ρ.snd ≤ b ∧ (∀ᵐ z ∂ρ, z ∈ S) ∧
      ρ univ = π 0 univ + ∑' n, A n univ := by
  intro ρ
  have hh := balanced_total_le π F D h
  let _ : IsFiniteMeasure (Measure.sum D) := isFiniteMeasure_of_le _ hh
  have hDef : ρ + Measure.sum D = π 0 + Measure.sum F :=
    Measure.sub_add_cancel_of_le hh
  have hFin : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ Measure.sub_le
  have hδA (n : ℕ) : (π (n+1)).fst = (π n).fst + A n := by
    have hc := congrArg Measure.fst (h n)
    rw [Measure.fst_add,Measure.fst_add,hA,← add_assoc] at hc
    have hDfin : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _
      (Measure.le_sum D n)
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (D n).fst) hc
  have hδB (n : ℕ) : (π (n+1)).snd = (π n).snd + B n := by
    have hc := congrArg Measure.snd (h n)
    rw [Measure.snd_add,Measure.snd_add,hB,← add_assoc] at hc
    have hDfin : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _
      (Measure.le_sum D n)
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (D n).snd) hc
  have hAc (n : ℕ) : (π n).fst = (π 0).fst + ∑ i ∈ Finset.range n, A i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδA,ih,Finset.sum_range_succ,add_assoc]
  have hBc (n : ℕ) : (π n).snd = (π 0).snd + ∑ i ∈ Finset.range n, B i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδB,ih,Finset.sum_range_succ,add_assoc]
  have hAFin : ρ.fst = (π 0).fst + Measure.sum A := by
    have hc := congrArg Measure.fst hDef
    rw [Measure.fst_add,Measure.fst_add,measure_sum_fst_commute,measure_sum_fst_commute] at hc
    simp_rw [hA,← Measure.sum_add_sum,← add_assoc] at hc
    rw [← measure_sum_fst_commute D] at hc
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (Measure.sum D).fst) hc
  have hBFin : ρ.snd = (π 0).snd + Measure.sum B := by
    have hc := congrArg Measure.snd hDef
    rw [Measure.snd_add,Measure.snd_add,measure_sum_snd_commute,measure_sum_snd_commute] at hc
    simp_rw [hB,← Measure.sum_add_sum,← add_assoc] at hc
    rw [← measure_sum_snd_commute D] at hc
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (Measure.sum D).snd) hc
  refine ⟨hFin,hAFin,hBFin,?_,?_,?_,?_⟩
  · rw [hAFin]
    exact add_measure_sum_le_of_initial _ _ _ (fun n => (hAc n) ▸ hπA n)
  · rw [hBFin]
    exact add_measure_sum_le_of_initial _ _ _ (fun n => (hBc n) ▸ hπB n)
  · exact ae_mono Measure.sub_le (ae_add_measure_iff.mpr ⟨hπS,Measure.ae_sum_iff.mpr hFS⟩)
  · have hc := congrArg (fun μ : Measure X => μ univ) hAFin
    simpa only [Measure.fst_univ,Measure.add_apply,Measure.sum_apply _ MeasurableSet.univ] using hc

#print axioms physical_ledger_converges

private theorem signedSubVar_le_local {Z : Type*} [MeasurableSpace Z]
    (F G : Measure Z) [IsFiniteMeasure F] [IsFiniteMeasure G] :
    (F.toSignedMeasure - G.toSignedMeasure).totalVariation ≤ F + G := by
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem physical_ledger_total_variation {π F D : ℕ → Measure (X × Y)}
    [hπFin : IsFiniteMeasure (π 0)] [IsFiniteMeasure (Measure.sum F)]
    (h : ∀ n, π (n+1) + D n = π n + F n)
    (v : ℝ≥0∞) (hv : (Measure.sum F + Measure.sum D) univ ≤ v) :
    let ρ := π 0 + Measure.sum F - Measure.sum D
    ∀ (_ : IsFiniteMeasure ρ),
      (ρ.toSignedMeasure - (π 0).toSignedMeasure).totalVariation univ ≤ v := by
  intro ρ fin
  let _ := fin
  have hh := balanced_total_le π F D h
  let _ : IsFiniteMeasure (Measure.sum D) := isFiniteMeasure_of_le _ hh
  have he : ρ + Measure.sum D = π 0 + Measure.sum F := Measure.sub_add_cancel_of_le hh
  have hSigned := Measure.toSignedMeasure_congr he
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add] at hSigned
  have heq : ρ.toSignedMeasure - (π 0).toSignedMeasure =
      (Measure.sum F).toSignedMeasure - (Measure.sum D).toSignedMeasure := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact hSigned.trans (add_comm _ _)
  rw [heq]
  exact (signedSubVar_le_local _ _ univ).trans hv

theorem physical_path_increment_sum_le (δ : ℕ → ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (h : ∀ n, a (n+1) = a n + δ n) (v : ℝ≥0∞)
    (ha : ∀ n, a n ≤ v) (ha₀ : a 0 ≠ ⊤) :
    (∑' n, δ n) ≤ v - a 0 := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hh (k : ℕ) : a k = a 0 + ∑ i ∈ Finset.range k, δ i := by
    induction k with
    | zero => simp
    | succ k ih => rw [h,ih,Finset.sum_range_succ,add_assoc]
  have hr : a 0 + ∑ i ∈ Finset.range n, δ i ≤ v := (hh n) ▸ ha n
  have hr' := tsub_le_tsub_right hr (a 0)
  rwa [add_comm (a 0),ENNReal.add_sub_cancel_right ha₀] at hr'

#print axioms physical_ledger_total_variation
#print axioms physical_path_increment_sum_le


section KernelLedger
variable {A : Type*} [MeasurableSpace A]
variable [MeasurableSpace.CountableOrCountablyGenerated A U]

/-- Positive part of the fibrewise difference of two finite Borel
kernels; it remains Borel without presupposing pointwise order. -/
noncomputable def physicalKernelPositiveDifference (q p : Kernel A U)
    [IsFiniteKernel q] [IsFiniteKernel p] : Kernel A U :=
  physicalKernelDensity (taggedPositiveBank q p).fst
    (fun a => (taggedPositiveBank q p).condKernel a {false} -
              (taggedPositiveBank q p).condKernel a {true})
    (((taggedPositiveBank q p).condKernel.measurable_coe (measurableSet_singleton false)).sub
              ((taggedPositiveBank q p).condKernel.measurable_coe (measurableSet_singleton true)))

theorem physicalKernelPositiveDifference_apply (q p : Kernel A U) [IsFiniteKernel q] [IsFiniteKernel p]
    (a : A) : physicalKernelPositiveDifference q p a = q a - p a := by
  unfold physicalKernelPositiveDifference
  rw [physicalKernelDensity_apply]
  let G := taggedPositiveBank q p
  let f (u : U) := G.condKernel (a,u) {false}
  let g (u : U) := G.condKernel (a,u) {true}
  have hf : Measurable f := (G.condKernel.measurable_coe (measurableSet_singleton false)).comp measurable_prodMk_left
  have hg : Measurable g := (G.condKernel.measurable_coe (measurableSet_singleton true)).comp measurable_prodMk_left
  have hfl : (G.fst a).withDensity f = q a := condTaggedDensityLeft q p a
  have hfr : (G.fst a).withDensity g = p a := condTaggedDensityRight q p a
  let _ : IsFiniteMeasure ((G.fst a).withDensity g) := hfr.symm ▸ IsFiniteKernel.isFiniteMeasure a
  change (G.fst a).withDensity (f-g) = _
  rw [Measure.withDensity_sub hf hg,hfl,hfr]

instance physicalKernelPositiveDifference_finite (q p : Kernel A U)
    [IsFiniteKernel q] [IsFiniteKernel p] : IsFiniteKernel (physicalKernelPositiveDifference q p) :=
  isFiniteKernel_of_le (κ:=physicalKernelPositiveDifference q p) (ν:=q) (fun a => by
    rw [physicalKernelPositiveDifference_apply]
    exact Measure.sub_le)

private theorem jordan_ledger_balance (q p : Measure U) [IsFiniteMeasure q] [IsFiniteMeasure p] :
    q + (p-q) = p + (q-p) := by
  have h := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ:=q) (ν:=p)
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
  exact (sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _)

private theorem jordan_ledger_variation (q p : Measure U) [IsFiniteMeasure q] [IsFiniteMeasure p] :
    (q-p) + (p-q) = (q.toSignedMeasure-p.toSignedMeasure).totalVariation := by
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart]

omit [MeasurableSpace.CountableOrCountablyGenerated A U] in
private theorem kernelSum_finite_of_bound (P : ℕ → Kernel A U) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) (h : ∀ a, (Measure.sum (fun n => P n a)) univ ≤ c) :
    IsFiniteKernel (Kernel.sum P) := by
  refine ⟨c,hc.lt_top,fun a => ?_⟩
  rw [Kernel.sum_apply]
  exact h a

end KernelLedger


section BorelPhysicalLedger
variable {A : Type*} [MeasurableSpace A]

theorem borel_physical_ledger
    (S : Set (X × Y)) (C : Measure (X × Y))
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (π F D : ℕ → Kernel A (X × Y)) (hπF : ∀ n, IsFiniteKernel (π n))
    (I : A → ℕ → Measure X) (J : A → ℕ → Measure Y)
    (d : ℝ≥0∞) (hd : d ≠ ⊤) (v : A → ℝ≥0∞)
    (hv : ∀ a, v a ≤ α.bound) (hUpper : ∀ a n, π n a univ ≤ v a)
    (hBalance : ∀ a n, π (n+1) a + D n a = π n a + F n a)
    (hFX : ∀ a n, (F n a).fst = I a n + (D n a).fst)
    (hFY : ∀ a n, (F n a).snd = J a n + (D n a).snd)
    (hδ : ∀ a n, π (n+1) a univ = π n a univ + I a n univ)
    (hCost : ∀ a n, (F n a + D n a) univ ≤ (2*d+1) * I a n univ)
    (hπA : ∀ a n, (π n a).fst ≤ α a) (hπB : ∀ a n, (π n a).snd ≤ β a)
    (hπS : ∀ a, ∀ᵐ z ∂π 0 a, z ∈ S) (hFS : ∀ a n, ∀ᵐ z ∂F n a, z ∈ S)
    (hπC : ∀ a, π 0 a ≪ C) (hFC : ∀ a n, F n a ≪ C) :
    ∃ ρ : Kernel A (X × Y), ∃ (_ : IsFiniteKernel ρ),
      ∀ a,
      (∀ n, π n a univ ≤ ρ a univ) ∧
      (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, z ∈ S) ∧ ρ a ≪ C ∧
      ((ρ a).toSignedMeasure - (π 0 a).toSignedMeasure).totalVariation univ ≤
         (2*d+1)*(v a-π 0 a univ) := by
  let _ (n : ℕ) := hπF n
  let c := 2*d+1
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hd,by simp⟩
  let Fsum := Kernel.sum F
  let Dsum := Kernel.sum D
  let T := π 0 + Fsum
  have hGain (a : A) : (∑' n, I a n univ) ≤ v a-π 0 a univ :=
    physical_path_increment_sum_le (fun n => I a n univ) (fun n => π n a univ)
      (hδ a) (v a) (hUpper a) (measure_ne_top _ _)
  have hCost' (a : A) : (Measure.sum (fun n => F n a) + Measure.sum (fun n => D n a)) univ ≤
      c*(v a-π 0 a univ) := by
    rw [Measure.sum_add_sum,Measure.sum_apply _ MeasurableSet.univ]
    calc
      _ ≤ ∑' n, c * I a n univ := ENNReal.tsum_le_tsum (hCost a)
      _ = c * (∑' n, I a n univ) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hGain a
  have hFiniteF : IsFiniteKernel Fsum := by
    apply kernelSum_finite_of_bound F (c*α.bound) (ENNReal.mul_ne_top hc α.bound_lt_top.ne)
    intro a
    calc
      _ ≤ (Measure.sum (fun n => F n a) + Measure.sum (fun n => D n a)) univ := by
        rw [Measure.add_apply]
        exact le_add_right le_rfl
      _ ≤ c*(v a-π 0 a univ) := hCost' a
      _ ≤ _ := by gcongr; exact tsub_le_self.trans (hv a)
  let _ := hFiniteF
  have hLE : Dsum ≤ T := by
    intro a
    simp only [Dsum,T,Fsum,add_apply,Kernel.sum_apply]
    exact balanced_total_le (fun n => π n a) (fun n => F n a) (fun n => D n a) (hBalance a)
  let _ : IsFiniteKernel Dsum := isFiniteKernel_of_le hLE
  let ρ := physicalKernelSub T Dsum hLE
  have hρ (a : A) : ρ a = π 0 a + Measure.sum (fun n => F n a) - Measure.sum (fun n => D n a) := by
    unfold ρ T Fsum Dsum
    rw [physicalKernelSub_apply,add_apply,Kernel.sum_apply,Kernel.sum_apply]
  have hBase (a : A) :
      ∃ (_ : IsFiniteMeasure (Measure.sum fun n => F n a)),
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ x ∂ρ a, x ∈ S) ∧
          (ρ a) univ = π 0 a univ + ∑' n, I a n univ := by
    have hFF : IsFiniteMeasure (Measure.sum fun n => F n a) :=
      (Kernel.sum_apply F a) ▸ IsFiniteKernel.isFiniteMeasure (κ:=Fsum) a
    let _ := hFF
    obtain ⟨_,_,_,hA,hB,hS,hM⟩ := physical_ledger_converges
      (fun n => π n a) (fun n => F n a) (fun n => D n a) (I a) (J a) (α a) (β a)
      (hBalance a) (hFX a) (hFY a) (hπA a) (hπB a) S (hπS a) (hFS a)
    exact ⟨hFF,hρ a ▸ hA,hρ a ▸ hB,hρ a ▸ hS,hρ a ▸ hM⟩
  have hρFin : IsFiniteKernel ρ := by infer_instance
  let _ := hρFin
  refine ⟨ρ,hρFin,?_⟩
  intro a
  obtain ⟨hFF,hA,hB,hS,hM⟩ := hBase a
  let _ := hFF
  have hTot (n : ℕ) : π n a univ = π 0 a univ + ∑ i ∈ Finset.range n, I a i univ := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδ a n,ih,Finset.sum_range_succ,add_assoc]
  have hStages (n : ℕ) : π n a univ ≤ ρ a univ := by
    rw [hTot,hM]
    have h := ENNReal.sum_le_tsum (f := fun n => I a n univ) (Finset.range n)
    gcongr
  have hCA : ρ a ≪ C := by
    rw [hρ]
    apply (Measure.absolutelyContinuous_of_le Measure.sub_le).trans
    apply Measure.AbsolutelyContinuous.add_left_iff.2
    refine ⟨hπC a,Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)⟩
    rw [Measure.sum_apply _ hs]
    simp only [funext (fun n => hFC a n h0),tsum_zero]
  have hVar := physical_ledger_total_variation (π:=fun n => π n a) (F:=fun n => F n a)
    (D:=fun n => D n a) (hBalance a) _ (hCost' a)
  have hvar' : ∀ (_ : IsFiniteMeasure (ρ a)),
      ((ρ a).toSignedMeasure - (π 0 a).toSignedMeasure).totalVariation univ ≤ c*(v a-π 0 a univ) := by
    simpa only [hρ a] using hVar
  exact ⟨hStages,hA,hB,hS,hCA,hvar' (IsFiniteKernel.isFiniteMeasure a)⟩

end BorelPhysicalLedger

#print axioms borel_physical_ledger
#print axioms physicalKernelPositiveDifference_apply
#print axioms physical_ledger_converges

section BorelControlledMaximizer
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

structure BorelBandPlan (S : Set (X × Y)) (C : Measure (X × Y))
    (α : Kernel A X) (β : Kernel A Y) where
  law : Kernel A (X × Y)
  finite : IsFiniteKernel law
  first_le : ∀ a, (law a).fst ≤ α a
  second_le : ∀ a, (law a).snd ≤ β a
  legal : ∀ a, ∀ᵐ z ∂law a, z ∈ S
  band : ∀ a, law a ≪ C

set_option maxHeartbeats 1000000 in
theorem borel_band_maximizer_of_cofinal
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (x₀ : X) (y₀ : Y)
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (hFull : physicalForwardControl x₀ y₀ (r ⊗ₘ L) (S \ D) = 0)
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hd : physicalRepairDepth S ≠ ⊤) :
    let C := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
    ∀ (p₀ : BorelBandPlan S C α β) (W : ℕ → BorelBandPlan S C α β),
      (∀ a (q : Measure (X × Y)) [IsFiniteMeasure q],
        q.fst ≤ α a → q.snd ≤ β a → q ≪ C → (∀ᵐ z ∂q, z ∈ S) →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, q univ ≤ (W n).law a univ + ε) →
      ∃ ρ : BorelBandPlan S C α β, letI := ρ.finite; letI := p₀.finite
        ∀ a, (∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
           q.fst ≤ α a → q.snd ≤ β a → q ≪ C → (∀ᵐ z ∂q, z ∈ S) → q univ ≤ ρ.law a univ) ∧
        ((ρ.law a).toSignedMeasure - (p₀.law a).toSignedMeasure).totalVariation univ ≤
           (2*physicalRepairDepth S+1)*(ρ.law a univ-p₀.law a univ) := by
  classical
  intro C p₀ W hW
  let d := physicalRepairDepth S
  let B := BorelBandPlan S C α β
  have step (p q : B) : ∃ f : B, ∃ I : A → Measure X, ∃ J : A → Measure Y,
      ∀ a, (f.law a).fst = (p.law a).fst + I a ∧ (f.law a).snd = (p.law a).snd + J a ∧
        I a univ = q.law a univ-p.law a univ ∧ f.law a univ = p.law a univ + I a univ ∧
        ((f.law a-p.law a)+(p.law a-f.law a)) univ ≤ (2*d+1)*I a univ := by
    let _ := p.finite
    let _ := q.finite
    obtain ⟨P,ρ,hρF,hρ⟩ := physical_parametric_controlled_repair S D hD hSub x₀ y₀ r L
      hLag hDiag hSym hStat hFull q.law p.law α β q.first_le q.second_le p.first_le p.second_le
      q.legal p.legal q.band p.band
    let _ := hρF
    refine ⟨⟨ρ,hρF,fun a => (hρ a).2.2.2.2.2.2.1,
      fun a => (hρ a).2.2.2.2.2.2.2.1,fun a => (hρ a).2.2.2.2.2.2.2.2.1,
      fun a => (hρ a).2.2.2.2.2.2.2.2.2.1⟩,
      fun a => pathStartLaw (fun n => P n a),fun a => pathEndLaw (fun n => P n a),?_⟩
    intro a
    obtain ⟨hδ,_,_,hBack,_,hFlip,_,_,_,_,hGain,hCost⟩ := hρ a
    have hEnds := flipPhysicalPaths_marginals (p.law a) (fun n => P n a) hBack
    refine ⟨hFlip.symm ▸ hEnds.1,hFlip.symm ▸ hEnds.2,hδ,by rw [hδ]; exact hGain,?_⟩
    rw [jordan_ledger_variation,hδ]
    calc
      _ ≤ _ := hCost
      _ ≤ (2*d+1)*(q.law a univ-p.law a univ) := by
        rw [add_mul,one_mul]
        rw [add_comm, mul_assoc]
        gcongr
        exact min_le_left _ _
  choose Next Left Right hStep using step
  let P : ℕ → B := Nat.rec p₀ (fun n p => Next p (W n))
  let π (n : ℕ) := (P n).law
  have hπF (n : ℕ) : IsFiniteKernel (π n) := (P n).finite
  let _ (n : ℕ) := hπF n
  let I (a : A) (n : ℕ) := Left (P n) (W n) a
  let J (a : A) (n : ℕ) := Right (P n) (W n) a
  have hs (a : A) (n : ℕ) :
      (π (n+1) a).fst = (π n a).fst + I a n ∧ (π (n+1) a).snd = (π n a).snd + J a n ∧
        I a n univ = (W n).law a univ-π n a univ ∧ π (n+1) a univ = π n a univ + I a n univ ∧
        ((π (n+1) a-π n a)+(π n a-π (n+1) a)) univ ≤ (2*d+1)*I a n univ :=
    hStep (P n) (W n) a
  let F (n : ℕ) : Kernel A (X × Y) := by
    let _ := hπF (n+1)
    exact physicalKernelPositiveDifference (π (n+1)) (π n)
  let R (n : ℕ) : Kernel A (X × Y) := by
    let _ := hπF (n+1)
    exact physicalKernelPositiveDifference (π n) (π (n+1))
  have hF (a : A) (n : ℕ) : F n a = π (n+1) a-π n a := by
    let _ := hπF (n+1)
    exact physicalKernelPositiveDifference_apply (π (n+1)) (π n) a
  have hR (a : A) (n : ℕ) : R n a = π n a-π (n+1) a := by
    let _ := hπF (n+1)
    exact physicalKernelPositiveDifference_apply (π n) (π (n+1)) a
  have hBal (a : A) (n : ℕ) : π (n+1) a + R n a = π n a + F n a := by
    let _ : IsFiniteMeasure (π (n+1) a) := @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (hπF (n+1)) a
    rw [hF,hR,jordan_ledger_balance]
  have hX (a : A) (n : ℕ) : (F n a).fst = I a n + (R n a).fst := by
    have h := congrArg Measure.fst (hBal a n)
    rw [Measure.fst_add,Measure.fst_add,(hs a n).1,add_assoc] at h
    let _ : IsFiniteMeasure (π n a) := IsFiniteKernel.isFiniteMeasure a
    have h' := congrArg (fun m => m-(π n a).fst) h.symm
    simp only [add_comm (π n a).fst,Measure.add_sub_cancel] at h'
    exact h'
  have hY (a : A) (n : ℕ) : (F n a).snd = J a n + (R n a).snd := by
    have h := congrArg Measure.snd (hBal a n)
    rw [Measure.snd_add,Measure.snd_add,(hs a n).2.1,add_assoc] at h
    let _ : IsFiniteMeasure (π n a) := IsFiniteKernel.isFiniteMeasure a
    have h' := congrArg (fun m => m-(π n a).snd) h.symm
    simp only [add_comm (π n a).snd,Measure.add_sub_cancel] at h'
    exact h'
  have hFdom (a : A) (n : ℕ) : F n a ≤ π (n+1) a := by rw [hF]; exact Measure.sub_le
  let v (a : A) := ⨆ n, π n a univ
  have hv (a : A) : v a ≤ α.bound := by
    apply iSup_le
    intro n
    have h : (π n a).fst univ ≤ α a univ := (P n).first_le a univ
    rw [Measure.fst_univ] at h
    exact h.trans (α.measure_le_bound a _)
  obtain ⟨ρ,hρF,hρ⟩ := borel_physical_ledger S C α β π F R hπF I J d hd v hv
    (fun a n => le_iSup (fun i => π i a univ) n) hBal hX hY
    (fun a n => (hs a n).2.2.2.1)
    (fun a n => by rw [hF,hR]; exact (hs a n).2.2.2.2)
    (fun a n => (P n).first_le a) (fun a n => (P n).second_le a)
    (P 0).legal (fun a n => (Measure.absolutelyContinuous_of_le (hFdom a n)).ae_le ((P (n+1)).legal a))
    (P 0).band (fun a n => (Measure.absolutelyContinuous_of_le (hFdom a n)).trans ((P (n+1)).band a))
  let _ := hρF
  let _ := p₀.finite
  refine ⟨⟨ρ,hρF,fun a => (hρ a).2.1,fun a => (hρ a).2.2.1,
    fun a => (hρ a).2.2.2.1,fun a => (hρ a).2.2.2.2.1⟩,fun a => ⟨?_,?_⟩⟩
  · intro q hq hqX hqY hqC hqS
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨n,hn⟩ := hW a q hqX hqY hqC hqS ε (by exact_mod_cast hε)
    apply hn.trans
    apply add_le_add_left
    apply le_trans _ ((hρ a).1 (n+1))
    rw [(hs a n).2.2.2.1,(hs a n).2.2.1]
    by_cases h : (W n).law a univ ≤ π n a univ
    · exact h.trans le_self_add
    · rw [add_comm,tsub_add_cancel_of_le (le_of_not_ge h)]
  · change ((ρ a).toSignedMeasure - (π 0 a).toSignedMeasure).totalVariation univ ≤
        (2*d+1)*(ρ a univ-π 0 a univ)
    apply ((hρ a).2.2.2.2.2).trans
    have hm : v a-π 0 a univ ≤ ρ a univ-π 0 a univ := tsub_le_tsub_right (iSup_le (hρ a).1) _
    exact mul_le_mul_right hm _

end BorelControlledMaximizer
#print axioms borel_band_maximizer_of_cofinal

end InvariantsUniversality.Transport.SharpRepair

public section
open MeasureTheory Set ProbabilityTheory MeasurableSpace TopologicalSpace
open scoped ENNReal Topology symmDiff ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem exists_countable_measure_test_bank
    [CountablyGenerated X] (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧
      ∀ s : Set X, MeasurableSet s → ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, μ (C n ∆ s) < ε := by
  let M := generateSetAlgebra (countableGeneratingSet X)
  have hA : IsSetAlgebra M := isSetAlgebra_generateSetAlgebra
  have hGc : M.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hGen : MeasurableSpace.generateFrom M = ‹MeasurableSpace X› := by
    exact generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hU : (univ : Set X) ∈ M := hA.univ_mem
  obtain ⟨C,hC⟩ := hGc.exists_eq_range (show M.Nonempty from ⟨univ,hU⟩)
  have hCm (n : ℕ) : C n ∈ M := hC.symm ▸ mem_range_self n
  have hU' : ∃ D : Set (Set X), D.Countable ∧ D ⊆ M ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ},by simp,by simpa using hU,by simp⟩
  refine ⟨C,fun n => ?_,fun s hs ε hε => ?_⟩
  · rw [← hGen]
    exact measurableSet_generateFrom (hCm n)
  · obtain ⟨t,ht,hh⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      hA.isSetRing hU' hGen.symm hs hε
    obtain ⟨n,rfl⟩ := hC ▸ ht
    exact ⟨n,hh⟩


private abbrev SimpleMeasureCode := Σ n : ℕ, Fin n → ℕ

private noncomputable def codeDensity {X : Type*} (F : ℕ → Set X)
    (q : SimpleMeasureCode) (z : X) : ℝ≥0∞ := by
  classical
  exact ⨆ i : Fin q.1, if z ∈ F (q.2 i) then SimpleFunc.ennrealRatEmbed i.val else 0

private theorem codeDensity_measurable (F : ℕ → Set X) (hF : ∀ n, MeasurableSet (F n))
    (q : SimpleMeasureCode) : Measurable (codeDensity F q) :=
  Measurable.iSup (fun i => Measurable.ite (hF (q.2 i)) measurable_const measurable_const)

private noncomputable def codeBound (n : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin n, SimpleFunc.ennrealRatEmbed i.val

private theorem codeBound_finite (n : ℕ) : codeBound n ≠ ⊤ :=
  ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top)

omit [MeasurableSpace X] in
private theorem codeDensity_le_bound (F : ℕ → Set X) (q : SimpleMeasureCode) (z : X) :
    codeDensity F q z ≤ codeBound q.1 := by
  apply iSup_le
  intro i
  split_ifs
  · exact Finset.single_le_sum (f := fun j : Fin _ => SimpleFunc.ennrealRatEmbed j.val)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  · exact zero_le

private theorem eapprox_fin_read {X : Type*} [MeasurableSpace X] (d : X → ℝ≥0∞)
    (hd : Measurable d) (n : ℕ) (z : X) :
    SimpleFunc.eapprox d n z =
      ⨆ i : Fin n, if SimpleFunc.ennrealRatEmbed i.val ≤ d z then SimpleFunc.ennrealRatEmbed i.val else 0 := by
  classical
  rw [SimpleFunc.eapprox,SimpleFunc.approx_apply z hd]
  rw [Finset.sup_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro i
    apply iSup_le
    intro hi
    apply le_iSup_of_le (⟨i,Finset.mem_range.1 hi⟩ : Fin n)
    by_cases h : SimpleFunc.ennrealRatEmbed i ≤ d z <;> simp [h]
  · apply iSup_le
    intro i
    apply le_iSup_of_le i.val
    apply le_iSup_of_le (Finset.mem_range.2 i.isLt)
    by_cases h : SimpleFunc.ennrealRatEmbed i.val ≤ d z <;> simp [h]

private theorem eapprox_le_bound (d : X → ℝ≥0∞) (hd : Measurable d) (n : ℕ) (z : X) :
    SimpleFunc.eapprox d n z ≤ codeBound n := by
  classical
  rw [eapprox_fin_read d hd]
  apply iSup_le
  intro i
  split_ifs
  · exact Finset.single_le_sum (f := fun j : Fin n => SimpleFunc.ennrealRatEmbed j.val)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  · exact zero_le

private theorem codeDensity_measure_finite (C : Measure X) [IsFiniteMeasure C] (F : ℕ → Set X)
    (q : SimpleMeasureCode) : IsFiniteMeasure (C.withDensity (codeDensity F q)) := by
  have hLe := withDensity_mono (μ:=C) (ae_of_all _ (codeDensity_le_bound F q))
  rw [withDensity_const] at hLe
  have hFin : IsFiniteMeasure (codeBound q.1 • C) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (codeBound_finite q.1).lt_top (measure_lt_top _ _)⟩
  exact isFiniteMeasure_of_le _ hLe

private theorem density_restrict_small (C : Measure X) {f : X → ℝ≥0∞}
    {E : Set X} (hE : MeasurableSet E) (c : ℝ≥0∞) (h : ∀ z, f z ≤ c) :
    (C.withDensity f) E ≤ c * C E := by
  rw [withDensity_apply _ hE]
  exact (lintegral_mono (μ:=C.restrict E) h).trans_eq
    (by rw [lintegral_const,Measure.restrict_apply_univ])

/-- A fixed countable bank of finite measures AC to a reference is
variation-dense in its positive finite band, in a witnessed form:
each approximant and target contain a common physical fragment whose
loss in each parent is arbitrarily small. -/
theorem exists_common_fragment_dense_bank [CountablyGenerated X]
    (C : Measure X) [IsFiniteMeasure C] :
    ∃ W : ℕ → Measure X, (∀ n, IsFiniteMeasure (W n) ∧ W n ≪ C) ∧
    ∀ (P : Measure X) [IsFiniteMeasure P], P ≪ C → ∀ (ε : ℝ≥0∞), 0 < ε →
      ∃ n, ∃ H : Measure X, H ≤ P ∧ H ≤ W n ∧
        P univ ≤ H univ + ε ∧ W n univ ≤ H univ + ε := by
  classical
  obtain ⟨F,hFm,hF⟩ := exists_countable_measure_test_bank C
  have hnCode : (univ : Set SimpleMeasureCode).Nonempty := ⟨⟨0,Fin.elim0⟩,mem_univ _⟩
  obtain ⟨e',he'⟩ := Set.countable_univ.exists_surjective hnCode
  let e (i : ℕ) := (e' i).1
  have he (q : SimpleMeasureCode) : ∃ i : ℕ, e i = q := by
    obtain ⟨i,hi⟩ := he' ⟨q,mem_univ _⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  let W (i : ℕ) := C.withDensity (codeDensity F (e i))
  refine ⟨W,fun i => ⟨codeDensity_measure_finite C F (e i),withDensity_absolutelyContinuous _ _⟩,?_⟩
  intro P hPF hPC ε hε
  let d := P.rnDeriv C
  have hd : Measurable d := P.measurable_rnDeriv C
  have hPCd : C.withDensity d = P := Measure.withDensity_rnDeriv_eq _ _ hPC
  let Q (n : ℕ) := C.withDensity (SimpleFunc.eapprox d n)
  have hCofinal : (⨆ n, Q n univ) = P univ := by
    calc
      _ = ⨆ n, (SimpleFunc.eapprox d n).lintegral C := by
        congr 1
        funext n
        change (C.withDensity (SimpleFunc.eapprox d n)) univ = _
        rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,SimpleFunc.lintegral_eq_lintegral]
      _ = _ := by
        rw [← lintegral_eq_iSup_eapprox_lintegral hd,← hPCd,withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨n,hn⟩ : ∃ n, P univ ≤ Q n univ + ε/2 := by
    by_contra! hh
    have h := iSup_le (fun n => (hh n).le)
    rw [← ENNReal.iSup_add,hCofinal] at h
    exact (not_lt_of_ge h) (ENNReal.lt_add_right (measure_ne_top P _) hHalf.ne')
  let E (i : Fin n) := {z : X | SimpleFunc.ennrealRatEmbed i.val ≤ d z}
  have hE (i : Fin n) : MeasurableSet (E i) := measurableSet_le measurable_const hd
  obtain ⟨δ,hδ,hδsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.mul_ne_top (codeBound_finite n) (by simp : (n : ℝ≥0∞) ≠ ⊤)) hHalf.ne'
  have gg (i : Fin n) : ∃ j, C (F j ∆ E i) < (δ : ℝ≥0∞) :=
    hF _ (hE i) (δ : ℝ≥0∞) (ENNReal.coe_pos.2 hδ)
  choose J hJ using gg
  obtain ⟨j,hj⟩ := he (⟨n,J⟩ : SimpleMeasureCode)
  let N := ⋃ i : Fin n, F (J i) ∆ E i
  have hN : MeasurableSet N := MeasurableSet.iUnion (fun i => (hFm _).symmDiff (hE i))
  have hSmall : codeBound n * C N ≤ ε/2 := by
    have hNle : C N ≤ (n : ℝ≥0∞) * (δ : ℝ≥0∞) := by
      calc
        _ ≤ ∑ i : Fin n, C (F (J i) ∆ E i) := measure_iUnion_fintype_le C _
        _ ≤ ∑ _ : Fin n, (δ : ℝ≥0∞) := Finset.sum_le_sum (fun i _ => (hJ i).le)
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ codeBound n * ((n : ℝ≥0∞) * (δ : ℝ≥0∞)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc,mul_comm _ (δ : ℝ≥0∞)]; exact hδsmall.le
  let g := codeDensity F (⟨n,J⟩ : SimpleMeasureCode)
  have hg : Measurable g := codeDensity_measurable F hFm _
  have hgEq (z : X) (hz : z ∈ Nᶜ) : g z = SimpleFunc.eapprox d n z := by
    rw [eapprox_fin_read d hd]
    unfold g codeDensity
    congr 1
    funext i
    have hc : z ∉ F (J i) ∆ E i := fun hh => hz (mem_iUnion.2 ⟨i,hh⟩)
    have heq : z ∈ F (J i) ↔ z ∈ E i := by
      constructor
      · intro h
        exact Classical.byContradiction (fun h' => hc (Or.inl ⟨h,h'⟩))
      · intro h
        exact Classical.byContradiction (fun h' => hc (Or.inr ⟨h,h'⟩))
    exact ite_congr (propext heq) (fun _ => rfl) (fun _ => rfl)
  have hW : W j = C.withDensity g := by
    change C.withDensity (codeDensity F (e j)) = C.withDensity g
    rw [hj]
  let H := (W j).restrict Nᶜ
  have hH : H = (Q n).restrict Nᶜ := by
    change (W j).restrict Nᶜ = (Q n).restrict Nᶜ
    rw [hW]
    change (C.withDensity g).restrict Nᶜ = (C.withDensity (SimpleFunc.eapprox d n)).restrict Nᶜ
    rw [restrict_withDensity hN.compl,restrict_withDensity hN.compl]
    exact withDensity_congr_ae ((ae_restrict_mem hN.compl).mono hgEq)
  have hQle : Q n ≤ P := by
    rw [← hPCd]
    exact withDensity_mono (ae_of_all _ (fun z =>
      (le_iSup (fun k => SimpleFunc.eapprox d k z) n).trans_eq (SimpleFunc.iSup_eapprox_apply hd z)))
  have hLossW : (W j) N ≤ ε/2 :=
    (hW ▸ density_restrict_small C hN (codeBound n) (codeDensity_le_bound F _)).trans hSmall
  have hLossQ : Q n N ≤ ε/2 :=
    (density_restrict_small C hN (codeBound n) (eapprox_le_bound d hd n)).trans hSmall
  have hEqW : W j univ = H univ + W j N := by
    rw [show H = (W j).restrict Nᶜ from rfl,Measure.restrict_apply_univ,add_comm]
    exact (measure_add_measure_compl hN).symm
  have hEqQ : Q n univ = H univ + Q n N := by
    rw [hH,Measure.restrict_apply_univ,add_comm]
    exact (measure_add_measure_compl hN).symm
  refine ⟨j,H,(hH ▸ Measure.restrict_le_self).trans hQle,Measure.restrict_le_self,?_,?_⟩
  · rw [hEqQ] at hn
    calc
      _ ≤ H univ + Q n N + ε/2 := hn
      _ ≤ H univ + ε/2 + ε/2 := by gcongr
      _ = _ := by rw [add_assoc,ENNReal.add_halves]
  · rw [hEqW]
    gcongr
    exact hLossW.trans ENNReal.half_le_self


section Thinning

variable {A : Type*} [MeasurableSpace A]

theorem parametric_clip_first [CountablyGenerated X] (P : Kernel A (X × Y)) (a : Kernel A X)
    [IsFiniteKernel P] [IsFiniteKernel a] :
    ∃ Q : Kernel A (X × Y), ∃ (_ : IsFiniteKernel Q),
      ∀ z, Q z ≤ P z ∧ (Q z).fst = (P z).fst ⊓ a z := by
  let J := physicalKernelInf P.fst a
  have hJ : J ≤ P.fst := fun z => by
    change physicalKernelInf P.fst a z ≤ P.fst z
    rw [physicalKernelInf_apply]
    exact inf_le_left
  let _ : IsFiniteKernel J := isFiniteKernel_of_le hJ
  obtain ⟨f,hf,hB,hR⟩ := physical_kernel_acceptance P.fst J hJ
  let g (p : A × (X × Y)) := f (p.1,p.2.1)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hG (p : A × (X × Y)) : g p ≤ 1 := hB _ _
  let Q := physicalKernelDensity P g hg
  have hQ : Q ≤ P := physicalKernelDensity_le_bounded P g hg hG
  refine ⟨Q,isFiniteKernel_of_le hQ,fun z => ⟨hQ z,?_⟩⟩
  have hD : Q z = (P z).withDensity ((fun x => f (z,x)) ∘ Prod.fst) :=
    physicalKernelDensity_apply P g hg z
  rw [hD]
  change ((P z).withDensity ((fun x => f (z,x)) ∘ Prod.fst)).map Prod.fst = _
  have hMe : Measurable (fun x : X => f (z,x)) := hf.comp measurable_prodMk_left
  rw [map_withDensity_comp (P z) Prod.fst measurable_fst (fun x : X => f (z,x)) hMe]
  have hRet := hR z
  rw [Kernel.fst_apply] at hRet
  rw [hRet]
  change physicalKernelInf P.fst a z = _
  rw [physicalKernelInf_apply,Kernel.fst_apply]
  rfl

theorem parametric_clip_second [CountablyGenerated Y] (P : Kernel A (X × Y)) (b : Kernel A Y)
    [IsFiniteKernel P] [IsFiniteKernel b] :
    ∃ Q : Kernel A (X × Y), ∃ (_ : IsFiniteKernel Q),
      ∀ z, Q z ≤ P z ∧ (Q z).snd = (P z).snd ⊓ b z := by
  let J := physicalKernelInf P.snd b
  have hJ : J ≤ P.snd := fun z => by
    change physicalKernelInf P.snd b z ≤ P.snd z
    rw [physicalKernelInf_apply]
    exact inf_le_left
  let _ : IsFiniteKernel J := isFiniteKernel_of_le hJ
  obtain ⟨f,hf,hB,hR⟩ := physical_kernel_acceptance P.snd J hJ
  let g (p : A × (X × Y)) := f (p.1,p.2.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hG (p : A × (X × Y)) : g p ≤ 1 := hB _ _
  let Q := physicalKernelDensity P g hg
  have hQ : Q ≤ P := physicalKernelDensity_le_bounded P g hg hG
  refine ⟨Q,isFiniteKernel_of_le hQ,fun z => ⟨hQ z,?_⟩⟩
  have hD : Q z = (P z).withDensity ((fun x => f (z,x)) ∘ Prod.snd) :=
    physicalKernelDensity_apply P g hg z
  rw [hD]
  change ((P z).withDensity ((fun x => f (z,x)) ∘ Prod.snd)).map Prod.snd = _
  have hMe : Measurable (fun x : Y => f (z,x)) := hf.comp measurable_prodMk_left
  rw [map_withDensity_comp (P z) Prod.snd measurable_snd (fun x : Y => f (z,x)) hMe]
  have hRet := hR z
  rw [Kernel.snd_apply] at hRet
  rw [hRet]
  change physicalKernelInf P.snd b z = _
  rw [physicalKernelInf_apply,Kernel.snd_apply]
  rfl

theorem common_fragment_survives_double_clip
    (P Q T H : Measure (X × Y)) [IsFiniteMeasure P] [IsFiniteMeasure H]
    (a : Measure X) (b : Measure Y) (hH : H ≤ P)
    (hHX : H.fst ≤ a) (hHY : H.snd ≤ b)
    (hQ : Q ≤ P) (hQX : Q.fst = P.fst ⊓ a)
    (hTY : T.snd = Q.snd ⊓ b) :
    H univ ≤ T univ + (P univ - H univ) := by
  let K := H ⊓ Q
  let _ : IsFiniteMeasure Q := isFiniteMeasure_of_le _ hQ
  let _ : IsFiniteMeasure K := isFiniteMeasure_of_le _ (inf_le_left : K ≤ H)
  have ha : H.fst ≤ Q.fst := by rw [hQX]; exact le_inf (Measure.fst_mono hH) hHX
  have hb : K.snd ≤ T.snd := by
    rw [hTY]
    exact le_inf (Measure.snd_mono inf_le_right) ((Measure.snd_mono inf_le_left).trans hHY)
  have hK : K univ ≤ T univ := by simpa only [Measure.snd_univ] using hb univ
  have hQm : H univ ≤ Q univ := by simpa only [Measure.fst_univ] using ha univ
  have hRem := meet_residual_le_budget_residual H Q P hH hQ
  have hRem' : (H-K) univ ≤ P univ-H univ := by
    calc
      _ ≤ (P-Q) univ := hRem univ
      _ = P univ-Q univ := Measure.sub_apply MeasurableSet.univ hQ
      _ ≤ _ := tsub_le_tsub_left hQm _
  calc
    H univ = K univ + (H-K) univ := by
      rw [← Measure.add_apply,add_comm,Measure.sub_add_cancel_of_le inf_le_left]
    _ ≤ _ := add_le_add hK hRem'

/-- One jointly Borel list is cofinal in mass among ALL feasible plans
in the fixed physical control band, not just a countable budget set. -/
theorem exists_cofinal_borel_clipped_bank
    [CountablyGenerated X] [CountablyGenerated Y]
    (C : Measure (X × Y)) [IsFiniteMeasure C] (S : Set (X × Y)) (hS : ∀ᵐ z ∂C, z ∈ S)
    (a : Kernel A X) (b : Kernel A Y) [IsFiniteKernel a] [IsFiniteKernel b] :
    ∃ W : ℕ → Kernel A (X × Y), (∀ n, IsFiniteKernel (W n)) ∧
      (∀ n z, (W n z).fst ≤ a z ∧ (W n z).snd ≤ b z ∧ W n z ≪ C ∧ (∀ᵐ x ∂W n z, x ∈ S)) ∧
      ∀ z (P : Measure (X × Y)) [IsFiniteMeasure P],
        P.fst ≤ a z → P.snd ≤ b z → P ≪ C → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ n, P univ ≤ W n z univ + ε := by
  obtain ⟨D,hD,hApprox⟩ := exists_common_fragment_dense_bank C
  have hi (n : ℕ) : IsFiniteMeasure (D n) := (hD n).1
  let _ (n : ℕ) := hi n
  let ρ (n : ℕ) := Kernel.const A (D n)
  have hr (n : ℕ) : IsFiniteKernel (ρ n) := by unfold ρ; infer_instance
  let _ (n : ℕ) := hr n
  choose U hUF hU using fun n => parametric_clip_first (ρ n) a
  let _ (n : ℕ) := hUF n
  choose W hWF hW using fun n => parametric_clip_second (U n) b
  have hU0 (n : ℕ) (z : A) : U n z ≤ D n := by simpa only [ρ,Kernel.const_apply] using (hU n z).1
  have hUX (n : ℕ) (z : A) : (U n z).fst = (D n).fst ⊓ a z := by
    simpa only [ρ,Kernel.const_apply] using (hU n z).2
  have hBand (n : ℕ) (z : A) : W n z ≪ C :=
    (Measure.absolutelyContinuous_of_le ((hW n z).1.trans (hU0 n z))).trans (hD n).2
  refine ⟨W,hWF,fun n z => ⟨?_,?_,hBand n z,(hBand n z).ae_le hS⟩,?_⟩
  · exact (Measure.fst_mono (hW n z).1).trans ((hUX n z).trans_le inf_le_right)
  · exact (hW n z).2.trans_le inf_le_right
  intro z P hP hPX hPY hPC ε hε
  obtain ⟨n,H,hHP,hHD,hMassP,hMassD⟩ := hApprox P hPC (ε/2) (ENNReal.half_pos hε.ne')
  let _ : IsFiniteMeasure H := isFiniteMeasure_of_le _ hHP
  have ht := common_fragment_survives_double_clip (D n) (U n z) (W n z) H (a z) (b z) hHD
    ((Measure.fst_mono hHP).trans hPX) ((Measure.snd_mono hHP).trans hPY)
    (hU0 n z) (hUX n z) (hW n z).2
  have hSmall : D n univ-H univ ≤ ε/2 := tsub_le_iff_right.mpr (by simpa [add_comm] using hMassD)
  refine ⟨n,?_⟩
  calc
    _ ≤ H univ + ε/2 := hMassP
    _ ≤ (W n z univ + (D n univ-H univ)) + ε/2 := by gcongr
    _ ≤ (W n z univ + ε/2) + ε/2 := by gcongr
    _ = _ := by rw [add_assoc,ENNReal.add_halves]

end Thinning

#print axioms exists_cofinal_borel_clipped_bank
#print axioms exists_common_fragment_dense_bank

section BorelControlledMaximizer
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

set_option maxHeartbeats 1000000 in
theorem borel_band_maximizer
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (x₀ : X) (y₀ : Y)
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (hFull : physicalForwardControl x₀ y₀ (r ⊗ₘ L) (S \ D) = 0)
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hd : physicalRepairDepth S ≠ ⊤) :
    let C := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
    ∀ (p₀ : BorelBandPlan S C α β),
      ∃ ρ : BorelBandPlan S C α β, letI := ρ.finite; letI := p₀.finite
        ∀ a, (∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
           q.fst ≤ α a → q.snd ≤ β a → q ≪ C → (∀ᵐ z ∂q, z ∈ S) → q univ ≤ ρ.law a univ) ∧
        ((ρ.law a).toSignedMeasure - (p₀.law a).toSignedMeasure).totalVariation univ ≤
           (2*physicalRepairDepth S+1)*(ρ.law a univ-p₀.law a univ) := by
  intro C p₀
  have hCFin : IsFiniteMeasure C := by
    change IsFiniteMeasure ((r ⊗ₘ L).restrict (range (forwardTag x₀ y₀)) |>.map controlledForwardRead)
    infer_instance
  let _ := hCFin
  have hCC : ∀ᵐ z ∂(C.restrict D), z ∈ S :=
    (ae_restrict_mem hD).mono hSub
  obtain ⟨Q,hQF,hQ,hDense⟩ := exists_cofinal_borel_clipped_bank (C.restrict D) S hCC α β
  have hAC : C.restrict D ≪ C := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  let W (n : ℕ) : BorelBandPlan S C α β :=
    ⟨Q n,hQF n,fun a => (hQ n a).1,fun a => (hQ n a).2.1,fun a => (hQ n a).2.2.2,
      fun a => (hQ n a).2.2.1.trans hAC⟩
  apply borel_band_maximizer_of_cofinal S D hD hSub x₀ y₀ r L hLag hDiag hSym hStat hFull α β hd p₀ W
  intro a q hq hqX hqY hqC hqS ε hε
  have hn : ∀ᵐ z ∂q, z ∉ S \ D := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hqC hFull
  have hqD : ∀ᵐ z ∂q, z ∈ D := by
    filter_upwards [hqS,hn] with z hz hno
    exact Classical.byContradiction (fun h => hno ⟨hz,h⟩)
  have hqCr := hqC.restrict D
  rw [Measure.restrict_eq_self_of_ae_mem hqD] at hqCr
  exact hDense a q hqX hqY hqCr ε hε

end BorelControlledMaximizer
#print axioms borel_band_maximizer

end InvariantsUniversality.Transport.SharpRepair
