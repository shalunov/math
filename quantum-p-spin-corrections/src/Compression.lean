module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Paper3.UnfrozenUpper

/-- Cumulative length of the kept set, expressed as the cdf of its
    unnormalized restricted Lebesgue measure. -/
def clock (μ : Measure ℝ) (t : ℝ) := μ.real (Iic t)

theorem clock_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (clock μ) := by
  intro x y h
  exact measureReal_mono (Iic_subset_Iic.mpr h)

theorem clock_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    Continuous (clock μ) := by
  have slope (x y : ℝ) (h : x≤y) : clock μ y-clock μ x ≤ y-x := by
    have hs : Iic y \ Iic x = Ioc x y := Iic_sdiff_Iic
    have h' := measureReal_sdiff (μ:=μ) (Iic_subset_Iic.mpr h) measurableSet_Iic
    rw [hs] at h'
    change μ.real (Iic y)-μ.real (Iic x) ≤ _
    rw [← h',← Real.volume_real_Ioc_of_le h]
    exact ENNReal.toReal_mono (measure_Ioc_lt_top.ne) (hμ _)
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (clock_mono μ h)), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, neg_sub]
    exact slope x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clock_mono μ h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact slope y x h

/-- The measure-preserving compressed clock, valid for every measurable
    kept set, with no finite-union assumption. `hμC` says all mass lies
    in [0,L]; take μ = volume.restrict C. -/
theorem clock_preserving (μ : Measure ℝ) [IsFiniteMeasure μ] {L : ℝ}
    (hL : 0≤L) (hμ : μ≤volume) (hμC : μ (Icc 0 L)ᶜ=0) :
    MeasurePreserving (clock μ) μ (volume.restrict (Icc 0 (μ.real univ))) := by
  let ell := μ.real univ
  have hm := clock_mono μ
  have hco := clock_continuous μ hμ
  have hrest : μ.restrict (Icc 0 L) = μ := Measure.restrict_eq_self_of_ae_mem
    (by rwa [ae_iff] : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) L)
  have hres (S : Set ℝ) (hS : MeasurableSet S) : μ S = μ (S ∩ Icc 0 L) := by
    rw [← Measure.restrict_apply hS, hrest]
  have hbin (t : ℝ) := hres (Iic t) measurableSet_Iic
  have hzero : clock μ 0=0 := by
    have hi : Iic (0:ℝ) ∩ Icc 0 L = {0} := by
      ext z; simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_singleton_iff]
      exact ⟨fun h=>le_antisymm h.1 h.2.1, fun h=>by subst z; exact ⟨le_rfl,le_rfl,hL⟩⟩
    have hz : μ ({0}:Set ℝ)=0 := le_antisymm ((hμ _).trans_eq (measure_singleton _)) (zero_le)
    simp [clock,Measure.real,hbin 0,hi,hz]
  have htop : clock μ L=ell := by
    have hs := Measure.restrict_apply_univ (μ:=μ) (Icc (0:ℝ) L)
    rw [hrest] at hs
    have hi : Iic L ∩ Icc 0 L = Icc 0 L := inter_eq_right.mpr (fun _ h => h.2)
    simp [clock,Measure.real,hbin L,hi,← hs,ell]
  have hn : 0≤ell := measureReal_nonneg
  haveI : IsFiniteMeasure (Measure.map (clock μ) μ) := Measure.isFiniteMeasure_map μ (clock μ)
  refine ⟨hco.measurable,Measure.ext_of_Iic _ _ fun y => ?_⟩
  rw [Measure.map_apply hco.measurable measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 0 with hy|hy
  · have hx : clock μ ⁻¹' Iic y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (not_le.mpr hy) ((measureReal_nonneg (μ:=μ) (s:=Iic x)).trans hx)
    have hE : Iic y ∩ Icc 0 ell = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (not_le.mpr hy) (hx.2.1.trans hx.1)
    rw [hx,hE,measure_empty,measure_empty]
  rcases le_or_gt y ell with hyE|hyE
    -- Use the closed compact sublevel set of the kept-time interval.
  · let T := Icc (0:ℝ) L ∩ clock μ ⁻¹' Iic y
    have hcT : IsCompact T := isCompact_Icc.inter_right (isClosed_Iic.preimage hco)
    have hT : T.Nonempty := ⟨0, ⟨le_rfl,hL⟩, by simpa [hzero] using hy⟩
    obtain ⟨t, ht⟩ := hcT.exists_isGreatest hT
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hL hco.continuousOn
      (show y ∈ Icc (clock μ 0) (clock μ L) by simpa [hzero,htop] using And.intro hy hyE)
    have hsy : clock μ t=y := by
      refine le_antisymm ht.1.2 ?_
      calc y = clock μ s := hs'.symm
           _ ≤ clock μ t := hm (ht.2 ⟨hs,le_of_eq hs'⟩)
    have hpre : (clock μ ⁻¹' Iic y) ∩ Icc 0 L = Iic t ∩ Icc 0 L := by
      ext x; constructor
      · rintro ⟨hx,hx'⟩; exact ⟨ht.2 ⟨hx',hx⟩,hx'⟩
      · rintro ⟨hx,hx'⟩; exact ⟨(hm hx).trans (le_of_eq hsy),hx'⟩
    have htar : Iic y ∩ Icc 0 ell = Icc 0 y := by
      ext x; exact ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2,hx.1,hx.2.trans hyE⟩⟩
    rw [hres _ (hco.measurable measurableSet_Iic), hpre, ← hbin t, htar, Real.volume_Icc, sub_zero, ← hsy]
    exact (ofReal_measureReal (μ:=μ) (s:=Iic t)).symm
  · have hpre : (clock μ ⁻¹' Iic y) ∩ Icc 0 L = Icc 0 L := inter_eq_right.mpr fun x hx =>
      (hm hx.2).trans (htop.trans_le hyE.le)
    have htar : Iic y ∩ Icc 0 ell = Icc 0 ell := inter_eq_right.mpr (fun _ h=>h.2.trans hyE.le)
    rw [hres _ (hco.measurable measurableSet_Iic), hpre,htar, Real.volume_Icc, sub_zero]
    have hv := Measure.restrict_apply_univ (μ:=μ) (Icc (0:ℝ) L)
    rw [hrest] at hv
    simpa [ell] using hv.symm

theorem keepClockPreserving {L : ℝ} (hL : 0≤L)
    {C : Set ℝ} (hC : MeasurableSet C) (hCL : C⊆Icc 0 L) :
    MeasurePreserving (clock (volume.restrict C)) (volume.restrict C)
      (volume.restrict (Icc 0 (volume.real C))) := by
  let μ := volume.restrict C
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hs : μ (Icc 0 L)ᶜ=0 := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have hh : (Icc (0:ℝ) L)ᶜ ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hx.1 (hCL hx.2))
    rw [hh, measure_empty]
  have ht : μ.real univ = volume.real C := by simp [μ,Measure.real]
  rw [← ht]
  exact clock_preserving μ hL hμ hs

/-- Arbitrary-count no-deletion clock tuples on the exact product cube. -/
theorem keepClockProduct {L : ℝ} (hL : 0≤L)
    {C : Set ℝ} (hC : MeasurableSet C) (hCL : C⊆Icc 0 L) (m : ℕ) :
    MeasurePreserving
      (fun u : Fin m → ℝ => fun i => clock (volume.restrict C) (u i))
      (Measure.pi (fun _ : Fin m => volume.restrict C))
      (Measure.pi (fun _ : Fin m => volume.restrict (Icc 0 (volume.real C)))) := by
  exact measurePreserving_pi _ _ (fun _ => keepClockPreserving hL hC hCL)

end Paper3.UnfrozenUpper

open Paper3.UnfrozenUpper
#print axioms clock_mono
#print axioms clock_continuous
#print axioms clock_preserving
#print axioms keepClockPreserving
#print axioms keepClockProduct

