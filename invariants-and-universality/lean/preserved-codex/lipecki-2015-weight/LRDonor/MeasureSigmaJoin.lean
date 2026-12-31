module

public import MeasureGeometry
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
open TopologicalSpace
open scoped NNReal

open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def boundedFunctionals (R : ℝ) : Set (E → ℝ) :=
  { f | (∀ x y, f (x + y) = f x + f y) ∧
        (∀ (a : ℝ) x, f (a • x) = a * f x) ∧
        (∀ x, f x ∈ Icc (- (R * ‖x‖)) (R * ‖x‖)) }

theorem boundedFunctionals_compact (R : ℝ) :
    IsCompact (boundedFunctionals (E := E) R) := by
  have hc : IsCompact {f : E → ℝ | ∀ x, f x ∈ Icc (-(R * ‖x‖)) (R * ‖x‖)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have ha : IsClosed { f : E → ℝ | ∀ x y, f (x + y) = f x + f y } := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have hs : IsClosed { f : E → ℝ | ∀ (a : ℝ) x, f (a • x) = a * f x } := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (a • x)) (continuous_const.mul (continuous_apply x))
  convert (hc.inter_right ha).inter_right hs using 1
  ext f
  simp only [boundedFunctionals, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem boundedFunctionals_iff (R : ℝ) (hR : 0 ≤ R) (f : E → ℝ) :
    f ∈ boundedFunctionals R ↔ ∃ L : StrongDual ℝ E, ‖L‖ ≤ R ∧ ⇑L = f := by
  constructor
  · rintro ⟨hadd, hsmul, hbd⟩
    let fl : E →ₗ[ℝ] ℝ := { toFun := f, map_add' := hadd, map_smul' := hsmul }
    have hb (x : E) : ‖fl x‖ ≤ R * ‖x‖ := by
      exact abs_le.mpr (hbd x)
    exact ⟨fl.mkContinuous R hb, ContinuousLinearMap.opNorm_le_bound _ hR hb, rfl⟩
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun x y => L.map_add x y, fun a x => L.map_smul a x, fun x => ?_⟩
    exact abs_le.mp (L.le_of_opNorm_le hL x)

theorem exists_boundedFunctional_of_finite (R : ℝ) (hR : 0 ≤ R) {ι : Type*}
    (x : ι → E) (v : ι → ℝ)
    (h : ∀ s : Finset ι, ∀ ε > (0 : ℝ), ∃ L : StrongDual ℝ E,
       ‖L‖ ≤ R ∧ ∀ i ∈ s, |L (x i) - v i| ≤ ε) :
    ∃ L : StrongDual ℝ E, ‖L‖ ≤ R ∧ ∀ i, L (x i) = v i := by
  classical
  let D (p : ι × {ε : ℝ // 0 < ε}) := { f : E → ℝ | |f (x p.1) - v p.1| ≤ p.2.1 }
  have hD (p) : IsClosed (D p) :=
    isClosed_Iic.preimage (((continuous_apply (x p.1)).sub continuous_const).abs)
  have hF : ¬ Disjoint (boundedFunctionals (E := E) R) (⋂ p, D p) := by
    intro hd
    obtain ⟨s, hs⟩ := (boundedFunctionals_compact (E := E) R).elim_finite_subfamily_closed D hD hd
    have hlow (u : Finset (ι × {ε : ℝ // 0 < ε})) :
        ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ u, ε ≤ p.2.1 := by
      induction u using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨ε, he, hb⟩ := ih
        refine ⟨min ε a.2.1, lt_min he a.2.2, ?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hb _ hp)
    obtain ⟨ε, he, hb⟩ := hlow s
    obtain ⟨L, hL, hLs⟩ := h (s.image Prod.fst) ε he
    have hbL : (⇑L : E → ℝ) ∈ boundedFunctionals R := (boundedFunctionals_iff R hR _).mpr ⟨L,hL,rfl⟩
    have hdL : (⇑L : E → ℝ) ∈ ⋂ i ∈ s, D i := by
      simp only [mem_iInter]
      intro p hp
      exact (hLs _ (Finset.mem_image_of_mem _ hp)).trans (hb p hp)
    exact Set.disjoint_left.mp hs hbL hdL
  obtain ⟨f,hf,hfv⟩ := Set.not_disjoint_iff.mp hF
  obtain ⟨L,hL,rfl⟩ := (boundedFunctionals_iff R hR _).mp hf
  refine ⟨L,hL,fun i => ?_⟩
  by_contra hne
  have hpos : 0 < |L (x i) - v i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hh := mem_iInter.mp hfv (i,⟨|L (x i) - v i| / 2, half_pos hpos⟩)
  exact (not_le_of_gt (half_lt_self hpos)) hh

end Phi26

namespace Phi26
set_option maxSynthPendingDepth 5
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

noncomputable def radonIntegralDual (μ : Measure K) [IsFiniteMeasure μ] :
    (C(K,ℝ) →L[ℝ] ℝ) :=
  (show C(K,ℝ) →ₗ[ℝ] ℝ from
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g =>
        integral_add (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a f => integral_smul a (fun x => f x) }).mkContinuous
    (μ.real univ) fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
      simpa [mul_comm] using norm_integral_le_of_norm_le_const
        (μ := μ) (Filter.Eventually.of_forall f.norm_coe_le_norm)

omit [T2Space K] in
@[simp] theorem radonIntegralDual_apply (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℝ)) :
    radonIntegralDual μ f = ∫ x, f x ∂μ := rfl

noncomputable def radonBanachWeak (μ : Measure K) [IsFiniteMeasure μ] :
    WeakSpace ℝ ((C(K,ℝ) →L[ℝ] ℝ)) := toWeakSpace ℝ _ (radonIntegralDual μ)

theorem someDualApprox (B : Set K) (hB : MeasurableSet B) {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (s : Finset ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(K,ℝ), ‖f‖ ≤ 1 ∧ ∀ i ∈ s,
      |(∫ x, f x ∂μ i) - (μ i).real B| ≤ ε := by
  classical
  have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hC (i) : ∃ C, C ⊆ B ∧ IsCompact C ∧ μ i B < μ i C + ENNReal.ofReal ε :=
    hB.exists_isCompact_lt_add (by finiteness) he
  have hU (i) : ∃ U, U ⊇ B ∧ IsOpen U ∧ μ i U ≤ μ i B + ENNReal.ofReal ε :=
    B.exists_isOpen_le_add (μ i) he
  choose C hCB hCc hCl using hC
  choose U hBU hUo hUl using hU
  let C' : Set K := ⋃ i : s, C i.1
  let U' : Set K := ⋂ i : s, U i.1
  have hC' : IsCompact C' := isCompact_iUnion fun i => hCc i.1
  have hU' : IsOpen U' := isOpen_iInter_of_finite fun i => hUo i.1
  have hCU : C' ⊆ U' := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iInter.mpr (fun j => hBU j.1 (hCB i.1 hi))
  obtain ⟨f,hf1,_,hfs,hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC' hU' hCU
  refine ⟨f, (ContinuousMap.norm_le f zero_le_one).mpr fun x =>
    abs_le.mpr ⟨(by linarith [(hf01 x).1]), (hf01 x).2⟩, ?_⟩
  intro i hi
  have hcf (x) : (C i).indicator (fun _ : K => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ C i
    · have h := hf1 (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
      simpa [hx] using h.ge
    · simpa [hx] using (hf01 x).1
  have hfu (x) : f x ≤ (U i).indicator (fun _ : K => (1:ℝ)) x := by
    by_cases hx : x ∈ U i
    · simpa [hx] using (hf01 x).2
    · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => hx (mem_iInter.mp (hfs hm) ⟨i,hi⟩))
      simp [hx,hzero]
  have hfint := f.continuous.integrable_of_hasCompactSupport
    (μ := μ i) (HasCompactSupport.of_compactSpace _)
  have hlo : (μ i).real (C i) ≤ ∫ x, f x ∂μ i := by
    rw [← integral_indicator_one (hCc i).measurableSet]
    exact integral_mono ((integrable_const (1:ℝ)).indicator (hCc i).measurableSet) hfint hcf
  have hhi : (∫ x, f x ∂μ i) ≤ (μ i).real (U i) := by
    rw [← integral_indicator_one (hUo i).measurableSet]
    exact integral_mono hfint ((integrable_const (1:ℝ)).indicator (hUo i).measurableSet) hfu
  have hlo' : (μ i).real B < (μ i).real (C i) + ε := by
    have ht := ENNReal.toReal_strict_mono (by finiteness : μ i (C i) + ENNReal.ofReal ε ≠ ∞)
      (hCl i)
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hε.le, measure_ne_top] using ht
  have hhi' : (μ i).real (U i) ≤ (μ i).real B + ε := by
    have ht := ENNReal.toReal_mono (by finiteness : μ i B + ENNReal.ofReal ε ≠ ∞) (hUl i)
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hε.le, measure_ne_top] using ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radonEvent_bidual (B : Set K) (hB : MeasurableSet B) {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular] :
    ∃ L : ((C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ), ‖L‖ ≤ 1 ∧
      ∀ i, L (radonIntegralDual (μ i)) = (μ i).real B := by
  apply exists_boundedFunctional_of_finite 1 zero_le_one
  intro s ε hε
  obtain ⟨f, hf, happ⟩ := someDualApprox B hB μ s ε hε
  let L : ((C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ f
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    change ‖g f‖ ≤ 1 * ‖g‖
    simpa [mul_comm] using g.le_of_opNorm_le (le_refl ‖g‖) f |>.trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg g))
  exact ⟨L, hL, fun i hi => happ i hi⟩

end Phi26

namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem radonBanachWeak_uniform_continuity_at_empty {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (hcompact : IsCompact (Set.range (fun i => radonBanachWeak (μ i))))
    (T : ℕ → Set K) (hT : ∀ n, MeasurableSet (T n)) (hmono : Antitone T)
    (hempty : (⋂ n, T n) = ∅) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, (μ i).real (T n) < ε := by
  classical
  choose L hLn hL using (fun n => radonEvent_bidual (T n) (hT n) μ)
  let D (n : ℕ) : Set (WeakSpace ℝ ((C(K,ℝ) →L[ℝ] ℝ))) :=
    { f | ε ≤ L n f }
  have hc (n) : IsClosed (D n) :=
    isClosed_Ici.preimage (WeakBilin.eval_continuous (topDualPairing ℝ _).flip (L n))
  have hd : Disjoint (Set.range (fun i => radonBanachWeak (μ i))) (⋂ n, D n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ h
    have ht0 := tendsto_measure_iInter_atTop (μ := μ i) (fun n => (hT n).nullMeasurableSet)
      hmono ⟨0, by finiteness⟩
    rw [hempty, measure_empty] at ht0
    have ht : Tendsto (fun n => (μ i).real (T n)) atTop (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
    obtain ⟨n,hn⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    have hh : ε ≤ L n (radonIntegralDual (μ i)) := mem_iInter.mp h n
    exact (not_le_of_gt hn) (hL n i ▸ hh)
  obtain ⟨u,hu⟩ := hcompact.elim_finite_subfamily_closed D hc hd
  refine ⟨u.sup id, fun n hn i => ?_⟩
  by_contra! hni
  have ht : radonBanachWeak (μ i) ∈ ⋂ j ∈ u, D j := by
    simp only [mem_iInter]
    intro j hj
    change ε ≤ L j (radonIntegralDual (μ i))
    rw [hL]
    exact hni.trans (measureReal_mono (hmono (le_trans (Finset.le_sup (f := id) hj) hn)))
  exact Set.disjoint_left.mp hu (Set.mem_range_self i) ht

end Phi26

namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem radonBanachWeak_uniform_disjoint {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (hcompact : IsCompact (Set.range (fun i => radonBanachWeak (μ i))))
    (C : ℕ → Set K) (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, (μ i).real (C n) < ε := by
  let T (k : ℕ) := ⋃ j : {j : ℕ // k ≤ j}, C j.1
  have hT (k) : MeasurableSet (T k) := MeasurableSet.iUnion fun j => hC j.1
  have hmono : Antitone T := by
    intro n m hnm x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j.1,hnm.trans j.2⟩,hj⟩
  have hempty : (⋂ k, T k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx (i.1 + 1))
    exact Set.disjoint_left.mp (hd (Nat.ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) j.2))) hi hj
  obtain ⟨N,hN⟩ := radonBanachWeak_uniform_continuity_at_empty μ hcompact T hT hmono hempty ε hε
  refine ⟨N,fun n hn i => ?_⟩
  have hincl : C n ⊆ T n := fun _ hx => mem_iUnion.mpr ⟨⟨n,le_rfl⟩,hx⟩
  exact (measureReal_mono hincl).trans_lt (hN n hn i)

end Phi26

open MeasureTheory Set Function Topology
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 480000
variable {Ω : Type*}
local instance phase26StoneBorel (A : ConcreteSetAlgebra Ω) :
    MeasurableSpace (RawStoneSpace A) := borel _
local instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

variable {A B : ConcreteSetAlgebra Ω} (c : FinitePositiveEventCharge A)
    (hAB : A.events ⊆ B.events)

abbrev RawChargeExtensions :=
  {d : FinitePositiveEventCharge B // RawChargeExtends c hAB d}

noncomputable def rawExtensionBanachWeakBody :
    Set (WeakSpace ℝ (C(RawStoneSpace B,ℝ) →L[ℝ] ℝ)) :=
  Set.range (fun d : RawChargeExtensions c hAB =>
    Phi26.radonBanachWeak ((rawChargeRadon d.1).1 : Measure (RawStoneSpace B)))
end InvariantsAndUniversality.MeasureGeometry
