module

public import Solution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
open MeasureTheory Set
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureExtensions

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Every measurable source event has a representative in the base pullback,
modulo the given lift. No pointwise simultaneous choice is asserted. -/
def EventTrace (p : Ω → X) (ρ : Measure Ω) : Prop :=
  ∀ C : Set Ω, MeasurableSet C → ∃ D : Set X, MeasurableSet D ∧ C =ᵐ[ρ] p ⁻¹' D

/-- The midpoint identity is written after clearing the denominator. -/
def MidpointExtremeLift (F : Set (Measure Ω)) (ρ : Measure Ω) : Prop :=
  ∀ σ ∈ F, ∀ τ ∈ F, σ + τ = ρ + ρ → σ = ρ ∧ τ = ρ

/-- Saturation at a fixed reference lift, not across different base marginals. -/
def SameMarginalACSaturatedAt (p : Ω → X) (F : Set (Measure Ω)) (ρ : Measure Ω) : Prop :=
  ∀ ⦃σ : Measure Ω⦄, σ ≪ ρ → σ.map p = ρ.map p → σ ∈ F

/-- Lift any submeasure of a pushforward back below the original measure.
Only finiteness and measurability are needed. -/
theorem exists_le_with_map_eq (p : Ω → X) (hp : Measurable p)
    (η : Measure Ω) [IsFiniteMeasure η] (γ : Measure X) (hγ : γ ≤ η.map p) :
    ∃ θ : Measure Ω, θ ≤ η ∧ θ.map p = γ := by
  let : IsFiniteMeasure γ := isFiniteMeasure_of_le (η.map p) hγ
  let g : X → ℝ≥0∞ := γ.rnDeriv (η.map p)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hcomp : (g ∘ p) ≤ᵐ[η] (1 : Ω → ℝ≥0∞) :=
    ae_of_ae_map hp.aemeasurable (Measure.rnDeriv_le_one_of_le hγ)
  refine ⟨η.withDensity (g ∘ p), ?_, ?_⟩
  · simpa only [withDensity_one] using withDensity_mono hcomp
  · have hmap : (η.withDensity (g ∘ p)).map p = (η.map p).withDensity g := by
      ext1 D hD
      rw [Measure.map_apply hp hD, withDensity_apply _ (hp hD),
        withDensity_apply _ hD, setLIntegral_map hD hg hp]
      rfl
    exact hmap.trans (Measure.withDensity_rnDeriv_eq _ _ hγ.absolutelyContinuous)

private theorem eventTrace_set_of_disjoint (p : Ω → X) (hp : Measurable p)
    (ρ : Measure Ω) {C : Set Ω}
    (h : Disjoint ((ρ.restrict C).map p) ((ρ.restrict Cᶜ).map p)) :
    ∃ D : Set X, MeasurableSet D ∧ C =ᵐ[ρ] p ⁻¹' D := by
  obtain ⟨S, hS, hleft, hright⟩ := Measure.mutuallySingular_iff_disjoint.mpr h
  refine ⟨Sᶜ, hS.compl, ae_eq_set.mpr ⟨?_, ?_⟩⟩
  · simpa only [Measure.map_apply hp hS, Measure.restrict_apply (hp hS),
      sdiff_eq, preimage_compl, compl_compl, inter_comm] using hleft
  · simpa only [Measure.map_apply hp hS.compl, Measure.restrict_apply (hp hS.compl),
      sdiff_eq] using hright

/-- If the base sees every event under ρ, equal pushforwards identify any two
measures absolutely continuous with respect to ρ. -/
theorem eq_of_eventTrace_of_ac_of_map_eq {p : Ω → X} (hp : Measurable p)
    {ρ σ τ : Measure Ω} (htrace : EventTrace p ρ) (hσ : σ ≪ ρ) (hτ : τ ≪ ρ)
    (hmap : σ.map p = τ.map p) : σ = τ := by
  ext1 C hC
  obtain ⟨D, hD, hCD⟩ := htrace C hC
  calc
    σ C = σ (p ⁻¹' D) := measure_congr (hσ.ae_le hCD)
    _ = σ.map p D := (Measure.map_apply hp hD).symm
    _ = τ.map p D := congrArg (fun m : Measure X => m D) hmap
    _ = τ (p ⁻¹' D) := Measure.map_apply hp hD
    _ = τ C := (measure_congr (hτ.ae_le hCD)).symm

/-- The extreme-law clause of the book's Concentration Lemma. It holds for an
arbitrary measurable base and extension, with no countable-generation assumption. -/
theorem midpointExtremeLift_iff_eventTrace (p : Ω → X) (hp : Measurable p)
    (F : Set (Measure Ω)) (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hMarg : ∀ ⦃σ : Measure Ω⦄, σ ∈ F → σ.map p = ρ.map p)
    (hSat : SameMarginalACSaturatedAt p F ρ) :
    MidpointExtremeLift F ρ ↔ EventTrace p ρ := by
  constructor
  · intro hext C hC
    let e := ρ.restrict C
    let f := ρ.restrict Cᶜ
    let γ := e.map p ⊓ f.map p
    by_cases hγ : γ = 0
    · exact eventTrace_set_of_disjoint p hp ρ (disjoint_iff.mpr hγ)
    · obtain ⟨a, hae, hpa⟩ := exists_le_with_map_eq p hp e γ inf_le_left
      obtain ⟨b, hbf, hpb⟩ := exists_le_with_map_eq p hp f γ inf_le_right
      have hab : a + b ≤ ρ := (add_le_add hae hbf).trans_eq
        (Measure.restrict_add_restrict_compl hC)
      let : IsFiniteMeasure (a + b) := isFiniteMeasure_of_le ρ hab
      let d := ρ - (a + b)
      have hd : d + a + b = ρ := by
        rw [add_assoc]
        exact Measure.sub_add_cancel_of_le hab
      let σ := d + a + a
      let τ := d + b + b
      have hσmap : σ.map p = ρ.map p := by
        rw [← hd]
        simp only [σ, Measure.map_add _ _ hp, hpa, hpb]
      have hτmap : τ.map p = ρ.map p := by
        rw [← hd]
        simp only [τ, Measure.map_add _ _ hp, hpa, hpb]
      have hac : a ≪ ρ := (hae.trans Measure.restrict_le_self).absolutelyContinuous
      have hbc : b ≪ ρ := (hbf.trans Measure.restrict_le_self).absolutelyContinuous
      have hdc : d ≪ ρ := Measure.sub_le.absolutelyContinuous
      have hm : σ + τ = ρ + ρ := calc
        _ = (d + a + b) + (d + a + b) := by dsimp [σ, τ]; ac_rfl
        _ = _ := congrArg₂ (· + ·) hd hd
      have hσeq := (hext σ (hSat ((hdc.add_left hac).add_left hac) hσmap)
        τ (hSat ((hdc.add_left hbc).add_left hbc) hτmap) hm).1
      have hbc0 : b C = 0 := by
        apply nonpos_iff_eq_zero.mp
        calc b C ≤ (ρ.restrict Cᶜ) C := hbf C
             _ = 0 := by rw [Measure.restrict_apply hC, inter_compl_self, measure_empty]
      have hac0 : a Cᶜ = 0 := by
        apply nonpos_iff_eq_zero.mp
        calc a Cᶜ ≤ (ρ.restrict C) Cᶜ := hae Cᶜ
             _ = 0 := by rw [Measure.restrict_apply hC.compl, compl_inter_self, measure_empty]
      have hc_eq := congrArg (fun m : Measure Ω => m C) (hσeq.trans hd.symm)
      simp only [σ, Measure.add_apply, hbc0, add_zero] at hc_eq
      let : IsFiniteMeasure (d + a) :=
        isFiniteMeasure_of_le ρ ((Measure.le_add_right le_rfl : d + a ≤ d + a + b).trans_eq hd)
      have hzero : a C = 0 :=
        (ENNReal.add_right_inj (measure_ne_top (d + a) C)).mp (by simpa only [Measure.add_apply, add_zero] using hc_eq)
      have hu : a univ = 0 := by
        rw [← measure_add_measure_compl hC, hzero, hac0, add_zero]
      have ha0 : a = 0 := by
        ext1 S _
        change a S = 0
        exact nonpos_iff_eq_zero.mp ((measure_mono (subset_univ S)).trans_eq hu)
      exact False.elim (hγ (hpa.symm.trans (by rw [ha0, Measure.map_zero])))
  · intro htrace σ hσ τ hτ hmid
    have hdbl : ρ + ρ ≪ ρ :=
      Measure.AbsolutelyContinuous.add_left (Measure.AbsolutelyContinuous.rfl) (Measure.AbsolutelyContinuous.rfl)
    have hσac : σ ≪ ρ := ((Measure.le_add_right le_rfl).trans_eq hmid).absolutelyContinuous.trans hdbl
    have hτac : τ ≪ ρ := ((Measure.le_add_left le_rfl).trans_eq hmid).absolutelyContinuous.trans hdbl
    exact ⟨eq_of_eventTrace_of_ac_of_map_eq hp htrace hσac Measure.AbsolutelyContinuous.rfl (hMarg hσ),
      eq_of_eventTrace_of_ac_of_map_eq hp htrace hτac Measure.AbsolutelyContinuous.rfl (hMarg hτ)⟩


/-- The ordinary affine definition, with two strictly positive weights
whose sum is one. These weights are automatically finite. -/
def AffineExtremeLift (F : Set (Measure Ω)) (ρ : Measure Ω) : Prop :=
  ∀ σ ∈ F, ∀ τ ∈ F, ∀ a b : ℝ≥0∞, a ≠ 0 → b ≠ 0 → a + b = 1 →
    a • σ + b • τ = ρ → σ = ρ ∧ τ = ρ

private theorem ac_of_positive_split {ρ σ τ : Measure Ω} {a b : ℝ≥0∞}
    (ha : a ≠ 0) (hb : b ≠ 0) (hsplit : a • σ + b • τ = ρ) :
    σ ≪ ρ ∧ τ ≪ ρ := by
  have hz (C : Set Ω) (hC : ρ C = 0) : σ C = 0 ∧ τ C = 0 := by
    have h := congrArg (fun m : Measure Ω => m C) hsplit
    simpa only [Measure.add_apply, Measure.smul_apply, hC, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ha, hb, false_or] using h
  exact ⟨fun _ hC => (hz _ hC).1, fun _ hC => (hz _ hC).2⟩

theorem affineExtremeLift_iff_eventTrace (p : Ω → X) (hp : Measurable p)
    (F : Set (Measure Ω)) (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hMarg : ∀ ⦃σ : Measure Ω⦄, σ ∈ F → σ.map p = ρ.map p)
    (hSat : SameMarginalACSaturatedAt p F ρ) :
    AffineExtremeLift F ρ ↔ EventTrace p ρ := by
  constructor
  · intro h
    apply (midpointExtremeLift_iff_eventTrace p hp F ρ hMarg hSat).mp
    intro σ hσ τ hτ hmid
    have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
    apply h σ hσ τ hτ _ _ hhalf hhalf ENNReal.inv_two_add_inv_two
    rw [← smul_add, hmid, smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  · intro h σ hσ τ hτ a b ha hb _ hsplit
    obtain ⟨hσac, hτac⟩ := ac_of_positive_split ha hb hsplit
    exact ⟨eq_of_eventTrace_of_ac_of_map_eq hp h hσac Measure.AbsolutelyContinuous.rfl (hMarg hσ),
      eq_of_eventTrace_of_ac_of_map_eq hp h hτac Measure.AbsolutelyContinuous.rfl (hMarg hτ)⟩

/-- Fixed-base lifts in a chosen positive ambient family. -/
def FixedMarginalLifts (p : Ω → X) (μ : Measure X) (H : Set (Measure Ω)) :
    Set (Measure Ω) := {σ | σ ∈ H ∧ σ.map p = μ}

/-- Book-shaped specialization. A band of finite signed measures supplies
the local positive AC closure of its positive part; no band construction is
imported into this lemma. -/
theorem fixedMarginalLifts_affineExtreme_iff_eventTrace (p : Ω → X) (hp : Measurable p)
    (μ : Measure X) (H : Set (Measure Ω)) (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hmap : ρ.map p = μ)
    (hAC : ∀ ⦃σ : Measure Ω⦄, IsFiniteMeasure σ → σ ≪ ρ → σ ∈ H) :
    AffineExtremeLift (FixedMarginalLifts p μ H) ρ ↔ EventTrace p ρ := by
  apply affineExtremeLift_iff_eventTrace p hp _ ρ
  · intro σ hσ
    exact hσ.2.trans hmap.symm
  · intro σ hσ hσmap
    have hmeasure : σ.map p univ = σ univ := by
      rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
    have hfinite : IsFiniteMeasure σ := ⟨by
      rw [← hmeasure, hσmap]
      exact measure_lt_top (ρ.map p) univ⟩
    exact ⟨hAC hfinite hσ, hσmap.trans hmap⟩


/-- The finite AC closure in the preceding theorem follows from the
positive portion of the defining closure properties of a band. -/
theorem mem_of_finite_ac_of_posBand
    (H : Set (Measure Ω)) {ρ σ : Measure Ω} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hσ : σ ≪ ρ)
    (hsolid : ∀ ⦃η θ : Measure Ω⦄, η ∈ H → θ ≤ η → θ ∈ H)
    (hscale : ∀ n : ℕ, (n : ℝ≥0∞) • ρ ∈ H)
    (hclose : ∀ m : ℕ → Measure Ω, Monotone m → (∀ n, m n ∈ H) →
      IsFiniteMeasure (⨆ n, m n) → (⨆ n, m n) ∈ H) :
    σ ∈ H := by
  let f := σ.rnDeriv ρ
  let g : ℕ → Ω → ℝ≥0∞ := fun n x => f x ⊓ n
  let m : ℕ → Measure Ω := fun n => ρ.withDensity (g n)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hwhole : ρ.withDensity f = σ := Measure.withDensity_rnDeriv_eq _ _ hσ
  have hg n : Measurable (g n) := hf.inf measurable_const
  have hmono : Monotone g := fun i j hij x => inf_le_inf_left _ (Nat.cast_le.mpr hij)
  have hmm : Monotone m := fun i j h => withDensity_mono (Filter.Eventually.of_forall (hmono h))
  have hmem n : m n ∈ H := by
    apply hsolid (hscale n)
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun _ => inf_le_right)
  have hpoint x : (⨆ n, g n x) = f x := by
    change (⨆ n : ℕ, f x ⊓ (n : ℝ≥0∞)) = f x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hsup : (⨆ n, m n) = σ := by
    apply le_antisymm
    · apply iSup_le
      intro n
      exact (withDensity_mono (Filter.Eventually.of_forall fun _ => inf_le_left)).trans_eq hwhole
    · refine Measure.le_iff.mpr fun C hC => ?_
      calc
        σ C = ∫⁻ x in C, f x ∂ρ := by rw [← hwhole, withDensity_apply _ hC]
        _ = ⨆ n, ∫⁻ x in C, g n x ∂ρ := by
          simpa only [hpoint] using (lintegral_iSup (μ := ρ.restrict C) hg hmono)
        _ = ⨆ n, m n C := by simp only [m, withDensity_apply _ hC]
        _ ≤ (⨆ n, m n) C := iSup_le (fun n => le_iSup m n C)
  rw [← hsup]
  exact hclose m hmm hmem (hsup.symm ▸ inferInstanceAs (IsFiniteMeasure σ))


/-- The book's positive band hypotheses, with the necessary order closure
spelled out only for increasing sequences with a finite supremum. -/
theorem fixedMarginalLifts_of_posBand_affineExtreme_iff_eventTrace
    (p : Ω → X) (hp : Measurable p) (μ : Measure X) (H : Set (Measure Ω))
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (hmap : ρ.map p = μ)
    (hsolid : ∀ ⦃η θ : Measure Ω⦄, η ∈ H → θ ≤ η → θ ∈ H)
    (hscale : ∀ n : ℕ, (n : ℝ≥0∞) • ρ ∈ H)
    (hclose : ∀ m : ℕ → Measure Ω, Monotone m → (∀ n, m n ∈ H) →
      IsFiniteMeasure (⨆ n, m n) → (⨆ n, m n) ∈ H) :
    AffineExtremeLift (FixedMarginalLifts p μ H) ρ ↔ EventTrace p ρ := by
  apply fixedMarginalLifts_affineExtreme_iff_eventTrace p hp μ H ρ hmap
  intro σ hfinite hσ
  exact mem_of_finite_ac_of_posBand H hσ hsolid hscale hclose

section

/-- The extreme-law clause of Edition VII's Concentration Lemma, for an
arbitrary measurable map, expressed using only Mathlib measure types. -/
theorem concentrationExtreme
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (p : Ω → X) (hp : Measurable p) (μ : Measure X) (H : Set (Measure Ω))
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (hmap : ρ.map p = μ)
    (hsolid : ∀ ⦃η θ : Measure Ω⦄, η ∈ H → θ ≤ η → θ ∈ H)
    (hscale : ∀ n : ℕ, (n : ℝ≥0∞) • ρ ∈ H)
    (hclose : ∀ m : ℕ → Measure Ω, Monotone m → (∀ n, m n ∈ H) →
      IsFiniteMeasure (⨆ n, m n) → (⨆ n, m n) ∈ H) :
    (∀ σ ∈ ({η | η ∈ H ∧ η.map p = μ} : Set (Measure Ω)),
      ∀ τ ∈ ({η | η ∈ H ∧ η.map p = μ} : Set (Measure Ω)),
        ∀ a b : ℝ≥0∞, a ≠ 0 → b ≠ 0 → a + b = 1 →
          a • σ + b • τ = ρ → σ = ρ ∧ τ = ρ) ↔
    (∀ C : Set Ω, MeasurableSet C →
      ∃ D : Set X, MeasurableSet D ∧ C =ᵐ[ρ] p ⁻¹' D) := by
  exact fixedMarginalLifts_of_posBand_affineExtreme_iff_eventTrace p hp μ H ρ hmap hsolid hscale hclose

#print axioms concentrationExtreme
#print axioms midpointExtremeLift_iff_eventTrace
#print axioms exists_le_with_map_eq

end
end InvariantsAndUniversality.MeasureExtensions

open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem markedCutChange_supported (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (hP : MarkedBasePasting P T p q)
    {A : Set B} (hA : MeasurableSet A) (i : CutPairs P (p ⁻¹' A)) :
    cutChanges P T (p ⁻¹' A) i (q ⁻¹' Aᶜ) = 0 := by
  have he : P i.l = (P i.l).restrict (p ⁻¹' A) + (P i.r).restrict (p ⁻¹' Aᶜ) :=
    (Measure.restrict_add_restrict_compl (hp hA)).symm.trans
      (congrArg (fun σ : Measure X => (P i.l).restrict (p ⁻¹' A) + σ) i.same)
  have ht := hP A hA i.l i.r i.l he
  have hh := congrArg (fun σ : Measure Ω => σ.restrict (q ⁻¹' Aᶜ)) ht
  rw [Measure.restrict_add,Measure.restrict_restrict (hq hA.compl),
    Measure.restrict_restrict (hq hA.compl), inter_self,
    ← preimage_inter,compl_inter_self,preimage_empty,Measure.restrict_empty,zero_add] at hh
  have hp' : (T i.l - T i.r).restrict (q ⁻¹' Aᶜ) = 0 := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict (hq hA.compl),hh,Measure.sub_eq_zero_of_le le_rfl]
  change (T i.l - T i.r) (q ⁻¹' Aᶜ) = _
  simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using
    congrArg (fun σ : Measure Ω => σ univ) hp'

theorem markedBranch_intrinsicCut_eq_physical (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (m : Measure B) (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hP : MarkedBasePasting P T p q)
    (hRead : CutMassReadout (measurablePullbackBase hp) P T)
    {A : Set B} (hA : MeasurableSet A) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC T ν) :
    recoveredBandProjection (cutChanges P T (p ⁻¹' A)) ν = ν.restrict (q ⁻¹' A) := by
  let G := cutChanges P T (p ⁻¹' A)
  let C := q ⁻¹' A
  have hC : MeasurableSet C := hq hA
  have hgen (i : CutPairs P (p ⁻¹' A)) : G i Cᶜ = 0 := markedCutChange_supported P T hp hq hP hA i
  have hzero {w : Measure Ω} (hw : CountablyGeneratedAC G w) : w Cᶜ = 0 := by
    obtain ⟨J,_,hAC⟩ := hw
    apply hAC
    rw [Measure.sum_apply _ hC.compl]
    simp only [hgen, tsum_zero]
  have htest (y : Y) : finiteBandPart G (T y) = (T y).restrict C := by
    let u := finiteBandPart G (T y)
    have hv : u Cᶜ = 0 := hzero (finiteBandPart_mem G (T y))
    have hue : u.restrict C = u := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hv)
    have hle : u ≤ (T y).restrict C := hue ▸
      (Measure.restrict_mono_measure (finiteBandPart_le G (T y)) C : u.restrict C ≤ _)
    have hb : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
    apply Measure.eq_of_le_of_measure_univ_eq hle
    rw [Measure.restrict_apply_univ]
    have ep := Measure.map_apply (μ := P y) hp hA
    have eq := Measure.map_apply (μ := T y) hq hA
    rw [hm y] at ep
    rw [hqm y] at eq
    exact (hRead _ hb y).trans (ep.symm.trans eq)
  have hνC : CountablyGeneratedAC G (ν.restrict C) := by
    have hk := hν.restrict_family hC
    apply hk.of_generators
    intro y
    rw [← htest y]
    exact finiteBandPart_mem G (T y)
  have hνN (i : CutPairs P (p ⁻¹' A)) : ν.restrict Cᶜ ⟂ₘ G i := by
    refine ⟨C,hC,?_,hgen i⟩
    rw [Measure.restrict_apply hC,inter_compl_self,measure_empty]
  rw [recoveredBandProjection_eq]
  exact finiteBandPart_eq_of_split G (Measure.restrict_add_restrict_compl hC) hνC hνN

theorem markedBranch_decoder_base (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (m : Measure B) [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) : (D ν).map p = ν.map q := by
  have hMass (y : Y) : T y univ = P y univ := by
    have he := congrArg (fun σ : Measure B => σ univ) ((hqm y).trans (hm y).symm)
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using he
  let hRead := cutMassReadout_of_branching_isometry hF T hT hMass
    (measurablePullbackBase_common_marginal hp m hm) hs
  ext A hA
  rw [Measure.map_apply hp hA,Measure.map_apply hq hA, hD.readout ν (hp hA)]
  have hb : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  have hcan : eventBandReadoutFamily (measurablePullbackBase hp) P T (p ⁻¹' A) =
      eventBandGenerators (measurablePullbackBase hp) P T (p ⁻¹' A) :=
    funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
  rw [hcan,recoveredBandProjection_eq,
    originalEventBand_eq_baseCut hF (complementaryCutSingular_of_isometry hF T hT) hT hRead hMass
      (eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm (hFull.acComplete hp)) hb,
    ← recoveredBandProjection_eq,markedBranch_intrinsicCut_eq_physical P T hp hq m hm hqm hP hRead hA ν hν,
    Measure.restrict_apply_univ]

#print axioms markedBranch_intrinsicCut_eq_physical
#print axioms markedBranch_decoder_base
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem markedBasePasting_restrict_branch (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (m : Measure B) (hm : ∀ y, (P y).map p = m) (_hqm : ∀ y, (T y).map q = m)
    (_hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (_hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {A : Set B} (hA : MeasurableSet A) (hTrace : UniformForcedTrace P p Aᶜ) (y₀ : Y) :
    MarkedBasePasting (fun y => (P y).restrict (p ⁻¹' A))
      (fun y => (T y).restrict (q ⁻¹' A)) p q := by
  intro C hC y z w hw
  let r := (P y₀).restrict (p ⁻¹' Aᶜ)
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  have hr (u : Y) : P u = P' u + r :=
    (Measure.restrict_add_restrict_compl (hp hA)).symm.trans
      (congrArg (fun σ : Measure X => P' u + σ)
        (forcedSourceRows_coincide P hp m hm hA.compl hTrace u y₀))
  have hf : P w = (P y).restrict (p ⁻¹' C) + (P z).restrict (p ⁻¹' Cᶜ) := calc
    _ = P' w + r := hr w
    _ = ((P' y).restrict (p ⁻¹' C) + (P' z).restrict (p ⁻¹' Cᶜ)) +
          (r.restrict (p ⁻¹' C) + r.restrict (p ⁻¹' Cᶜ)) := by
          have hpart : r.restrict (p ⁻¹' C) + r.restrict (p ⁻¹' Cᶜ) = r :=
            Measure.restrict_add_restrict_compl (hp hC)
          rw [hpart]
          exact congrArg (fun σ : Measure X => σ + r) hw
    _ = ((P' y).restrict (p ⁻¹' C) + r.restrict (p ⁻¹' C)) +
          ((P' z).restrict (p ⁻¹' Cᶜ) + r.restrict (p ⁻¹' Cᶜ)) := by ac_rfl
    _ = _ := by
      rw [← Measure.restrict_add,← Measure.restrict_add,← hr y,← hr z]
  have ht := congrArg (fun σ : Measure Ω => σ.restrict (q ⁻¹' A)) (hP C hC y z w hf)
  rw [Measure.restrict_add,
    Measure.restrict_comm (μ := T y) (t := q ⁻¹' C) (hq hA),
    Measure.restrict_comm (μ := T z) (t := q ⁻¹' Cᶜ) (hq hA)] at ht
  exact ht

theorem CountablyGeneratedAC.constant_ac {G : I → Measure X} {ν r : Measure X}
    (hg : ∀ i, G i = r) (hν : CountablyGeneratedAC G ν) : ν ≪ r := by
  obtain ⟨J,_,hac⟩ := hν
  exact hac.trans (Measure.absolutelyContinuous_sum_left (fun j : J => by rw [hg j.1]))

theorem Measure.restrict_compl_eq_zero_of_restrict_eq_self {ν : Measure X} {A : Set X}
    (hA : MeasurableSet A) (h : ν.restrict A = ν) :
    ν.restrict Aᶜ = 0 := by
  apply Measure.restrict_eq_zero.mpr
  have hz : (ν.restrict A) Aᶜ = 0 := by rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  rwa [h] at hz

theorem supported_restricts_stitch {μ ν : Measure X} {A : Set X} (hA : MeasurableSet A)
    (hμ : μ.restrict A = μ) (hν : ν.restrict Aᶜ = ν) :
    (μ + ν).restrict A = μ ∧ (μ + ν).restrict Aᶜ = ν := by
  have hm := Measure.restrict_compl_eq_zero_of_restrict_eq_self hA hμ
  have hn := Measure.restrict_compl_eq_zero_of_restrict_eq_self hA.compl hν
  rw [compl_compl] at hn
  exact ⟨by rw [Measure.restrict_add,hμ,hn,add_zero],by rw [Measure.restrict_add,hm,hν,zero_add]⟩

theorem measure_ac_restrict_support {μ ν : Measure X} {A : Set X}
    (ha : μ ≪ ν.restrict A) (hA : MeasurableSet A) : μ.restrict A = μ :=
  Measure.restrict_eq_self_of_ae_mem (ha.ae_le (ae_restrict_mem hA))

/-- A generated family of measures all carried by the same physical
patch gives that carrier for every generated measure. -/
theorem CountablyGeneratedAC.restrict_support {G : I → Measure X} {ν : Measure X}
    {A : Set X} (hA : MeasurableSet A) (hG : ∀ i, G i Aᶜ = 0)
    (hν : CountablyGeneratedAC G ν) : ν.restrict A = ν := by
  obtain ⟨J,_,hac⟩ := hν
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  apply hac
  change (Measure.sum (fun j : J => G j.1)) Aᶜ = 0
  rw [Measure.sum_apply _ hA.compl]
  simp only [hG,tsum_zero]

theorem generatedRestricted_support (P : Y → Measure X) {A : Set X} (hA : MeasurableSet A)
    {ν : Measure X} (hν : CountablyGeneratedAC (fun y => (P y).restrict A) ν) : ν.restrict A = ν := by
  apply hν.restrict_support hA
  intro y
  rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]

theorem generatedRestricted_to_whole (P : Y → Measure X) {A : Set X}
    {ν : Measure X} (hν : CountablyGeneratedAC (fun y => (P y).restrict A) ν) :
    CountablyGeneratedAC P ν :=
  hν.of_generators (fun y => (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self)

#print axioms markedBasePasting_restrict_branch
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem measures_same_mass_of_same_map {p : X → B} (hp : Measurable p)
    {μ ν : Measure X} (h : μ.map p = ν.map p) : μ univ = ν univ := by
  simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
    congrArg (fun σ : Measure B => σ univ) h

structure MarkedGlobalPositiveDecoderSpec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    (p : X → B) (q : Ω → B) (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X) : Prop where
  base : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D ν).map p = ν.map q
  mem : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → CountablyGeneratedAC P (D ν)
  row : ∀ y, D (T y) = P y
  add : ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν], D (μ + ν) = D μ + D ν
  smul : ∀ (c : ℝ≥0) (ν : Measure Ω) [IsFiniteMeasure ν], D (c • ν) = c • D ν

theorem MarkedGlobalPositiveDecoderSpec.mass
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) : D ν univ = ν univ := by
  simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
    preimage_univ] using congrArg (fun σ : Measure B => σ univ) (hD.base ν hν)

theorem MarkedGlobalPositiveDecoderSpec.finite
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) : IsFiniteMeasure (D ν) :=
  ⟨(hD.mass hp hq ν hν).trans_lt (measure_lt_top ν univ)⟩

theorem MarkedGlobalPositiveDecoderSpec.mono
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B}
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : D μ ≤ D ν := by
  have he := hD.add (ν - μ) μ
  exact ((Measure.le_add_left le_rfl).trans_eq he.symm).trans_eq
    (finiteDecoder_congr (D := D) _ _ (Measure.sub_add_cancel_of_le h))

noncomputable def markedStitchedDecode {q : Ω → B} (A : Set B)
    (D₁ : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X) (D₀ : Measure Ω → Measure X)
    (ν : Measure Ω) [IsFiniteMeasure ν] : Measure X :=
  D₁ (ν.restrict (q ⁻¹' A)) + D₀ (ν.restrict (q ⁻¹' Aᶜ))

noncomputable def markedStitchedExtension {p : X → B} (A : Set B)
    (E₁ E₀ : Measure X → Measure Ω) (ν : Measure X) : Measure Ω :=
  E₁ (ν.restrict (p ⁻¹' A)) + E₀ (ν.restrict (p ⁻¹' Aᶜ))

theorem markedStitchedDecode_spec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    {A : Set B} (hA : MeasurableSet A)
    {r : Measure X} {θ : Measure Ω} {D₀ : Measure Ω → Measure X} {I₀ : Measure X → Measure Ω}
    (h0 : MarkedForcedComponentSpec (p := p) (q := q) (m.restrict Aᶜ) r θ D₀ I₀)
    (hr : ∀ y, (P y).restrict (p ⁻¹' Aᶜ) = r) (hθ : ∀ y, (T y).restrict (q ⁻¹' Aᶜ) = θ)
    (y₀ : Y)
    {D₁ : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (h1 : OriginalEventDecoderSpec (measurablePullbackBase hp)
      (fun y => (P y).restrict (p ⁻¹' A)) (fun y => (T y).restrict (q ⁻¹' A)) D₁)
    (hb : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      CountablyGeneratedAC (fun y => (T y).restrict (q ⁻¹' A)) ν → (D₁ ν).map p = ν.map q) :
    MarkedGlobalPositiveDecoderSpec P T p q (markedStitchedDecode (q := q) A D₁ D₀) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ν _ hν
    have hAν := hν.restrict_family (hq hA)
    have hRν := CountablyGeneratedAC.constant_ac hθ (hν.restrict_family (hq hA.compl))
    rw [markedStitchedDecode, Measure.map_add _ _ hp, hb _ hAν, h0.decodeBase _ hRν,
      ← Measure.map_add _ _ hq]
    exact congrArg (fun σ : Measure Ω => σ.map q) (Measure.restrict_add_restrict_compl (hq hA))
  · intro ν _ hν
    have hAν := hν.restrict_family (hq hA)
    have hρ : CountablyGeneratedAC P r := (CountablyGeneratedAC.generator P y₀).trans_ac
      (Measure.absolutelyContinuous_of_le ((hr y₀).symm.trans_le Measure.restrict_le_self))
    exact (generatedRestricted_to_whole P (h1.sourceBand _ hAν)).add
      (hρ.trans_ac (h0.decodeAC _))
  · intro y
    change D₁ ((T y).restrict (q ⁻¹' A)) + D₀ ((T y).restrict (q ⁻¹' Aᶜ)) = _
    have hh : D₁ ((T y).restrict (q ⁻¹' A)) = (P y).restrict (p ⁻¹' A) := h1.recover y
    rw [hh,hθ y,h0.sourceRow,← hr y]
    exact Measure.restrict_add_restrict_compl (hp hA)
  · intro μ ν _ _
    change D₁ ((μ + ν).restrict (q ⁻¹' A)) + D₀ ((μ + ν).restrict (q ⁻¹' Aᶜ)) =
      (D₁ (μ.restrict (q ⁻¹' A)) + D₀ (μ.restrict (q ⁻¹' Aᶜ))) +
      (D₁ (ν.restrict (q ⁻¹' A)) + D₀ (ν.restrict (q ⁻¹' Aᶜ)))
    rw [finiteDecoder_congr (D := D₁) _ _ (Measure.restrict_add _ _ _),
      Measure.restrict_add,h1.add,h0.decodeAdd]
    ac_rfl
  · intro c ν _
    change D₁ ((c • ν).restrict (q ⁻¹' A)) + D₀ ((c • ν).restrict (q ⁻¹' Aᶜ)) =
      c • (D₁ (ν.restrict (q ⁻¹' A)) + D₀ (ν.restrict (q ⁻¹' Aᶜ)))
    rw [finiteDecoder_congr (D := D₁) _ _ (Measure.restrict_smul _ _ _),
      Measure.restrict_smul,h1.smul,h0.decodeSmul,smul_add]

#print axioms markedStitchedDecode_spec
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

structure MarkedGlobalNonlinearSpec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    (p : X → B) (q : Ω → B) (m : Measure B) (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X)
    (E : Measure X → Measure Ω) : Prop where
  finite : ∀ ν, InMeasureSolidHull P p m ν → IsFiniteMeasure (E ν)
  mem : ∀ ν, InMeasureSolidHull P p m ν → CountablyGeneratedAC T (E ν)
  base : ∀ ν, InMeasureSolidHull P p m ν → (E ν).map q = ν.map p
  recover : ∀ ν (hν : InMeasureSolidHull P p m ν), @D (E ν) (finite ν hν) = ν
  row : ∀ y, E (P y) = T y
  mono : ∀ {μ ν}, InMeasureSolidHull P p m ν → μ ≤ ν → E μ ≤ E ν
  inf : ∀ μ ν, InMeasureSolidHull P p m μ → InMeasureSolidHull P p m ν → E (μ ⊓ ν) = E μ ⊓ E ν
  sup : ∀ μ ν, InMeasureSolidHull P p m (μ ⊔ ν) → E (μ ⊔ ν) = E μ ⊔ E ν
  distance : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : InMeasureSolidHull P p m μ) (hν : InMeasureSolidHull P p m ν),
    letI := finite μ hμ
    letI := finite ν hν
    ((E μ).toSignedMeasure - (E ν).toSignedMeasure).totalVariation univ =
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ

theorem markedStitchedExtension_spec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B) [IsFiniteMeasure m]
    {A : Set B} (hA : MeasurableSet A)
    {r : Measure X} {θ : Measure Ω} {D₀ : Measure Ω → Measure X} {I₀ : Measure X → Measure Ω}
    (h0 : MarkedForcedComponentSpec (p := p) (q := q) (m.restrict Aᶜ) r θ D₀ I₀)
    (hr : ∀ y, (P y).restrict (p ⁻¹' Aᶜ) = r) (hθ : ∀ y, (T y).restrict (q ⁻¹' Aᶜ) = θ)
    (y₀ : Y)
    {D₁ : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    {S₁ : signedGeneratedBand (fun y => (T y).restrict (q ⁻¹' A)) →ₗ[ℝ]
      signedGeneratedBand (fun y => (P y).restrict (p ⁻¹' A))}
    {E₁ : Measure X → Measure Ω}
    (hE₁ : NonlinearMeasureSolidExtensionSpec (fun y => (P y).restrict (p ⁻¹' A)) p hp (m.restrict A)
      (fun y => (T y).restrict (q ⁻¹' A)) D₁ S₁ E₁)
    (_hb : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      CountablyGeneratedAC (fun y => (T y).restrict (q ⁻¹' A)) ν → (D₁ ν).map p = ν.map q)
    (hD : MarkedGlobalPositiveDecoderSpec P T p q (markedStitchedDecode (q := q) A D₁ D₀)) :
    MarkedGlobalNonlinearSpec P T p q m (markedStitchedDecode (q := q) A D₁ D₀)
      (markedStitchedExtension (p := p) A E₁ I₀) := by
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let D (ν : Measure Ω) [IsFiniteMeasure ν] := markedStitchedDecode (q := q) A D₁ D₀ ν
  let E := markedStitchedExtension (p := p) A E₁ I₀
  have hνA (ν : Measure X) (hν : InMeasureSolidHull P p m ν) :
      InMeasureSolidHull P' p (m.restrict A) (ν.restrict (p ⁻¹' A)) := by
    refine ⟨hν.1.restrict_family (hp hA),?_⟩
    rw [←Measure.restrict_map hp hA]
    exact Measure.restrict_mono_measure hν.2 A
  have hνR (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : ν.restrict (p ⁻¹' Aᶜ) ≪ r :=
    CountablyGeneratedAC.constant_ac hr (hν.1.restrict_family (hp hA.compl))
  have hθSup : θ.restrict (q ⁻¹' Aᶜ) = θ := by
    rw [← hθ y₀,Measure.restrict_restrict (hq hA.compl),inter_self]
  have hImage (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : CountablyGeneratedAC T (E ν) := by
    have hθG := (CountablyGeneratedAC.generator T y₀).mono
      ((hθ y₀).symm.trans_le Measure.restrict_le_self)
    exact (generatedRestricted_to_whole T (hE₁.image _ (hνA ν hν))).add
      (hθG.trans_ac (h0.sectionAC _))
  have hFin (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : IsFiniteMeasure (E ν) := by
    let := measure_solidHull_finite hp hν.2
    let := hE₁.finite _ (hνA ν hν)
    let := h0.sectionFinite _ (hνR ν hν)
    exact inferInstanceAs (IsFiniteMeasure (E₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ))))
  have hParts (ν : Measure X) (hν : InMeasureSolidHull P p m ν) :
      (E ν).restrict (q ⁻¹' A) = E₁ (ν.restrict (p ⁻¹' A)) ∧
      (E ν).restrict (q ⁻¹' Aᶜ) = I₀ (ν.restrict (p ⁻¹' Aᶜ)) := by
    have hleft := generatedRestricted_support T (hq hA) (hE₁.image _ (hνA ν hν))
    have hRightAC : I₀ (ν.restrict (p ⁻¹' Aᶜ)) ≪ θ.restrict (q ⁻¹' Aᶜ) := hθSup.symm ▸ h0.sectionAC _
    have hright := measure_ac_restrict_support hRightAC (hq hA.compl)
    exact supported_restricts_stitch (hq hA) hleft hright
  have hRec (ν : Measure X) (hν : InMeasureSolidHull P p m ν) :
      letI := hFin ν hν
      D (E ν) = ν := by
    let := measure_solidHull_finite hp hν.2
    let := hFin ν hν
    let := hE₁.finite _ (hνA ν hν)
    have hs := hParts ν hν
    unfold D markedStitchedDecode
    rw [finiteDecoder_congr (D := D₁) _ _ hs.1, hs.2,
      hE₁.recover _ (hνA ν hν), h0.recover _ (hνR ν hν)]
    exact Measure.restrict_add_restrict_compl (hp hA)
  have hBase (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : (E ν).map q = ν.map p := by
    let := hFin ν hν
    exact (hD.base _ (hImage ν hν)).symm.trans (congrArg (Measure.map p) (hRec ν hν))
  have hMass (ν : Measure X) (hν : InMeasureSolidHull P p m ν) : E ν univ = ν univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using congrArg (fun σ : Measure B => σ univ) (hBase ν hν)
  have mono₀ {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : I₀ μ ≤ I₀ ν := by
    have he := h0.sectionAdd (ν-μ) μ
    rw [Measure.sub_add_cancel_of_le h] at he
    exact (Measure.le_add_left le_rfl).trans_eq he.symm
  have hMono {μ ν : Measure X} (hν : InMeasureSolidHull P p m ν) (h : μ ≤ ν) : E μ ≤ E ν := by
    let := measure_solidHull_finite hp hν.2
    let := isFiniteMeasure_of_le ν h
    have hμ := hν.downward hp h
    have he := hE₁.inf _ _ (hνA μ hμ) (hνA ν hν)
    rw [inf_eq_left.mpr (Measure.restrict_mono_measure h (p ⁻¹' A))] at he
    exact add_le_add (he.trans_le inf_le_right) (mono₀ (Measure.restrict_mono_measure h _))
  have hInf (μ ν : Measure X) (hμ : InMeasureSolidHull P p m μ) (hν : InMeasureSolidHull P p m ν) :
      E (μ ⊓ ν) = E μ ⊓ E ν := by
    let := hFin μ hμ
    let := hFin ν hν
    have hw := hμ.downward hp (inf_le_left : μ ⊓ ν ≤ μ)
    let := hFin _ hw
    let w := E μ ⊓ E ν
    have hwn : CountablyGeneratedAC T w := (hImage μ hμ).mono inf_le_left
    have hld : D w ≤ μ := (hD.mono (inf_le_left : w ≤ E μ)).trans_eq (hRec μ hμ)
    have hrd : D w ≤ ν := (hD.mono (inf_le_right : w ≤ E ν)).trans_eq (hRec ν hν)
    have hl : E (μ ⊓ ν) ≤ w := le_inf (hMono hμ inf_le_left) (hMono hν inf_le_right)
    apply Measure.eq_of_le_of_measure_univ_eq hl
    exact le_antisymm (hl _) ((hD.mass hp hq w hwn).symm.trans_le
      (((le_inf hld hrd) univ).trans_eq (hMass _ hw).symm))
  refine ⟨hFin,hImage,hBase,hRec,?_,@hMono,hInf,?_,?_⟩
  · intro y
    change E₁ ((P y).restrict (p ⁻¹' A)) + I₀ ((P y).restrict (p ⁻¹' Aᶜ)) = _
    have he : E₁ ((P y).restrict (p ⁻¹' A)) = (T y).restrict (q ⁻¹' A) := hE₁.row y
    rw [he,hr y,h0.hostRow,← hθ y]
    exact Measure.restrict_add_restrict_compl (hq hA)
  · intro μ ν hJ
    have hμ := hJ.downward hp (le_sup_left : μ ≤ μ ⊔ ν)
    have hν := hJ.downward hp (le_sup_right : ν ≤ μ ⊔ ν)
    have hμν := hμ.downward hp (inf_le_left : μ ⊓ ν ≤ μ)
    let := measure_solidHull_finite hp hμ.2
    let := measure_solidHull_finite hp hν.2
    let := hFin μ hμ
    let := hFin ν hν
    let := hFin _ hJ
    have hle : E μ ⊔ E ν ≤ E (μ ⊔ ν) := sup_le (hMono hJ le_sup_left) (hMono hJ le_sup_right)
    let := isFiniteMeasure_of_le (E (μ ⊔ ν)) hle
    apply Eq.symm
    apply Measure.eq_of_le_of_measure_univ_eq hle
    have hHost := congrArg (fun σ : Measure Ω => σ univ) (finite_measure_join_add_meet (E μ) (E ν))
    have hSrc := congrArg (fun σ : Measure X => σ univ) (finite_measure_join_add_meet μ ν)
    simp only [Measure.add_apply] at hHost hSrc
    rw [← hInf μ ν hμ hν,hMass μ hμ,hMass ν hν,hMass _ hμν] at hHost
    rw [← hMass _ hJ] at hSrc
    exact (ENNReal.add_left_inj (measure_ne_top (μ ⊓ ν) univ)).mp (hHost.trans hSrc.symm)
  · intro μ ν _ _ hμ hν
    let := hFin μ hμ
    let := hFin ν hν
    have hμν := hμ.downward hp (inf_le_left : μ ⊓ ν ≤ μ)
    have hHost := finite_signed_diff_TV_add_meet (E μ) (E ν)
    rw [← hInf μ ν hμ hν,hMass μ hμ,hMass ν hν,hMass _ hμν] at hHost
    exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (μ ⊓ ν) univ,measure_ne_top (μ ⊓ ν) univ⟩)).mp
      (hHost.trans (finite_signed_diff_TV_add_meet μ ν).symm)

#print axioms markedStitchedExtension_spec
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

noncomputable def MarkedGlobalPositiveDecoderSpec.toPositiveArrow
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) : PositiveBandArrow T P :=
  ⟨D,hD.finite hp hq,hD.mem,hD.add,hD.smul⟩

structure MarkedGlobalSignedDecodeSpec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X} {E : Measure X → Measure Ω}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P) : Prop where
  positive : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν),
    (SD ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem _ _ hν⟩).1 =
      @Measure.toSignedMeasure _ _ (D ν) (hD.finite hp hq ν hν)
  contractive : ∀ s, (SD s).1.totalVariation univ ≤ s.1.totalVariation univ
  solidDifference : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : InMeasureSolidHull P p m μ) (hν : InMeasureSolidHull P p m ν),
    letI := hE.finite μ hμ
    letI := hE.finite ν hν
    (SD ⟨(E μ).toSignedMeasure - (E ν).toSignedMeasure,
      signed_diff_mem T _ _ (hE.mem μ hμ) (hE.mem ν hν)⟩).1 =
      μ.toSignedMeasure - ν.toSignedMeasure

theorem markedGlobalDecoder_signed
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X} {E : Measure X → Measure Ω}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) (hE : MarkedGlobalNonlinearSpec P T p q m D E) :
    ∃ SD, MarkedGlobalSignedDecodeSpec P T hp hq m hD hE SD := by
  let B := hD.toPositiveArrow hp hq
  refine ⟨B.toSignedLinear, ⟨?_,?_,?_⟩⟩
  · intro ν _ hν
    exact B.signedVal_positive ν hν
  · exact B.signedVal_totalVariation_le (fun ν _ hν => (hD.mass hp hq ν hν).le)
  · intro μ ν _ _ hμ hν
    let : IsFiniteMeasure (E μ) := hE.finite μ hμ
    let : IsFiniteMeasure (E ν) := hE.finite ν hν
    let : IsFiniteMeasure (B.map (E μ)) := hD.finite hp hq _ (hE.mem μ hμ)
    let : IsFiniteMeasure (B.map (E ν)) := hD.finite hp hq _ (hE.mem ν hν)
    let s : signedGeneratedBand T := ⟨(E μ).toSignedMeasure,signed_toSignedMeasure_mem _ _ (hE.mem μ hμ)⟩
    let t : signedGeneratedBand T := ⟨(E ν).toSignedMeasure,signed_toSignedMeasure_mem _ _ (hE.mem ν hν)⟩
    change (B.toSignedLinear (s - t)).1 = _
    exact (congrArg (fun w : signedGeneratedBand P => w.1) (map_sub B.toSignedLinear s t)).trans
      (congrArg₂ (· - ·)
        ((B.signedVal_positive _ (hE.mem μ hμ)).trans (finite_signed_conversion_congr (hE.recover μ hμ)))
        ((B.signedVal_positive _ (hE.mem ν hν)).trans (finite_signed_conversion_congr (hE.recover ν hν))))

/-- Assemble the actual marked decoder and the nonlinear solid-hull
extension, with the signed decoder acting on that same extension. -/
theorem original_marked_global_nonlinear_stitch (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] [Nonempty Y]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) (y₀ : Y) :
    ∃ (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X)
      (E : Measure X → Measure Ω)
      (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
      (hE : MarkedGlobalNonlinearSpec P T p q m D E)
      (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P),
      MarkedGlobalSignedDecodeSpec P T hp hq m hD hE SD := by
  obtain ⟨J,_,hA,_,hTrace,⟨ρ,η,hρ,hη,hs⟩,_,hconst,h0,D₁,S₁,E₁,h1,hE₁⟩ :=
    original_marked_rank_split_and_forced_extension P T hp hq m hm hqm hFull hF hP hT y₀
  let A := ⋃ j : J, availabilityCross P p m j.1
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let r := (P y₀).restrict (p ⁻¹' Aᶜ)
  let θ := (T y₀).restrict (q ⁻¹' Aᶜ)
  let D₀ := recodeByBase q p (m.restrict Aᶜ) r
  let I₀ := recodeByBase p q (m.restrict Aᶜ) θ
  let : ∀ y, IsFiniteMeasure (P' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((P _).restrict _))
  let : ∀ y, IsFiniteMeasure (T' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((T _).restrict _))
  have hpm (y : Y) : (P' y).map p = m.restrict A := by
    change ((P y).restrict (p ⁻¹' A)).map p = _
    rw [←Measure.restrict_map hp hA,hm y]
  have htm (y : Y) : (T' y).map q = m.restrict A := by
    change ((T y).restrict (q ⁻¹' A)).map q = _
    rw [←Measure.restrict_map hq hA,hqm y]
  have hFull' := generatedComplete_restrictBase P hp m hm hFull hA
  have hF' := generatedComplete_implies_paste P' hp (m.restrict A) hpm hFull'
  have hP' := markedBasePasting_restrict_branch P T hp hq m hm hqm hF hP hT hA hTrace y₀
  have hSing := singularRowsOnBranch_restrictBase P hp m hA hFull' hρ hη hs
  have hIso := markedBranch_isometry_of_forced P T hp hq m hm hqm hF hP hT hA hTrace
  have hb (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T' ν) : (D₁ ν).map p = ν.map q :=
    markedBranch_decoder_base P' T' hp hq (m.restrict A) hpm htm hFull' hF' hP' hSing hIso h1 ν hν
  let D (ν : Measure Ω) [IsFiniteMeasure ν] := markedStitchedDecode (q := q) A D₁ D₀ ν
  let E := markedStitchedExtension (p := p) A E₁ I₀
  have hD : MarkedGlobalPositiveDecoderSpec P T p q D :=
    markedStitchedDecode_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ h1 hb
  have hE : MarkedGlobalNonlinearSpec P T p q m D E :=
    markedStitchedExtension_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ hE₁ hb hD
  obtain ⟨SD,hSD⟩ := markedGlobalDecoder_signed hp hq m hD hE
  exact ⟨D,E,hD,hE,SD,hSD⟩

#print axioms original_marked_global_nonlinear_stitch
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- Phase 11's assembly, now for the already chosen exact event decoder. -/
theorem original_positive_section_given_decoder (P : Y → Measure X)
    [∀ y, IsFiniteMeasure (P y)] {p : X → B} (hp : Measurable p) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hFill : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    (S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ))
    (hn₀ : ∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)))
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D) :
    ∃ F : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω,
      OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D F := by
  obtain ⟨S,hS₀,_,hS,hspan⟩ := maximalDisjointPartialRows_spanning P
    (sourcePartial_exists_AC P hp m hm hFill) S₀ hn₀ hs₀
  let b := measurablePullbackBase hp
  let θ (s : S) := recoveredBandProjection (cutChanges P T s.1.patch) (T s.1.row)
  let : ∀ s, IsFiniteMeasure (θ s) := fun _ => inferInstanceAs (IsFiniteMeasure (recoveredBandProjection _ _))
  have hθ (s : S) : CountablyGeneratedAC T (θ s) :=
    (CountablyGeneratedAC.generator T s.1.row).mono (sSup_le (fun _ h => h.1))
  have he (s : S) : D (θ s) = sourcePartial b P s.1 := by
    let hc := complementaryCutSingular_of_isometry hF T hT
    let hRead := cutMassReadout_of_branching_isometry hF T hT hMass
      (measurablePullbackBase_common_marginal hp m hm) hs
    let hW := eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFill
    have hc' : MeasurableSet s.1.patch := b.below _ s.1.measurablePatch
    have hcan : eventBandReadoutFamily b P T s.1.patch = eventBandGenerators b P T s.1.patch :=
      funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
    have hm' : recoveredBandProjection (eventBandReadoutFamily b P T s.1.patch) (T s.1.row) = θ s := by
      dsimp only [θ]
      rw [hcan, recoveredBandProjection_eq, recoveredBandProjection_eq]
      exact originalEventBand_eq_baseCut hF hc hT hRead hMass hW s.1.measurablePatch _
    exact (finiteDecoder_congr (D := D) _ _ hm').symm.trans
      ((hD.restrict (T s.1.row) hc').trans
        (congrArg (fun q : Measure X => q.restrict s.1.patch) (hD.recover s.1.row)))
  have hrows : decodedPrincipalRows hD θ = fun s : S => sourcePartial b P s.1 := funext he
  have hd : Pairwise (Function.onFun Measure.MutuallySingular (decodedPrincipalRows hD θ)) := by
    rw [hrows]
    intro i j hij
    exact hS i.2 j.2 (fun e => hij (Subtype.ext e))
  have hcover (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
      CountablyGeneratedAC (decodedPrincipalRows hD θ) ν := by
    rw [hrows]
    exact hspan ν hν
  let F (ν : Measure X) [IsFiniteMeasure ν] := disjointRNSection hD θ ν
  refine ⟨F,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro ν _ hν
    exact disjointRNSection_finite hD θ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_mass hD θ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_mem_image hD θ hθ hd ν (hcover ν hν)
  · intro ν _ hν
    exact disjointRNSection_recovers hD θ hd ν (hcover ν hν)
  · intro μ ν _ _
    exact disjointRNSection_add hD θ μ ν
  · intro c μ _
    exact disjointRNSection_smul hD θ c μ
  · intro μ ν _ _ hμ hν
    exact disjointRNSection_inf hD θ hθ hd (hcover μ hμ) (hcover ν hν)
  · intro r hr C hC
    let i : S := ⟨r,hS₀ hr⟩
    let : IsFiniteMeasure (D (θ i)) := originalDecoder_isFiniteMeasure hD (θ i)
    have hCongr (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] (e : α = β) : F α = F β := by
      subst β
      rfl
    exact (hCongr _ _ (congrArg (fun σ : Measure X => σ.restrict C) (he i).symm)).trans
      (disjointRNSection_row_indicator hD θ hd i hC)

#print axioms original_positive_section_given_decoder
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

structure MarkedGlobalLinearSectionSpec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] (p : X → B) (q : Ω → B)
    (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X)
    (I : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω) : Prop where
  finite : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → IsFiniteMeasure (I ν)
  base : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → (I ν).map q = ν.map p
  image : ∀ (ν : Measure X) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → CountablyGeneratedAC T (I ν)
  recover : ∀ (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν),
    @D (I ν) (finite ν hν) = ν
  add : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], I (μ + ν) = I μ + I ν
  smul : ∀ (c : ℝ≥0) (ν : Measure X) [IsFiniteMeasure ν], I (c • ν) = c • I ν

noncomputable def markedStitchedLinearSection {p : X → B} (A : Set B)
    (I₁ : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω) (I₀ : Measure X → Measure Ω)
    (ν : Measure X) [IsFiniteMeasure ν] : Measure Ω :=
  I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ))

theorem markedStitchedLinearSection_spec (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    {A : Set B} (hA : MeasurableSet A)
    {r : Measure X} {θ : Measure Ω} {D₀ : Measure Ω → Measure X} {I₀ : Measure X → Measure Ω}
    (h0 : MarkedForcedComponentSpec (p := p) (q := q) (m.restrict Aᶜ) r θ D₀ I₀)
    (hr : ∀ y, (P y).restrict (p ⁻¹' Aᶜ) = r) (hθ : ∀ y, (T y).restrict (q ⁻¹' Aᶜ) = θ)
    (y₀ : Y)
    {D₁ : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
    {I₁ : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω}
    {S₀ : Set (SupportedPartialRow (measurablePullbackBase hp)
      (fun y => (P y).restrict (p ⁻¹' A)) univ)}
    (h1 : OriginalPositiveSectionSpec (measurablePullbackBase hp)
      (fun y => (P y).restrict (p ⁻¹' A)) (fun y => (T y).restrict (q ⁻¹' A)) S₀ D₁ I₁)
    (hb : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      CountablyGeneratedAC (fun y => (T y).restrict (q ⁻¹' A)) ν → (D₁ ν).map p = ν.map q) :
    MarkedGlobalLinearSectionSpec P T p q (markedStitchedDecode (q := q) A D₁ D₀)
      (markedStitchedLinearSection (p := p) A I₁ I₀) := by
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let D (ν : Measure Ω) [IsFiniteMeasure ν] := markedStitchedDecode (q := q) A D₁ D₀ ν
  let I (ν : Measure X) [IsFiniteMeasure ν] := markedStitchedLinearSection (p := p) A I₁ I₀ ν
  have hAν (ν : Measure X) (hν : CountablyGeneratedAC P ν) : CountablyGeneratedAC P' (ν.restrict (p ⁻¹' A)) :=
    hν.restrict_family (hp hA)
  have hRν (ν : Measure X) (hν : CountablyGeneratedAC P ν) : ν.restrict (p ⁻¹' Aᶜ) ≪ r :=
    CountablyGeneratedAC.constant_ac hr (hν.restrict_family (hp hA.compl))
  have hfin (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) : IsFiniteMeasure (I ν) := by
    let := h1.finite _ (hAν ν hν)
    let := h0.sectionFinite _ (hRν ν hν)
    exact inferInstanceAs (IsFiniteMeasure (I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ))))
  refine ⟨hfin,?_,?_,?_,?_,?_⟩
  · intro ν _ hν
    let := h1.finite _ (hAν ν hν)
    have hB : (I₁ (ν.restrict (p ⁻¹' A))).map q = (ν.restrict (p ⁻¹' A)).map p :=
      (hb _ (h1.image _ (hAν ν hν))).symm.trans
        (congrArg (Measure.map p) (h1.recover _ (hAν ν hν)))
    change (I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ))).map q = _
    rw [Measure.map_add _ _ hq,hB,h0.sectionBase _ (hRν ν hν),← Measure.map_add _ _ hp]
    exact congrArg (Measure.map p) (Measure.restrict_add_restrict_compl (hp hA))
  · intro ν _ hν
    have hθG := (CountablyGeneratedAC.generator T y₀).mono
      ((hθ y₀).symm.trans_le Measure.restrict_le_self)
    exact (generatedRestricted_to_whole T (h1.image _ (hAν ν hν))).add (hθG.trans_ac (h0.sectionAC _))
  · intro ν _ hν
    let : IsFiniteMeasure (I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ))) := hfin ν hν
    let := h1.finite _ (hAν ν hν)
    have hLeft := generatedRestricted_support T (hq hA) (h1.image _ (hAν ν hν))
    have hθs : θ.restrict (q ⁻¹' Aᶜ) = θ := by
      rw [←hθ y₀,Measure.restrict_restrict (hq hA.compl),inter_self]
    have hrac : I₀ (ν.restrict (p ⁻¹' Aᶜ)) ≪ θ.restrict (q ⁻¹' Aᶜ) := hθs.symm ▸ h0.sectionAC _
    have hRight := measure_ac_restrict_support hrac (hq hA.compl)
    have hs := supported_restricts_stitch (hq hA) hLeft hRight
    unfold markedStitchedDecode markedStitchedLinearSection
    rw [← preimage_compl] at hs
    rw [finiteDecoder_congr (D := D₁) _ _ hs.1,hs.2,h1.recover _ (hAν ν hν),h0.recover _ (hRν ν hν)]
    exact Measure.restrict_add_restrict_compl (hp hA)
  · intro μ ν _ _
    change I₁ ((μ + ν).restrict (p ⁻¹' A)) + I₀ ((μ + ν).restrict (p ⁻¹' Aᶜ)) =
      (I₁ (μ.restrict (p ⁻¹' A)) + I₀ (μ.restrict (p ⁻¹' Aᶜ))) +
      (I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ)))
    rw [finiteDecoder_congr (D := I₁) _ _ (Measure.restrict_add _ _ _), Measure.restrict_add,h1.add,h0.sectionAdd]
    ac_rfl
  · intro c ν _
    change I₁ ((c • ν).restrict (p ⁻¹' A)) + I₀ ((c • ν).restrict (p ⁻¹' Aᶜ)) =
      c • (I₁ (ν.restrict (p ⁻¹' A)) + I₀ (ν.restrict (p ⁻¹' Aᶜ)))
    rw [finiteDecoder_congr (D := I₁) _ _ (Measure.restrict_smul _ _ _),
      Measure.restrict_smul,h1.smul,h0.sectionSmul,smul_add]

#print axioms markedStitchedLinearSection_spec
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {q : Ω → B}
variable {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X}
variable {I : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω}
set_option maxHeartbeats 600000

theorem MarkedGlobalLinearSectionSpec.mass (hp : Measurable p) (hq : Measurable q)
    (hI : MarkedGlobalLinearSectionSpec P T p q D I)
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) : I ν univ = ν univ := by
  simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
    preimage_univ] using congrArg (fun σ : Measure B => σ univ) (hI.base ν hν)

theorem MarkedGlobalLinearSectionSpec.mono (hI : MarkedGlobalLinearSectionSpec P T p q D I)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : I μ ≤ I ν := by
  have he := hI.add (ν - μ) μ
  exact ((Measure.le_add_left le_rfl).trans_eq he.symm).trans_eq
    (finiteDecoder_congr (D := I) _ _ (Measure.sub_add_cancel_of_le h))

theorem MarkedGlobalLinearSectionSpec.inf (hp : Measurable p) (hq : Measurable q)
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) (hI : MarkedGlobalLinearSectionSpec P T p q D I)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC P μ) (hν : CountablyGeneratedAC P ν) :
    I (μ ⊓ ν) = I μ ⊓ I ν := by
  let := hI.finite μ hμ
  let := hI.finite ν hν
  have hμν := hμ.mono (inf_le_left : μ ⊓ ν ≤ μ)
  let := hI.finite _ hμν
  let w := I μ ⊓ I ν
  have hw := (hI.image μ hμ).mono (inf_le_left : w ≤ I μ)
  have hl : I (μ ⊓ ν) ≤ w := le_inf (hI.mono inf_le_left) (hI.mono inf_le_right)
  have hdl : D w ≤ μ := (hD.mono (inf_le_left : w ≤ I μ)).trans_eq (hI.recover μ hμ)
  have hdr : D w ≤ ν := (hD.mono (inf_le_right : w ≤ I ν)).trans_eq (hI.recover ν hν)
  apply Measure.eq_of_le_of_measure_univ_eq hl
  exact le_antisymm (hl _) ((hD.mass hp hq w hw).symm.trans_le
    (((le_inf hdl hdr) univ).trans_eq (hI.mass hp hq _ hμν).symm))

noncomputable def MarkedGlobalLinearSectionSpec.toPositiveArrow
    (hI : MarkedGlobalLinearSectionSpec P T p q D I) : PositiveBandArrow P T :=
  ⟨I,hI.finite,hI.image,hI.add,hI.smul⟩

structure MarkedGlobalSignedSectionSpec
    (hp : Measurable p) (hq : Measurable q)
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) (hI : MarkedGlobalLinearSectionSpec P T p q D I)
    (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T) : Prop where
  positive : ∀ (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν),
    (SI ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem _ _ hν⟩).1 =
      @Measure.toSignedMeasure _ _ (I ν) (hI.finite ν hν)
  recover : ∀ s, (hD.toPositiveArrow hp hq).toSignedLinear (SI s) = s
  sectionJordan : ∀ s,
    (SI s).1.toJordanDecomposition.posPart = I s.1.toJordanDecomposition.posPart ∧
    (SI s).1.toJordanDecomposition.negPart = I s.1.toJordanDecomposition.negPart
  variation : ∀ s t, ((SI s).1 - (SI t).1).totalVariation univ = (s.1 - t.1).totalVariation univ

theorem markedGlobalSignedSection_of_positive (hp : Measurable p) (hq : Measurable q)
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D) (hI : MarkedGlobalLinearSectionSpec P T p q D I) :
    ∃ SI, MarkedGlobalSignedSectionSpec hp hq hD hI SI := by
  let A := hI.toPositiveArrow
  let B := hD.toPositiveArrow hp hq
  have hd (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : CountablyGeneratedAC P μ) (hν : CountablyGeneratedAC P ν) (hmn : μ ⟂ₘ ν) :
      A.map μ ⟂ₘ A.map ν := by
    have h0 : μ ⊓ ν = 0 := (Measure.mutuallySingular_iff_disjoint.mp hmn).eq_bot
    apply Measure.mutuallySingular_iff_disjoint.mpr
    apply disjoint_iff.mpr
    change I μ ⊓ I ν = 0
    exact (hI.inf hp hq hD μ ν hμ hν).symm.trans
      ((finiteDecoder_congr (D := I) _ _ h0).trans A.zero)
  exact ⟨A.toSignedLinear,
    ⟨A.signedVal_positive,A.signedVal_recover B hI.recover,A.signedVal_Jordan hd,
      A.toSignedLinear_distance hd (hI.mass hp hq)⟩⟩

#print axioms markedGlobalSignedSection_of_positive
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω Y B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- The stitched marked signed decoder, signed linear section and
nonlinear solid-hull extension all use the same positive decoder. -/
theorem original_marked_global_decoder_section_stitch (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] [Nonempty Y]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) (y₀ : Y) :
    ∃ (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X)
      (I : (ν : Measure X) → [IsFiniteMeasure ν] → Measure Ω)
      (E : Measure X → Measure Ω)
      (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
      (hI : MarkedGlobalLinearSectionSpec P T p q D I)
      (hE : MarkedGlobalNonlinearSpec P T p q m D E)
      (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
      MarkedGlobalSignedDecodeSpec P T hp hq m hD hE (hD.toPositiveArrow hp hq).toSignedLinear ∧
      MarkedGlobalSignedSectionSpec hp hq hD hI SI := by
  obtain ⟨J,_,hA,_,hTrace,⟨ρ,η,hρ,hη,hs⟩,_,hconst,h0,D₁,S₁,E₁,h1,hE₁⟩ :=
    original_marked_rank_split_and_forced_extension P T hp hq m hm hqm hFull hF hP hT y₀
  let A := ⋃ j : J, availabilityCross P p m j.1
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let r := (P y₀).restrict (p ⁻¹' Aᶜ)
  let θ := (T y₀).restrict (q ⁻¹' Aᶜ)
  let D₀ := recodeByBase q p (m.restrict Aᶜ) r
  let I₀ := recodeByBase p q (m.restrict Aᶜ) θ
  let : ∀ y, IsFiniteMeasure (P' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((P _).restrict _))
  let : ∀ y, IsFiniteMeasure (T' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((T _).restrict _))
  have hpm (y : Y) : (P' y).map p = m.restrict A := by
    change ((P y).restrict (p ⁻¹' A)).map p = _
    rw [←Measure.restrict_map hp hA,hm y]
  have htm (y : Y) : (T' y).map q = m.restrict A := by
    change ((T y).restrict (q ⁻¹' A)).map q = _
    rw [←Measure.restrict_map hq hA,hqm y]
  have hFull' := generatedComplete_restrictBase P hp m hm hFull hA
  have hF' := generatedComplete_implies_paste P' hp (m.restrict A) hpm hFull'
  have hP' := markedBasePasting_restrict_branch P T hp hq m hm hqm hF hP hT hA hTrace y₀
  have hSing := singularRowsOnBranch_restrictBase P hp m hA hFull' hρ hη hs
  have hIso := markedBranch_isometry_of_forced P T hp hq m hm hqm hF hP hT hA hTrace
  have hb (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T' ν) : (D₁ ν).map p = ν.map q :=
    markedBranch_decoder_base P' T' hp hq (m.restrict A) hpm htm hFull' hF' hP' hSing hIso h1 ν hν
  let D (ν : Measure Ω) [IsFiniteMeasure ν] := markedStitchedDecode (q := q) A D₁ D₀ ν
  let E := markedStitchedExtension (p := p) A E₁ I₀
  have hD : MarkedGlobalPositiveDecoderSpec P T p q D :=
    markedStitchedDecode_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ h1 hb
  have hE : MarkedGlobalNonlinearSpec P T p q m D E :=
    markedStitchedExtension_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ hE₁ hb hD
  obtain ⟨I₁,hI₁⟩ := original_positive_section_given_decoder P' hp (m.restrict A)
    hpm (hFull'.acComplete hp) hF' hSing T' hIso
      (fun y => by
         have he := congrArg (fun σ : Measure B => σ univ) ((htm y).trans (hpm y).symm)
         simpa only [Measure.map_apply hp MeasurableSet.univ, Measure.map_apply hq MeasurableSet.univ,
           preimage_univ] using he) ∅ (by simp) (by simp) h1
  let I (ν : Measure X) [IsFiniteMeasure ν] := markedStitchedLinearSection (p := p) A I₁ I₀ ν
  have hI : MarkedGlobalLinearSectionSpec P T p q D I :=
    markedStitchedLinearSection_spec P T hp hq m hA h0 (fun y => (hconst y).1)
      (fun y => (hconst y).2) y₀ hI₁ hb
  obtain ⟨SI,hSI⟩ := markedGlobalSignedSection_of_positive hp hq hD hI
  let B := hD.toPositiveArrow hp hq
  have hSD : MarkedGlobalSignedDecodeSpec P T hp hq m hD hE B.toSignedLinear := by
    refine ⟨B.signedVal_positive,
      B.signedVal_totalVariation_le (fun ν _ hν => (hD.mass hp hq ν hν).le),?_⟩
    intro μ ν _ _ hμ hν
    let : IsFiniteMeasure (E μ) := hE.finite μ hμ
    let : IsFiniteMeasure (E ν) := hE.finite ν hν
    let : IsFiniteMeasure (B.map (E μ)) := hD.finite hp hq _ (hE.mem μ hμ)
    let : IsFiniteMeasure (B.map (E ν)) := hD.finite hp hq _ (hE.mem ν hν)
    let s : signedGeneratedBand T := ⟨(E μ).toSignedMeasure,signed_toSignedMeasure_mem _ _ (hE.mem μ hμ)⟩
    let t : signedGeneratedBand T := ⟨(E ν).toSignedMeasure,signed_toSignedMeasure_mem _ _ (hE.mem ν hν)⟩
    change (B.toSignedLinear (s - t)).1 = _
    exact (congrArg (fun w : signedGeneratedBand P => w.1) (map_sub B.toSignedLinear s t)).trans
      (congrArg₂ (· - ·)
        ((B.signedVal_positive _ (hE.mem μ hμ)).trans (finite_signed_conversion_congr (hE.recover μ hμ)))
        ((B.signedVal_positive _ (hE.mem ν hν)).trans (finite_signed_conversion_congr (hE.recover ν hν))))
  exact ⟨D,I,E,hD,hI,hE,SI,hSD,hSI⟩

#print axioms original_marked_global_decoder_section_stitch
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

structure MarkedPositiveArrowDecoder (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] (p : X → B) (q : Ω → B) (D : PositiveBandArrow T P) : Prop where
  row : ∀ y, D.map (T y) = P y
  marginal : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], CountablyGeneratedAC T μ → (D.map μ).map p = μ.map q

theorem PositiveBandArrow.le_map {G : Y → Measure Ω} {H : Y → Measure X} (D : PositiveBandArrow G H)
    {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (h : u ≤ v) : D.map u ≤ D.map v := by
  have hD := D.add (v - u) u
  have he := finiteDecoder_congr (D := D.map) _ _ (Measure.sub_add_cancel_of_le h)
  exact ((Measure.le_add_left le_rfl).trans_eq hD.symm).trans_eq he

theorem MarkedPositiveArrowDecoder.mass {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) {D : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC T ν) :
    D.map ν univ = ν univ := by
  simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
    preimage_univ] using congrArg (fun σ : Measure B => σ univ) (hD.marginal ν hν)

theorem markedDecoder_physical_partial {P : Y → Measure X} {T : Y → Measure Ω}
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} {q : Ω → B}
    (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    (hm : ∀ y, (T y).map q = m) {D : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (y : Y) {A : Set B} (hA : MeasurableSet A) :
    D.map ((T y).restrict (q ⁻¹' A)) = (P y).restrict (p ⁻¹' A) := by
  let u := (T y).restrict (q ⁻¹' A)
  let v := (T y).restrict (q ⁻¹' Aᶜ)
  have hsplit : u + v = T y := Measure.restrict_add_restrict_compl (hq hA)
  have hu : CountablyGeneratedAC T u := (CountablyGeneratedAC.generator T y).mono Measure.restrict_le_self
  have hv : CountablyGeneratedAC T v := (CountablyGeneratedAC.generator T y).mono Measure.restrict_le_self
  have hUM : (D.map u).map p = m.restrict A := by
    rw [hD.marginal _ hu]
    change ((T y).restrict (q ⁻¹' A)).map q = _
    rw [← Measure.restrict_map hq hA, hm y]
  have hVM : (D.map v).map p = m.restrict Aᶜ := by
    rw [hD.marginal _ hv]
    change ((T y).restrict (q ⁻¹' Aᶜ)).map q = _
    rw [← Measure.restrict_map hq hA.compl, hm y]
  have hz : (D.map v) (p ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hp hA,hVM,Measure.restrict_apply hA,inter_compl_self,measure_empty]
  have he : D.map u + D.map v = P y := (D.add u v).symm.trans
    ((finiteDecoder_congr (D := D.map) _ _ hsplit).trans (hD.row y))
  rw [← he,Measure.restrict_add,supported_by_base_restriction hp hA hUM,
    Measure.restrict_zero_set hz,add_zero]

theorem markedPartial_overlapDistance (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {A : Set B} (hA : MeasurableSet A) (y z : Y) :
    overlapDistance ((T y).restrict (q ⁻¹' A)) ((T z).restrict (q ⁻¹' A)) =
      overlapDistance ((P y).restrict (p ⁻¹' A)) ((P z).restrict (p ⁻¹' A)) := by
  have hb : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  obtain ⟨w,hw⟩ := hF _ hb z y
  have hw' : P w = (P z).restrict (p ⁻¹' A) + (P y).restrict (p ⁻¹' Aᶜ) := hw
  have ht := hM A hA z y w hw'
  have hs : (P y).restrict (p ⁻¹' A) + (P y).restrict (p ⁻¹' Aᶜ) = P y :=
    Measure.restrict_add_restrict_compl (hp hA)
  have hqMeas : MeasurableSet (q ⁻¹' A) := by
    exact hq hA
  have hts : (T y).restrict (q ⁻¹' A) + (T y).restrict (q ⁻¹' Aᶜ) = T y :=
    Measure.restrict_add_restrict_compl hqMeas
  exact (overlapDistance_add_common _ _ _).symm.trans
    ((congrArg₂ overlapDistance hts ht.symm).trans ((hT y w).trans
      ((congrArg₂ overlapDistance hs.symm hw').trans (overlapDistance_add_common _ _ _))))

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem markedEvent_common_witness (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (y : Y) {C : Set X} (hC : MeasurableSet C) :
    ∃ (w : Measure Ω) (hle : w ≤ T y),
      ∀ (D : PositiveBandArrow T P), MarkedPositiveArrowDecoder P T p q D →
      letI := isFiniteMeasure_of_le (T y) hle
      D.map w = (P y).restrict C := by
  have hw := eventOverlapWitness_of_ACCompleteLiftFamily P hp m hpm hFull
  obtain ⟨⟨E,hE,z,hz⟩,hMeet⟩ := hw y C hC
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let u := (T y).restrict (q ⁻¹' A)
  let v := (T z).restrict (q ⁻¹' A)
  let w := u ⊓ v
  have hle : w ≤ T y := inf_le_left.trans Measure.restrict_le_self
  let := isFiniteMeasure_of_le (T y) hle
  have hPhysicalMass : u univ = ((P y).restrict (p ⁻¹' A)) univ := by
    have h1 := Measure.map_apply (μ := T y) hq hA
    have h2 := Measure.map_apply (μ := P y) hp hA
    rw [hqm y] at h1
    rw [hpm y] at h2
    simpa only [u,Measure.restrict_apply_univ] using h1.symm.trans h2
  have hIso := markedPartial_overlapDistance P T hp hq hF hM hT hA y z
  unfold overlapDistance at hIso
  change (u univ).toReal - (w univ).toReal =
    (((P y).restrict (p ⁻¹' A)) univ).toReal -
      ((((P y).restrict (p ⁻¹' A)) ⊓ ((P z).restrict (p ⁻¹' A))) univ).toReal at hIso
  rw [hPhysicalMass,sub_right_inj] at hIso
  have hm : w univ = ((P y).restrict C) univ := by
    change (P y).restrict (p ⁻¹' A) ⊓ (P z).restrict (p ⁻¹' A) = (P y).restrict C at hMeet
    rw [hMeet] at hIso
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hIso
  refine ⟨w,hle,?_⟩
  intro D hD
  let := D.finite w ((CountablyGeneratedAC.generator T y).mono hle)
  have hlt : D.map w ≤ P y := (D.le_map hle).trans_eq (hD.row y)
  have hwt : D.map w ≤ (P z).restrict (p ⁻¹' A) :=
    (D.le_map (inf_le_right : w ≤ v)).trans_eq (markedDecoder_physical_partial hp hq m hqm hD z hA)
  have hnull : D.map w Cᶜ = 0 := nonpos_iff_eq_zero.mp ((hwt Cᶜ).trans_eq hz)
  have hsupp : (D.map w).restrict C = D.map w := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  have hl : D.map w ≤ (P y).restrict C :=
    hsupp ▸ (Measure.restrict_mono_measure hlt C : (D.map w).restrict C ≤ _)
  exact Measure.eq_of_le_of_measure_univ_eq hl
    ((hD.mass hp hq w ((CountablyGeneratedAC.generator T y).mono hle)).trans hm)

theorem markedDecoders_equal_below_rows (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {D E : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (hE : MarkedPositiveArrowDecoder P T p q E)
    (y : Y) (u : Measure Ω) [IsFiniteMeasure u] (hu : u ≤ T y) :
    D.map u = E.map u := by
  ext C hC
  obtain ⟨w₁,hw₁,h₁⟩ := markedEvent_common_witness P T hp hq m hpm hqm hFull hF hM hT y hC
  obtain ⟨w₀,hw₀,h₀⟩ := markedEvent_common_witness P T hp hq m hpm hqm hFull hF hM hT y hC.compl
  let : IsFiniteMeasure w₁ := isFiniteMeasure_of_le (T y) hw₁
  let : IsFiniteMeasure w₀ := isFiniteMeasure_of_le (T y) hw₀
  have hp₁ : CountablyGeneratedAC T w₁ := (CountablyGeneratedAC.generator T y).mono hw₁
  have hp₀ : CountablyGeneratedAC T w₀ := (CountablyGeneratedAC.generator T y).mono hw₀
  have hSing : w₁ ⟂ₘ w₀ := by
    let w := w₁ ⊓ w₀
    have hdead : D.map w = 0 := by
      have hle : D.map w ≤ (P y).restrict C ⊓ (P y).restrict Cᶜ := le_inf
        ((D.le_map (inf_le_left : w ≤ w₁)).trans_eq (h₁ D hD))
        ((D.le_map (inf_le_right : w ≤ w₀)).trans_eq (h₀ D hD))
      have hs : (P y).restrict C ⟂ₘ (P y).restrict Cᶜ := by
        refine ⟨Cᶜ,hC.compl,?_,?_⟩
        · rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
        · rw [compl_compl,Measure.restrict_apply hC,inter_compl_self,measure_empty]
      exact le_antisymm (hle.trans_eq (Measure.mutuallySingular_iff_disjoint.mp hs).eq_bot) bot_le
    have hm := hD.mass hp hq w (hp₁.mono inf_le_left)
    rw [hdead] at hm
    exact Measure.mutuallySingular_iff_disjoint.mpr
      (disjoint_iff.mpr (Measure.measure_univ_eq_zero.mp hm.symm))
  have hsum : w₁ + w₀ = T y := by
    have hm₁ : w₁ univ = (P y) C := by
      rw [← hD.mass hp hq w₁ hp₁,h₁ D hD,Measure.restrict_apply_univ]
    have hm₀ : w₀ univ = (P y) Cᶜ := by
      rw [← hD.mass hp hq w₀ hp₀,h₀ D hD,Measure.restrict_apply_univ]
    apply Measure.eq_of_le_of_measure_univ_eq (sum_le_of_measure_singular hSing hw₁ hw₀)
    rw [Measure.add_apply,hm₁,hm₀,measure_add_measure_compl hC]
    have hh := congrArg (fun σ : Measure B => σ univ) ((hpm y).trans (hqm y).symm)
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using hh
  obtain ⟨H,hH,h₁H,h₀H⟩ := hSing
  have hw₁' : (T y).restrict Hᶜ = w₁ := by
    rw [← hsum,Measure.restrict_add,Measure.restrict_zero_set h₀H,add_zero]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using h₁H))
  have hw₀' : (T y).restrict H = w₀ := by
    rw [← hsum,Measure.restrict_add,Measure.restrict_zero_set h₁H,zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h₀H)
  have hRead (K : PositiveBandArrow T P) (hK : MarkedPositiveArrowDecoder P T p q K) :
      K.map u C = u Hᶜ := by
    let u₁ := u.restrict Hᶜ
    let u₀ := u.restrict H
    have hle₁ : u₁ ≤ w₁ := (Measure.restrict_mono_measure hu Hᶜ).trans_eq hw₁'
    have hle₀ : u₀ ≤ w₀ := (Measure.restrict_mono_measure hu H).trans_eq hw₀'
    have he : K.map u = K.map u₀ + K.map u₁ :=
      (finiteDecoder_congr (D := K.map) _ _ (Measure.restrict_add_restrict_compl hH).symm).trans
        (K.add u₀ u₁)
    have hN₀ : K.map u₀ C = 0 := nonpos_iff_eq_zero.mp (((K.le_map hle₀).trans_eq (h₀ K hK)) C |>.trans_eq
      (by rw [Measure.restrict_apply hC,inter_compl_self,measure_empty]))
    have hN₁ : (K.map u₁) Cᶜ = 0 := nonpos_iff_eq_zero.mp (((K.le_map hle₁).trans_eq (h₁ K hK)) Cᶜ |>.trans_eq
      (by rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]))
    have hM : (K.map u₁) C = (K.map u₁) univ := by
      have hx := measure_add_measure_compl (μ := K.map u₁) hC
      rwa [hN₁,add_zero] at hx
    rw [he,Measure.add_apply,hN₀,zero_add,hM,hK.mass hp hq u₁ (hp₁.mono hle₁)]
    exact Measure.restrict_apply_univ Hᶜ
  exact (hRead D hD).trans (hRead E hE).symm

#print axioms markedDecoders_equal_below_rows
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y J : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

theorem finiteMeasure_finsetSum (u : J → Measure Ω) [∀ j, IsFiniteMeasure (u j)] (s : Finset J) :
    IsFiniteMeasure (∑ j ∈ s, u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (inferInstance : IsFiniteMeasure (0 : Measure Ω))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let := ih
    infer_instance

theorem PositiveBandArrow.map_finsetSum {T : Y → Measure Ω} {P : Y → Measure X}
    (D : PositiveBandArrow T P) (u : J → Measure Ω) [∀ j, IsFiniteMeasure (u j)] (s : Finset J) :
    letI := finiteMeasure_finsetSum u s
    D.map (∑ j ∈ s, u j) = ∑ j ∈ s, D.map (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let := finiteMeasure_finsetSum u ∅
    rw [finiteDecoder_congr (D := D.map) _ _ Finset.sum_empty, Finset.sum_empty, D.zero]
  | @insert a s ha ih =>
    let := finiteMeasure_finsetSum u s
    let := finiteMeasure_finsetSum u (insert a s)
    rw [finiteDecoder_congr (D := D.map) _ _ (Finset.sum_insert ha), D.add, ih, Finset.sum_insert ha]

theorem MarkedPositiveArrowDecoder.map_sum
    {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) {D : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (u : J → Measure Ω)
    [∀ j, IsFiniteMeasure (u j)] [IsFiniteMeasure (Measure.sum u)]
    (hu : CountablyGeneratedAC T (Measure.sum u)) :
    D.map (Measure.sum u) = Measure.sum (fun i => D.map (u i)) := by
  have hl : Measure.sum (fun i => D.map (u i)) ≤ D.map (Measure.sum u) := by
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.sum_apply _ hC, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro K
    have hK : (∑ i ∈ K, u i) ≤ Measure.sum u := by
      apply Measure.le_iff.mpr
      intro A hA
      rw [Measure.finsetSum_apply, Measure.sum_apply _ hA, ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun K => ∑ i ∈ K, u i A) K
    have h1 := D.le_map hK
    rw [D.map_finsetSum] at h1
    have hh := h1 C
    rwa [Measure.finsetSum_apply] at hh
  let : IsFiniteMeasure (D.map (Measure.sum u)) := D.finite _ hu
  let : IsFiniteMeasure (Measure.sum (fun i => D.map (u i))) := isFiniteMeasure_of_le _ hl
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [hD.mass hp hq _ hu, Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun i => hD.mass hp hq _ (hu.mono (Measure.le_sum u i)))

theorem twoPositiveArrows_equal_of_below_scaled {P : Y → Measure X} {T : Y → Measure Ω}
    (D E : PositiveBandArrow T P)
    {v w : Measure Ω} [IsFiniteMeasure v] [IsFiniteMeasure w]
    (hEq : ∀ (u : Measure Ω) [IsFiniteMeasure u], u ≤ v → D.map u = E.map u)
    {c : ℝ≥0} (hc : c ≠ 0) (hw : w ≤ c • v) : D.map w = E.map w := by
  let u := c⁻¹ • w
  have hs : c⁻¹ • w ≤ c⁻¹ • (c • v) := by
    intro A
    rw [Measure.smul_apply,Measure.smul_apply]
    exact smul_le_smul_left c⁻¹ (hw A)
  have hle : u ≤ v := hs.trans_eq (inv_smul_smul₀ hc v)
  have he := congrArg (fun σ : Measure X => c • σ) (hEq u hle)
  exact (finiteDecoder_congr (D := D.map) _ _ (smul_inv_smul₀ hc w).symm).trans
    ((D.smul c u).trans (he.trans
      ((E.smul c u).symm.trans (finiteDecoder_congr (D := E.map) _ _ (smul_inv_smul₀ hc w)))))

theorem markedDecoders_equal_ac_one_row {P : Y → Measure X} {T : Y → Measure Ω}
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
    {D E : PositiveBandArrow T P} (hD : MarkedPositiveArrowDecoder P T p q D)
    (hE : MarkedPositiveArrowDecoder P T p q E) (y : Y)
    (hEq : ∀ (u : Measure Ω) [IsFiniteMeasure u], u ≤ T y → D.map u = E.map u)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : μ ≪ T y) : D.map μ = E.map μ := by
  let v := T y
  let f := μ.rnDeriv v
  let C (n : ℕ) := {x | f x ≤ (↑(n + 1) : ℝ≥0∞)}
  let A (n : ℕ) := disjointed C n
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_le (Measure.measurable_rnDeriv μ v) measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed hC n
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
    rw [show (⋃ n, A n) = ⋃ n, C n from iUnion_disjointed]
    filter_upwards [hμ.ae_le (Measure.rnDeriv_lt_top μ v)] with x hx
    apply mem_iUnion.mpr
    by_contra! hh
    have hz : (∞ : ℝ≥0∞) ≤ f x := by
      rw [← ENNReal.iSup_natCast]
      apply iSup_le
      intro n
      exact (show (↑n : ℝ≥0∞) ≤ ↑(n+1) from by exact_mod_cast Nat.le_succ n).trans
        (le_of_not_ge (show ¬ f x ≤ (↑(n+1) : ℝ≥0∞) from hh n))
    exact (not_lt_of_ge hz) hx
  let u (n : ℕ) := μ.restrict (A n)
  have hs : Measure.sum u = μ := (Measure.restrict_iUnion (disjoint_disjointed C) hA).symm.trans
    (Measure.restrict_eq_self_of_ae_mem hcover)
  let : IsFiniteMeasure (Measure.sum u) := by rw [hs]; infer_instance
  have hSum : CountablyGeneratedAC T (Measure.sum u) :=
    hs ▸ (CountablyGeneratedAC.generator T y).trans_ac hμ
  have hN (n : ℕ) : D.map (u n) = E.map (u n) := by
    let c : ℝ≥0 := ↑(n + 1)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply twoPositiveArrows_equal_of_below_scaled D E hEq hc
    have hm : v.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ v hμ
    change μ.restrict (A n) ≤ c • v
    rw [← hm,restrict_withDensity (hA n)]
    have hle : (v.restrict (A n)).withDensity f ≤
        (v.restrict (A n)).withDensity (fun _ => (c : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (μ := v) (hA n)] with x hx
      have ht := (disjointed_le C n) hx
      change f x ≤ (↑(n + 1) : ℝ≥0∞) at ht
      simpa only [c,ENNReal.coe_natCast] using ht
    refine hle.trans ?_
    rw [withDensity_const]
    exact smul_le_smul_left (c : ℝ≥0∞) Measure.restrict_le_self
  exact (finiteDecoder_congr (D := D.map) _ _ hs.symm).trans
    ((hD.map_sum hp hq u hSum).trans ((congrArg Measure.sum (funext hN)).trans
      ((hE.map_sum hp hq u hSum).symm.trans (finiteDecoder_congr (D := E.map) _ _ hs))))

#print axioms MarkedPositiveArrowDecoder.map_sum
#print axioms markedDecoders_equal_ac_one_row
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- One test measure is a countable sum of pieces absolutely continuous
with respect to individual generating rows. The carriers are test-relative. -/
theorem generatedAC_principal_pieces (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (T y)]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    ∃ u : ℕ → Measure Ω, Measure.sum u = ν ∧ ∀ n, u n = 0 ∨ ∃ y, u n ≪ T y := by
  classical
  obtain ⟨J,hJ,hAC⟩ := hν
  let : Countable J := hJ.to_subtype
  let C (j : J) := bandCarrier (fun _ : Unit => T j.1) ν
  have hC (j : J) : MeasurableSet (C j) := bandCarrier_measurable _ _
  let A := ⋃ j : J, C j
  have hA : MeasurableSet A := MeasurableSet.iUnion hC
  have hνC (j : J) : ν.restrict (C j) ≪ T j.1 := principalRowPiece_AC T ν j.1
  let ξ := ν.restrict Aᶜ
  have hs : ξ ⟂ₘ Measure.sum (fun j : J => T j.1) := by
    apply Measure.MutuallySingular.sum_right.mpr
    intro j
    have hle : ξ ≤ ν.restrict (C j)ᶜ :=
      Measure.restrict_mono_set _ (compl_subset_compl.mpr (subset_iUnion C j))
    exact (finiteBandRest_singular (fun _ : Unit => T j.1) ν ()).mono hle le_rfl
  have hξ : ξ ≪ Measure.sum (fun j : J => T j.1) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hAC
  have h0 : ξ = 0 := by
    have h := hs.mono_ac (Measure.AbsolutelyContinuous.refl ξ) hξ
    change ξ = ⊥
    simpa only [inf_idem] using (Measure.mutuallySingular_iff_disjoint.mp h).eq_bot
  have hEq : ν.restrict A = ν := by
    have h := Measure.restrict_add_restrict_compl (μ := ν) hA
    change ν.restrict A + ξ = ν at h
    rwa [h0,add_zero] at h
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
  let C' (j : Option J) : Set Ω := match j with | none => ∅ | some i => C i
  let R (n : ℕ) := C' (f n)
  have hR (n : ℕ) : MeasurableSet (R n) := by
    change MeasurableSet (C' (f n))
    cases f n with
    | none => exact MeasurableSet.empty
    | some j => exact hC j
  have hRA : (⋃ n, R n) = A := by
    change (⋃ n, C' (f n)) = _
    rw [hf.iUnion_comp C']
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      cases j with
      | none => exact False.elim hj
      | some j => exact mem_iUnion.mpr ⟨j,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨some j,hj⟩
  let u (n : ℕ) := ν.restrict (disjointed R n)
  have hsum : Measure.sum u = ν := by
    have hh := Measure.restrict_iUnion (μ := ν) (disjoint_disjointed R) (MeasurableSet.disjointed hR)
    rw [iUnion_disjointed,hRA,hEq] at hh
    exact hh.symm
  refine ⟨u,hsum,?_⟩
  intro n
  have hle : disjointed R n ⊆ R n := disjointed_le R n
  cases he : f n with
  | none =>
    have hN : disjointed R n = ∅ := subset_empty_iff.mp (by simpa only [R,he,C'] using hle)
    exact Or.inl (by simp only [u,hN,Measure.restrict_empty])
  | some j =>
    exact Or.inr ⟨j.1,(Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _
      (show disjointed R n ⊆ C j by simpa only [R,he,C'] using hle))).trans (hνC j)⟩

/-- Literal marked decoder uniqueness on the whole generated positive
image band, with no rank threshold and no global spatial selector. -/
theorem original_marked_decoder_unique_on_generated_band (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {D E : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (hE : MarkedPositiveArrowDecoder P T p q E)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    D.map ν = E.map ν := by
  obtain ⟨u,hu,huPiece⟩ := generatedAC_principal_pieces T ν hν
  let : IsFiniteMeasure (Measure.sum u) := by rw [hu]; infer_instance
  let : ∀ n, IsFiniteMeasure (u n) := fun n => isFiniteMeasure_of_le (Measure.sum u) (Measure.le_sum u n)
  have hG : CountablyGeneratedAC T (Measure.sum u) := hu ▸ hν
  have he (n : ℕ) : D.map (u n) = E.map (u n) := by
    rcases huPiece n with hz | ⟨y,hy⟩
    · exact (finiteDecoder_congr (D := D.map) _ _ hz).trans
        (D.zero.trans (E.zero.symm.trans (finiteDecoder_congr (D := E.map) _ _ hz.symm)))
    · exact markedDecoders_equal_ac_one_row hp hq hD hE y
        (markedDecoders_equal_below_rows P T hp hq m hpm hqm hFull hF hM hT hD hE y) (u n) hy
  exact (finiteDecoder_congr (D := D.map) _ _ hu.symm).trans
    ((hD.map_sum hp hq u hG).trans ((congrArg Measure.sum (funext he)).trans
      ((hE.map_sum hp hq u hG).symm.trans (finiteDecoder_congr (D := E.map) _ _ hu))))

theorem original_marked_signed_decoder_unique (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    {D E : PositiveBandArrow T P}
    (hD : MarkedPositiveArrowDecoder P T p q D) (hE : MarkedPositiveArrowDecoder P T p q E) :
    D.toSignedLinear = E.toSignedLinear := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  let u := s.1.toJordanDecomposition.posPart
  let v := s.1.toJordanDecomposition.negPart
  obtain ⟨hu,hv⟩ := (signed_parts_sum T s.1).mp s.2
  let : IsFiniteMeasure (D.map u) := D.finite _ hu
  let : IsFiniteMeasure (D.map v) := D.finite _ hv
  let : IsFiniteMeasure (E.map u) := E.finite _ hu
  let : IsFiniteMeasure (E.map v) := E.finite _ hv
  change (D.map u).toSignedMeasure - (D.map v).toSignedMeasure =
    (E.map u).toSignedMeasure - (E.map v).toSignedMeasure
  exact congrArg₂ (· - ·)
    (finite_signed_conversion_congr
      (original_marked_decoder_unique_on_generated_band P T hp hq m hpm hqm hFull hF hM hT hD hE u hu))
    (finite_signed_conversion_congr
      (original_marked_decoder_unique_on_generated_band P T hp hq m hpm hqm hFull hF hM hT hD hE v hv))

#print axioms original_marked_decoder_unique_on_generated_band
#print axioms original_marked_signed_decoder_unique
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- A decoder defined only on the actual generated positive band. -/
structure MarkedBandPositiveDecoder (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (T y)] (p : X → B) (q : Ω → B) where
  map : (ν : Measure Ω) → [IsFiniteMeasure ν] → CountablyGeneratedAC T ν → Measure X
  finite : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν), IsFiniteMeasure (map ν hν)
  mem : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν), CountablyGeneratedAC P (map ν hν)
  add : ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : CountablyGeneratedAC T μ) (hν : CountablyGeneratedAC T ν),
      map (μ + ν) (hμ.add hν) = map μ hμ + map ν hν
  smul : ∀ (c : ℝ≥0) (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν),
    map (c • ν) (hν.smul (c : ℝ≥0∞)) = c • map ν hν
  row : ∀ y, map (T y) (CountablyGeneratedAC.generator T y) = P y
  base : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν), (map ν hν).map p = ν.map q

variable {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)] {p : X → B} {q : Ω → B}

theorem MarkedBandPositiveDecoder.congr (D : MarkedBandPositiveDecoder P T p q)
    {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC T u) (hv : CountablyGeneratedAC T v) (h : u = v) :
    D.map u hu = D.map v hv := by subst v; rfl

/-- Canonical zero extension across the complementary band. This
introduces no assumption on the original map outside its domain. -/
noncomputable def MarkedBandPositiveDecoder.toArrow (D : MarkedBandPositiveDecoder P T p q) :
    PositiveBandArrow T P where
  map ν := D.map (finiteBandPart T ν) (finiteBandPart_mem T ν)
  finite := by
    intro ν _ _
    exact D.finite _ _
  mem := by
    intro ν _ _
    exact D.mem _ _
  add := by
    intro μ ν _ _
    have hμ := finiteBandPart_mem T μ
    have hν := finiteBandPart_mem T ν
    exact (D.congr _ (hμ.add hν) (finiteBandPart_add T μ ν)).trans (D.add _ _ hμ hν)
  smul := by
    intro c ν _
    have hν := finiteBandPart_mem T ν
    exact (D.congr (u := finiteBandPart T (c • ν)) (v := c • finiteBandPart T ν)
      _ (hν.smul (c : ℝ≥0∞)) (finiteBandPart_smul_nnreal T ν c)).trans (D.smul c _ hν)

theorem MarkedBandPositiveDecoder.toArrow_agrees (D : MarkedBandPositiveDecoder P T p q)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    D.toArrow.map ν = D.map ν hν :=
  D.congr _ hν (le_antisymm (finiteBandPart_le T ν) (finiteBandPart_greatest T hν le_rfl))

theorem MarkedBandPositiveDecoder.toArrow_is_marked (D : MarkedBandPositiveDecoder P T p q) :
    MarkedPositiveArrowDecoder P T p q D.toArrow := by
  refine ⟨?_,?_⟩
  · intro y
    exact (D.toArrow_agrees _ (CountablyGeneratedAC.generator T y)).trans (D.row y)
  · intro ν _ hν
    exact (congrArg (Measure.map p) (D.toArrow_agrees ν hν)).trans (D.base ν hν)

/-- The decoder may be defined on its generated band only. Both the
actual positive decoder and its signed linear extension are unique. -/
theorem original_marked_decoder_unique_within_its_band (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (D E : MarkedBandPositiveDecoder P T p q) :
    (∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν), D.map ν hν = E.map ν hν) ∧
      D.toArrow.toSignedLinear = E.toArrow.toSignedLinear := by
  refine ⟨?_,original_marked_signed_decoder_unique P T hp hq m hpm hqm hFull hF hM hT
    D.toArrow_is_marked E.toArrow_is_marked⟩
  intro ν _ hν
  exact (D.toArrow_agrees ν hν).symm.trans
    ((original_marked_decoder_unique_on_generated_band P T hp hq m hpm hqm hFull hF hM hT
      D.toArrow_is_marked E.toArrow_is_marked ν hν).trans (E.toArrow_agrees ν hν))

/-- Positive measures span the native signed generated band. -/
theorem signedBand_linear_eq_of_positive (G : Y → Measure Ω) (H : Y → Measure X)
    (D E : signedGeneratedBand G →ₗ[ℝ] signedGeneratedBand H)
    (h : ∀ (v : Measure Ω) [IsFiniteMeasure v] (hv : CountablyGeneratedAC G v),
      D ⟨v.toSignedMeasure,signed_toSignedMeasure_mem G v hv⟩ =
        E ⟨v.toSignedMeasure,signed_toSignedMeasure_mem G v hv⟩) :
    D = E := by
  apply LinearMap.ext
  intro s
  obtain ⟨hp,hn⟩ := (signed_parts_sum G s.1).mp s.2
  let u : signedGeneratedBand G := ⟨s.1.toJordanDecomposition.posPart.toSignedMeasure,
    signed_toSignedMeasure_mem _ _ hp⟩
  let v : signedGeneratedBand G := ⟨s.1.toJordanDecomposition.negPart.toSignedMeasure,
    signed_toSignedMeasure_mem _ _ hn⟩
  have he : s = u - v := Subtype.ext (signed_eq_diff_parts s.1)
  exact (congrArg D he).trans ((map_sub D u v).trans
    ((congrArg₂ (· - ·) (h _ hp) (h _ hn)).trans ((map_sub E u v).symm.trans (congrArg E he.symm))))

#print axioms original_marked_decoder_unique_within_its_band
#print axioms signedBand_linear_eq_of_positive
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set
open scoped ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

abbrev MeasurableBasePatch (B : Type*) [MeasurableSpace B] := {A : Set B // MeasurableSet A}

/-- The three already geometric facts about physical partial-row images.
No band or event decoder and no choice of simultaneous spatial carriers. -/
structure PartialRowRepresentation (P : Y → Measure X) (T : Y → Measure Ω) (p : X → B) where
  out : MeasurableBasePatch B → Y → Measure Ω
  below : ∀ A y, out A y ≤ T y
  commonMeet : ∀ A y z, (out A y ⊓ out A z) univ =
    ((P y).restrict (p ⁻¹' A.1) ⊓ (P z).restrict (p ⁻¹' A.1)) univ
  singular : ∀ A y D z,
    (P y).restrict (p ⁻¹' A.1) ⟂ₘ (P z).restrict (p ⁻¹' D.1) →
    out A y ⟂ₘ out D z

instance PartialRowRepresentation.outFinite {P : Y → Measure X} {T : Y → Measure Ω}
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} (R : PartialRowRepresentation P T p)
    (A : MeasurableBasePatch B) (y : Y) : IsFiniteMeasure (R.out A y) :=
  isFiniteMeasure_of_le (T y) (R.below A y)

/-- Concrete generator type of the book's Φ(V): partial rows whose source
measure belongs to V. V can be any band of the lift-generated ambient band. -/
abbrev PartialRowsInBand (P : Y → Measure X) (p : X → B) (G : I → Measure X) :=
  {d : MeasurableBasePatch B × Y // CountablyGeneratedAC G
    ((P d.2).restrict (p ⁻¹' d.1.1))}

def partialRowBandImage {P : Y → Measure X} {T : Y → Measure Ω} {p : X → B}
    (R : PartialRowRepresentation P T p) (G : I → Measure X)
    (r : PartialRowsInBand P p G) : Measure Ω := R.out r.1.1 r.1.2

instance partialRowBandImage_isFinite {P : Y → Measure X} {T : Y → Measure Ω}
    [∀ y, IsFiniteMeasure (T y)] {p : X → B} (R : PartialRowRepresentation P T p)
    (G : I → Measure X) (r : PartialRowsInBand P p G) :
    IsFiniteMeasure (partialRowBandImage R G r) := R.outFinite _ _

theorem partialRowBandImage_mem {P : Y → Measure X} {T : Y → Measure Ω}
    {p : X → B} (R : PartialRowRepresentation P T p) (G : I → Measure X)
    (r : PartialRowsInBand P p G) : CountablyGeneratedAC T (partialRowBandImage R G r) :=
  (CountablyGeneratedAC.generator T r.1.2).mono (R.below _ _)

theorem partialRowBandImage_singular {P : Y → Measure X} {T : Y → Measure Ω}
    {p : X → B} (R : PartialRowRepresentation P T p) (G : I → Measure X)
    {J : Type*} (L : J → Measure X) (h : ∀ i j, G i ⟂ₘ L j)
    (r : PartialRowsInBand P p G) (s : PartialRowsInBand P p L) :
    partialRowBandImage R G r ⟂ₘ partialRowBandImage R L s :=
  R.singular _ _ _ _
    (r.2.singular_of_each fun i => (s.2.singular_of_each fun j => (h i j).symm).symm)

theorem partialRowBandImage_mono {P : Y → Measure X} {T : Y → Measure Ω}
    {p : X → B} (R : PartialRowRepresentation P T p) (G : I → Measure X)
    {J : Type*} (L : J → Measure X) (h : ∀ i, CountablyGeneratedAC L (G i))
    (r : PartialRowsInBand P p G) :
    CountablyGeneratedAC (partialRowBandImage R L) (partialRowBandImage R G r) :=
  CountablyGeneratedAC.generator (partialRowBandImage R L) ⟨r.1, r.2.of_generators h⟩

theorem partialRowBand_mass_lower {P : Y → Measure X} {T : Y → Measure Ω}
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] {p : X → B}
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hF : ACCompleteLiftFamily P p m)
    (R : PartialRowRepresentation P T p) (G : I → Measure X) [∀ i, IsFiniteMeasure (G i)] (y : Y) :
    finiteBandPart G (P y) univ ≤ finiteBandPart (partialRowBandImage R G) (T y) univ := by
  let v := finiteBandPart G (P y)
  let w := finiteBandRest G (P y)
  let A : MeasurableBasePatch B := ⟨partialRowPatch v p m, partialRowPatch_measurable v p m⟩
  have hv : v ≤ P y := finiteBandPart_le G (P y)
  have hw : v ⟂ₘ w := (finiteBandPart_mem G (P y)).singular_of_each
    (fun i => (finiteBandRest_singular G (P y) i).symm)
  have hle : v.map p ≤ m := (Measure.map_mono hv hp).trans_eq (hm y)
  obtain ⟨hMap, hRes, hAC⟩ := normalizedPartialRow_fill hp hle hv (hm y)
  obtain ⟨z, hz⟩ := hF y (filledPartialRow v (P y) p m) hAC hMap
  have hre : (P z).restrict (p ⁻¹' A.1) = normalizedPartialRow v p m := by
    rw [hz]
    exact hRes
  let r : PartialRowsInBand P p G := ⟨(A,z), by
    change CountablyGeneratedAC G ((P z).restrict (p ⁻¹' A.1))
    rw [hre]
    exact (finiteBandPart_mem G (P y)).trans_ac (normalizedPartialRow_absolutelyContinuous v p m)⟩
  let u := R.out A y ⊓ R.out A z
  have hu : u ≤ T y := inf_le_left.trans (R.below A y)
  have hG : CountablyGeneratedAC (partialRowBandImage R G) u :=
    (CountablyGeneratedAC.generator (partialRowBandImage R G) r).mono inf_le_right
  have he : u univ = v univ := by
    rw [show u = R.out A y ⊓ R.out A z from rfl, R.commonMeet, hre]
    exact congrArg (fun ν : Measure X => ν univ)
      (normalizedPartialRow_meet hp hle (finiteBandPart_add_rest G (P y)) hw)
  exact he.symm.trans_le ((finiteBandPart_greatest _ hG hu) univ)

#print axioms partialRowBand_mass_lower
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 600000

/-- The disjoint complement relative to the actual source band, with all
its finite positive members as a canonical generating family. -/
abbrev RelativeBandComplement (P : Y → Measure X) (G : I → Measure X) :=
  {ν : Measure X // IsFiniteMeasure ν ∧ CountablyGeneratedAC P ν ∧ ∀ i, ν ⟂ₘ G i}

def relativeBandComplementFamily (P : Y → Measure X) (G : I → Measure X)
    (i : RelativeBandComplement P G) : Measure X := i.1

instance (P : Y → Measure X) (G : I → Measure X) (i : RelativeBandComplement P G) :
    IsFiniteMeasure (relativeBandComplementFamily P G i) := i.2.1

theorem relativeBandComplementFamily_singular (P : Y → Measure X)
    (G : I → Measure X) (i : I) (j : RelativeBandComplement P G) :
    G i ⟂ₘ relativeBandComplementFamily P G j := (j.2.2.2 i).symm

theorem source_relativeBandComplementProjection (P : Y → Measure X) (G : I → Measure X)
    [∀ i, IsFiniteMeasure (G i)] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC P μ) :
    finiteBandPart (relativeBandComplementFamily P G) μ = finiteBandRest G μ := by
  have hfin := isFiniteMeasure_of_le μ (finiteBandRest_le G μ)
  let i : RelativeBandComplement P G :=
    ⟨finiteBandRest G μ, hfin, hμ.mono (finiteBandRest_le G μ), finiteBandRest_singular G μ⟩
  have hsplit : finiteBandRest G μ + finiteBandPart G μ = μ :=
    (add_comm _ _).trans (finiteBandPart_add_rest G μ)
  refine finiteBandPart_eq_of_split (relativeBandComplementFamily P G) hsplit
    (CountablyGeneratedAC.generator (relativeBandComplementFamily P G) i) ?_
  intro j
  exact (finiteBandPart_mem G μ).singular_of_each
    (fun k => relativeBandComplementFamily_singular P G k j)

section Readout
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
variable (hm : ∀ y, (P y).map p = m) (hF : ACCompleteLiftFamily P p m)
variable (hMass : ∀ y, T y univ = P y univ)
variable (R : PartialRowRepresentation P T p) (G : I → Measure X) [∀ i, IsFiniteMeasure (G i)]

include hp m hm hF hMass in
/-- The two relative complementary abstract source bands exhaust each
physical image row, and each reads out the exact source band mass. -/
theorem arbitrary_source_band_readout (y : Y) :
    finiteBandPart (partialRowBandImage R G) (T y) univ = finiteBandPart G (P y) univ ∧
    finiteBandPart (partialRowBandImage R G) (T y) +
      finiteBandPart (partialRowBandImage R (relativeBandComplementFamily P G)) (T y) = T y := by
  let C := relativeBandComplementFamily P G
  let a := finiteBandPart (partialRowBandImage R G) (T y)
  let b := finiteBandPart (partialRowBandImage R C) (T y)
  let u := finiteBandPart G (P y)
  let v := finiteBandRest G (P y)
  have hA : u univ ≤ a univ := partialRowBand_mass_lower hp m hm hF R G y
  have hB : v univ ≤ b univ := by
    have he := source_relativeBandComplementProjection P G (P y) (CountablyGeneratedAC.generator P y)
    exact (congrArg (fun ν : Measure X => ν univ) he).symm.trans_le
      (partialRowBand_mass_lower hp m hm hF R C y)
  have hs : a ⟂ₘ b := finiteBandParts_singular _ _
    (partialRowBandImage_singular R G C (relativeBandComplementFamily_singular P G)) _ _
  have hab : a + b ≤ T y := sum_le_of_measure_singular hs (finiteBandPart_le _ _) (finiteBandPart_le _ _)
  let : IsFiniteMeasure v := isFiniteMeasure_of_le (P y) (finiteBandRest_le _ _)
  have huv : u + v = P y := finiteBandPart_add_rest _ _
  have htot : a univ + b univ = u univ + v univ := by
    apply le_antisymm _ (add_le_add hA hB)
    calc
      _ = (a + b) univ := (Measure.add_apply _ _ _).symm
      _ ≤ T y univ := hab _
      _ = _ := (hMass y).trans ((congrArg (fun ν : Measure X => ν univ) huv).symm.trans
        (Measure.add_apply _ _ _))
  refine ⟨le_antisymm ?_ hA, Measure.eq_of_le_of_measure_univ_eq hab ?_⟩
  · exact (ENNReal.add_le_add_iff_right (measure_ne_top v univ)).mp
      ((add_le_add le_rfl hB).trans_eq htot)
  · exact (Measure.add_apply _ _ _).trans (htot.trans
      ((Measure.add_apply _ _ _).symm.trans
        ((congrArg (fun ν : Measure X => ν univ) huv).trans (hMass y).symm)))

include hp m hm hF hMass in
/-- Abstract relative complements correspond as full projections, on
every finite host test, not merely on the generating rows. -/
theorem arbitrary_source_band_complements (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart (partialRowBandImage R G) μ +
      finiteBandPart (partialRowBandImage R (relativeBandComplementFamily P G)) μ =
      finiteBandPart T μ := by
  let A := partialRowBandImage R G
  let B := partialRowBandImage R (relativeBandComplementFamily P G)
  let U := Sum.elim A B
  have hAU (i) : CountablyGeneratedAC U (A i) := CountablyGeneratedAC.generator U (Sum.inl i)
  have hBU (j) : CountablyGeneratedAC U (B j) := CountablyGeneratedAC.generator U (Sum.inr j)
  have hU (u) : CountablyGeneratedAC T (U u) := by
    cases u with
    | inl i => exact partialRowBandImage_mem R G i
    | inr j => exact partialRowBandImage_mem R _ j
  have hT (y) : CountablyGeneratedAC U (T y) := by
    rw [← (arbitrary_source_band_readout hp m hm hF hMass R G y).2]
    exact ((finiteBandPart_mem A (T y)).of_generators hAU).add
      ((finiteBandPart_mem B (T y)).of_generators hBU)
  have hhs (i j) : A i ⟂ₘ B j :=
    partialRowBandImage_singular R G _ (relativeBandComplementFamily_singular P G) i j
  let hfin (u : PartialRowsInBand P p G ⊕ PartialRowsInBand P p (relativeBandComplementFamily P G)) :
      IsFiniteMeasure (U u) := by
    cases u with
    | inl i => exact partialRowBandImage_isFinite R G i
    | inr j => exact partialRowBandImage_isFinite R _ j
  change finiteBandPart A μ + finiteBandPart B μ = finiteBandPart T μ
  calc
    _ = finiteBandPart U μ :=
      (finiteBandPart_eq_add_of_disjoint_span A B U hAU hBU (CountablyGeneratedAC.generator U) hhs μ).symm
    _ = _ := finiteBandPart_eq_family U T hU hT μ

#print axioms arbitrary_source_band_readout
#print axioms arbitrary_source_band_complements
end Readout
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 160000
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} (hp : Measurable p)

/-- Arbitrary cut geometry in the unmarked branching theorem. -/
noncomputable def unmarkedPartialRowRepresentation
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hm : CutMassReadout (measurablePullbackBase hp) P T) :
    PartialRowRepresentation P T p where
  out A y := partialHostRow P T (p ⁻¹' A.1) y
  below A y := finiteBandPart_le _ _
  commonMeet A y z := partialHostRow_meet_mass hF hs hT hm
    (MeasurableSpace.measurableSet_comap.mpr ⟨A.1,A.2,rfl⟩) y z
  singular A y D z h := by
    let a := p ⁻¹' A.1
    let d := p ⁻¹' D.1
    let b := measurablePullbackBase hp
    have ha : MeasurableSet[b.sigma] a := MeasurableSpace.measurableSet_comap.mpr ⟨A.1,A.2,rfl⟩
    have hd : MeasurableSet[b.sigma] d := MeasurableSpace.measurableSet_comap.mpr ⟨D.1,D.2,rfl⟩
    let u := partialHostRow P T a y
    let v := partialHostRow P T d z
    let w := u ⊓ v
    have hu := finiteBandPart_mem (cutChanges P T a) (T y)
    have hv := finiteBandPart_mem (cutChanges P T d) (T z)
    have hL : w ≤ partialHostRow P T (a ∩ d) y := calc
      _ ≤ finiteBandPart (cutChanges P T d) u :=
        finiteBandPart_greatest _ (hv.mono inf_le_right) inf_le_left
      _ = partialHostRow P T (d ∩ a) y := recoveredCut_intersection hF T hs hd ha (T y)
      _ = _ := congrArg (fun E => partialHostRow P T E y) (inter_comm d a)
    have hR : w ≤ partialHostRow P T (a ∩ d) z := calc
      _ ≤ finiteBandPart (cutChanges P T a) v :=
        finiteBandPart_greatest _ (hu.mono inf_le_left) inf_le_right
      _ = _ := recoveredCut_intersection hF T hs ha hd (T z)
    have hsing := h.mono
      (Measure.restrict_mono_set (P y) (inter_subset_left : a ∩ d ⊆ a))
      (Measure.restrict_mono_set (P z) (inter_subset_right : a ∩ d ⊆ d))
    have hz : ((P y).restrict (a ∩ d) ⊓ (P z).restrict (a ∩ d)) = 0 := hsing.disjoint.eq_bot
    have hmz := (partialHostRow_meet_mass hF hs hT hm (ha.inter hd) y z).trans
      (by rw [hz])
    exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr
      (Measure.measure_univ_eq_zero.mp (le_antisymm
        (((le_inf hL hR) univ).trans_eq hmz) zero_le)))

#print axioms unmarkedPartialRowRepresentation
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X Ω B Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 160000
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B}

/-- A physical marked cut supplies exactly the same row geometry, even on
rank-one patches. This adapter does not use a choice of original decoder. -/
noncomputable def markedPartialRowRepresentation {q : Ω → B}
    (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    (hpm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) :
    PartialRowRepresentation P T p := by
  have hMeet (A : MeasurableBasePatch B) (y z : Y) :
      ((T y).restrict (q ⁻¹' A.1) ⊓ (T z).restrict (q ⁻¹' A.1)) univ =
      ((P y).restrict (p ⁻¹' A.1) ⊓ (P z).restrict (p ⁻¹' A.1)) univ := by
    have hb : MeasurableSet[(measurablePullbackBase hp).sigma] (p ⁻¹' A.1) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A.1,A.2,rfl⟩
    obtain ⟨w,hw⟩ := hF _ hb z y
    have hw' : P w = (P z).restrict (p ⁻¹' A.1) + (P y).restrict (p ⁻¹' A.1ᶜ) := hw
    have ht := hM A.1 A.2 z y w hw'
    have hs : (P y).restrict (p ⁻¹' A.1) + (P y).restrict (p ⁻¹' A.1ᶜ) = P y :=
      Measure.restrict_add_restrict_compl (hp A.2)
    have hts : (T y).restrict (q ⁻¹' A.1) + (T y).restrict (q ⁻¹' A.1ᶜ) = T y :=
      Measure.restrict_add_restrict_compl (hq A.2)
    have hd := (overlapDistance_add_common _ _ _).symm.trans
      ((congrArg₂ overlapDistance hts ht.symm).trans ((hT y w).trans
        ((congrArg₂ overlapDistance hs.symm hw').trans (overlapDistance_add_common _ _ _))))
    have hMass : ((T y).restrict (q ⁻¹' A.1)) univ = ((P y).restrict (p ⁻¹' A.1)) univ := by
      rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,
        ← Measure.map_apply hq A.2, ← Measure.map_apply hp A.2, hqm y, hpm y]
    unfold overlapDistance at hd
    rw [hMass] at hd
    have he := (sub_right_inj.mp hd)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he
  refine ⟨fun A y => (T y).restrict (q ⁻¹' A.1), fun _ _ => Measure.restrict_le_self, hMeet, ?_⟩
  intro A y D z h
  let C : MeasurableBasePatch B := ⟨A.1 ∩ D.1,A.2.inter D.2⟩
  let L := (T y).restrict (q ⁻¹' A.1)
  let U := (T z).restrict (q ⁻¹' D.1)
  let w := L ⊓ U
  have hL : w ≤ (T y).restrict (q ⁻¹' C.1) := by
    have hx : w (q ⁻¹' D.1)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((inf_le_right : w ≤ U) _ |>.trans_eq
        (by simp [U, Measure.restrict_apply' (hq D.2),compl_inter_self]))
    calc
      _ = w.restrict (q ⁻¹' D.1) := by
        have hh := Measure.restrict_add_restrict_compl (μ := w) (hq D.2)
        rw [Measure.restrict_zero_set hx,add_zero] at hh
        exact hh.symm
      _ ≤ L.restrict (q ⁻¹' D.1) := Measure.restrict_mono_measure inf_le_left _
      _ = _ := by rw [Measure.restrict_restrict (hq D.2),inter_comm]; rfl
  have hR : w ≤ (T z).restrict (q ⁻¹' C.1) := by
    have hx : w (q ⁻¹' A.1)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((inf_le_left : w ≤ L) _ |>.trans_eq
        (by simp [L, Measure.restrict_apply' (hq A.2),compl_inter_self]))
    calc
      _ = w.restrict (q ⁻¹' A.1) := by
        have hh := Measure.restrict_add_restrict_compl (μ := w) (hq A.2)
        rw [Measure.restrict_zero_set hx,add_zero] at hh
        exact hh.symm
      _ ≤ U.restrict (q ⁻¹' A.1) := Measure.restrict_mono_measure inf_le_right _
      _ = _ := by rw [Measure.restrict_restrict (hq A.2)]; rfl
  have hSing := h.mono
    (Measure.restrict_mono_set (P y) (preimage_mono (inter_subset_left : C.1 ⊆ A.1)))
    (Measure.restrict_mono_set (P z) (preimage_mono (inter_subset_right : C.1 ⊆ D.1)))
  have hZero : (P y).restrict (p ⁻¹' C.1) ⊓ (P z).restrict (p ⁻¹' C.1) = 0 :=
    hSing.disjoint.eq_bot
  have hZero' : ((T y).restrict (q ⁻¹' C.1) ⊓ (T z).restrict (q ⁻¹' C.1)) univ = 0 :=
    (hMeet C y z).trans (by rw [hZero]; rfl)
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr
    (Measure.measure_univ_eq_zero.mp (le_antisymm (((le_inf hL hR) univ).trans_eq hZero') zero_le)))

#print axioms markedPartialRowRepresentation
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy} {I : Type ui}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option maxHeartbeats 260000

theorem finiteBandPart_zero_iff_singular (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    finiteBandPart G μ = 0 ↔ ∀ i, μ ⟂ₘ G i := by
  refine ⟨?_, finiteBandPart_eq_zero_of_singular G μ⟩
  intro hz i
  have he := finiteBandPart_add_rest G μ
  rw [hz, zero_add] at he
  exact he ▸ finiteBandRest_singular G μ i

/-- A decoder defined by event band projections transfers countable
absolute-continuity control directly, without a simultaneous carrier or
a separate countable-additivity proof for the operator in its input. -/
theorem bandReadout_transfers_control
    {P : Y → Measure X} {T : Y → Measure Ω} (D : PositiveBandArrow T P)
    {K : Set X → Type*} (F : ∀ C, K C → Measure Ω)
    [∀ C i, IsFiniteMeasure (F C i)]
    (hD : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (C : Set X), MeasurableSet C →
      D.map ν C = finiteBandPart (F C) ν univ)
    {J : Type*} (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC U ν) :
    CountablyGeneratedAC (fun j => D.map (U j)) (D.map ν) := by
  obtain ⟨L,hL,hν⟩ := hν
  refine ⟨L,hL,?_⟩
  have : Countable L := hL.to_subtype
  intro C hC
  obtain ⟨A,hCA,hA,hAC⟩ := exists_measurable_superset_of_null hC
  have hU (j : L) : finiteBandPart (F A) (U j) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← hD _ _ hA]
    exact (Measure.le_sum (fun j : L => D.map (U j)) j).absolutelyContinuous hAC
  have hν0 : finiteBandPart (F A) ν = 0 := by
    apply (finiteBandPart_zero_iff_singular _ _).mpr
    intro k
    exact (Measure.MutuallySingular.sum_left.mpr (fun j : L =>
      (finiteBandPart_zero_iff_singular _ _).mp (hU j) k)).mono_ac hν .rfl
  apply measure_mono_null hCA
  rw [hD _ _ hA,hν0]
  simp

section Transfer
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
variable (hm : ∀ y, (P y).map p = m) (hF : ACCompleteLiftFamily P p m)
variable (hMass : ∀ y, T y univ = P y univ)
variable (R : PartialRowRepresentation P T p)
variable (D : PositiveBandArrow T P)
variable (hDrow : ∀ A y, D.map (R.out A y) = (P y).restrict (p ⁻¹' A.1))
variable (hDmass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → D.map ν univ = ν univ)
variable (hDcontrol : ∀ {J : Type (max ub uy)} (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)]
    (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC U ν →
    CountablyGeneratedAC (fun j => D.map (U j)) (D.map ν))

omit [∀ y, IsFiniteMeasure (P y)] in
include hDrow hDcontrol in
theorem abstractBandImage_decoded_mem (G : I → Measure X) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (partialRowBandImage R G) ν) :
    CountablyGeneratedAC G (D.map ν) := by
  apply (hDcontrol (partialRowBandImage R G) ν hν).of_generators
  intro j
  change CountablyGeneratedAC G (D.map (R.out j.1.1 j.1.2))
  rw [hDrow]
  exact j.2

include hp m hm hF hMass hDrow hDcontrol in
/-- Exact intertwining on the generated positive image band; the proof
uses the two complementary band parts, not any global measurable set. -/
theorem arbitrary_source_band_decoder_intertwines (G : I → Measure X)
    [∀ i, IsFiniteMeasure (G i)] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC T ν) :
    letI := D.finite ν hν
    D.map (finiteBandPart (partialRowBandImage R G) ν) = finiteBandPart G (D.map ν) := by
  let A := partialRowBandImage R G
  let B := partialRowBandImage R (relativeBandComplementFamily P G)
  let u := finiteBandPart A ν
  let v := finiteBandPart B ν
  let : IsFiniteMeasure u := isFiniteMeasure_of_le ν (finiteBandPart_le A ν)
  let : IsFiniteMeasure v := isFiniteMeasure_of_le ν (finiteBandPart_le B ν)
  let : IsFiniteMeasure (D.map ν) := D.finite ν hν
  have hs : u + v = ν :=
    (arbitrary_source_band_complements hp m hm hF hMass R G ν).trans
      (finiteBandPart_eq_of_split T (add_zero ν) hν (fun _ => Measure.MutuallySingular.zero_left))
  have hDU : CountablyGeneratedAC G (D.map u) :=
    abstractBandImage_decoded_mem R D hDrow hDcontrol G u (finiteBandPart_mem A ν)
  have hDV : CountablyGeneratedAC (relativeBandComplementFamily P G) (D.map v) :=
    abstractBandImage_decoded_mem R D hDrow hDcontrol _ v (finiteBandPart_mem B ν)
  have he : D.map u + D.map v = D.map ν :=
    (D.add u v).symm.trans (finiteDecoder_congr (D := D.map) _ _ hs)
  exact (finiteBandPart_eq_of_split G he hDU (fun i => hDV.singular_of_each (fun j => j.2.2.2 i))).symm

include hp m hm hF hMass hDrow hDmass hDcontrol in
theorem arbitrary_source_band_image_iff (G : I → Measure X)
    [∀ i, IsFiniteMeasure (G i)] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC T ν) :
    CountablyGeneratedAC (partialRowBandImage R G) ν ↔ CountablyGeneratedAC G (D.map ν) := by
  refine ⟨abstractBandImage_decoded_mem R D hDrow hDcontrol G ν, ?_⟩
  intro hG
  let : IsFiniteMeasure (D.map ν) := D.finite ν hν
  let u := finiteBandPart (partialRowBandImage R G) ν
  have hU : u ≤ ν := finiteBandPart_le _ _
  have hmem : CountablyGeneratedAC (partialRowBandImage R G) u := finiteBandPart_mem _ _
  have hout := hDmass u (hν.mono hU)
  have he : D.map u = D.map ν :=
    (arbitrary_source_band_decoder_intertwines hp m hm hF hMass R D hDrow hDcontrol G ν hν).trans
      (finiteBandPart_eq_of_split G (add_zero _) hG (fun _ => Measure.MutuallySingular.zero_left))
  have hMassEq : u univ = ν univ :=
    hout.symm.trans ((congrArg (fun ν : Measure X => ν univ) he).trans (hDmass ν hν))
  exact Measure.eq_of_le_of_measure_univ_eq hU hMassEq ▸ hmem

#print axioms bandReadout_transfers_control
#print axioms arbitrary_source_band_decoder_intertwines
#print axioms arbitrary_source_band_image_iff

include hp m hm hF hMass hDrow hDmass hDcontrol in
/-- Arbitrary joins, with no countability on the index or the underlying
measurable spaces. Countable control is used only per finite test law. -/
theorem arbitrary_source_band_image_iSup {J : Type*} {K : J → Type*}
    (G : ∀ j, K j → Measure X) [∀ j k, IsFiniteMeasure (G j k)]
    (ν : Measure Ω) [IsFiniteMeasure ν] :
    let U (a : (j : J) × K j) := G a.1 a.2
    let W (a : (j : J) × PartialRowsInBand P p (G j)) := partialRowBandImage R (G a.1) a.2
    CountablyGeneratedAC (partialRowBandImage R U) ν ↔ CountablyGeneratedAC W ν := by
  let U (a : (j : J) × K j) := G a.1 a.2
  let W (a : (j : J) × PartialRowsInBand P p (G j)) := partialRowBandImage R (G a.1) a.2
  let instU (a : (j : J) × K j) : IsFiniteMeasure (U a) := inferInstanceAs (IsFiniteMeasure (G a.1 a.2))
  let instW (a : (j : J) × PartialRowsInBand P p (G j)) : IsFiniteMeasure (W a) :=
    partialRowBandImage_isFinite R _ a.2
  change CountablyGeneratedAC (partialRowBandImage R U) ν ↔ CountablyGeneratedAC W ν
  refine ⟨?_, fun h => h.of_generators fun j =>
    partialRowBandImage_mono R (G j.1) U
      (fun k => CountablyGeneratedAC.generator U ⟨j.1,k⟩) j.2⟩
  intro h
  let b := finiteBandRest W ν
  let : IsFiniteMeasure b := isFiniteMeasure_of_le ν (finiteBandRest_le _ _)
  have hb : CountablyGeneratedAC (partialRowBandImage R U) b := h.mono (finiteBandRest_le _ _)
  have hbT : CountablyGeneratedAC T b := hb.of_generators (partialRowBandImage_mem R U)
  let : IsFiniteMeasure (D.map b) := D.finite b hbT
  have hDU : CountablyGeneratedAC U (D.map b) := abstractBandImage_decoded_mem R D hDrow hDcontrol U b hb
  have hS (j : J) : ∀ k, D.map b ⟂ₘ G j k := by
    have hZ : finiteBandPart (partialRowBandImage R (G j)) b = 0 :=
      finiteBandPart_eq_zero_of_singular _ _ (fun r => finiteBandRest_singular W ν ⟨j,r⟩)
    have he : D.map (finiteBandPart (partialRowBandImage R (G j)) b) = 0 :=
      (finiteDecoder_congr (D := D.map) _ _ hZ).trans D.zero
    exact (finiteBandPart_zero_iff_singular _ _).mp
      ((arbitrary_source_band_decoder_intertwines hp m hm hF hMass R D hDrow hDcontrol (G j) b hbT).symm.trans he)
  have hd := hDU.singular_of_each (fun j => (hS j.1 j.2).symm)
  have hz : D.map b = 0 := (Measure.MutuallySingular.self_iff _).mp hd
  have hb0 : b = 0 := Measure.measure_univ_eq_zero.mp (by
    rw [← hDmass b hbT,hz]; simp)
  have hs := finiteBandPart_add_rest W ν
  change finiteBandPart W ν + b = ν at hs
  rw [hb0, add_zero] at hs
  exact hs ▸ finiteBandPart_mem W ν

#print axioms arbitrary_source_band_image_iSup

end Transfer
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B}
set_option maxHeartbeats 260000

/-- Positive-cone form of the literal complete Boolean embedding.
Bands are identified by their finite positive members and their
projections; the signed band is then determined by total variation. -/
structure CompleteSourceBandCorrespondence (R : PartialRowRepresentation P T p)
    (D : PositiveBandArrow T P) : Prop where
  readout : ∀ {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)] (y : Y),
    finiteBandPart (partialRowBandImage R G) (T y) univ = finiteBandPart G (P y) univ
  complement : ∀ {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)]
    (ν : Measure Ω) [IsFiniteMeasure ν],
    finiteBandPart (partialRowBandImage R G) ν +
      finiteBandPart (partialRowBandImage R (relativeBandComplementFamily P G)) ν =
      finiteBandPart T ν
  intertwine : ∀ {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν),
    letI := D.finite ν hν
    D.map (finiteBandPart (partialRowBandImage R G) ν) = finiteBandPart G (D.map ν)
  iSup : ∀ {J : Type ui} {K : J → Type uk} (G : ∀ j, K j → Measure X)
    [∀ j k, IsFiniteMeasure (G j k)] (ν : Measure Ω) [IsFiniteMeasure ν],
    let U (a : (j : J) × K j) := G a.1 a.2
    let W (a : (j : J) × PartialRowsInBand P p (G j)) := partialRowBandImage R (G a.1) a.2
    CountablyGeneratedAC (partialRowBandImage R U) ν ↔ CountablyGeneratedAC W ν
  reflect : ∀ {J : Type ui} {K : Type uk} (G : J → Measure X) (L : K → Measure X)
    [∀ j, IsFiniteMeasure (G j)] [∀ k, IsFiniteMeasure (L k)]
    (_hG : ∀ j, CountablyGeneratedAC P (G j)),
    (∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      CountablyGeneratedAC (partialRowBandImage R G) ν →
      CountablyGeneratedAC (partialRowBandImage R L) ν) →
    ∀ j, CountablyGeneratedAC L (G j)

theorem complete_source_band_correspondence
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m)
    (hF : ACCompleteLiftFamily P p m) (hMass : ∀ y, T y univ = P y univ)
    (R : PartialRowRepresentation P T p) (D : PositiveBandArrow T P)
    (hDrow : ∀ A y, D.map (R.out A y) = (P y).restrict (p ⁻¹' A.1))
    (hDmass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → D.map ν univ = ν univ)
    (hDcontrol : ∀ {J : Type (max ub uy)} (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)]
      (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC U ν →
      CountablyGeneratedAC (fun j => D.map (U j)) (D.map ν))
    (hSurj : ∀ (r : Measure X) [IsFiniteMeasure r], CountablyGeneratedAC P r →
      ∃ (ν : Measure Ω) (_ : IsFiniteMeasure ν), CountablyGeneratedAC T ν ∧ D.map ν = r) :
    CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk} R D := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro J G _ y
    exact (arbitrary_source_band_readout hp m hm hF hMass R G y).1
  · intro J G _ ν _
    exact arbitrary_source_band_complements hp m hm hF hMass R G ν
  · intro J G _ ν _ hν
    exact arbitrary_source_band_decoder_intertwines hp m hm hF hMass R D hDrow hDcontrol G ν hν
  · intro J K G _ ν _
    exact arbitrary_source_band_image_iSup hp m hm hF hMass R D hDrow hDmass hDcontrol G ν
  · intro J K G L _ _ hG h j
    obtain ⟨ν,hfin,hν,he⟩ := hSurj (G j) (hG j)
    have hGj : CountablyGeneratedAC G (D.map ν) := he.symm ▸ CountablyGeneratedAC.generator G j
    have hΦ := (arbitrary_source_band_image_iff hp m hm hF hMass R D hDrow hDmass hDcontrol G ν hν).mpr hGj
    exact he ▸ abstractBandImage_decoded_mem R D hDrow hDcontrol L ν (h ν hΦ)

/-- The exact unmarked Chapter 11 hypotheses imply the full abstract-band
correspondence, with the already checked original-event decoder and section. -/
theorem original_abstract_source_band_correspondence_unmarked
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m)
    (hFull : ACCompleteLiftFamily P p m) (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ) :
    ∃ (D : PositiveBandArrow T P),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map ∧
      CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk}
        (unmarkedPartialRowRepresentation hp hF
          (complementaryCutSingular_of_isometry hF T hT) hT
          (cutMassReadout_of_branching_isometry hF T hT hMass
            (measurablePullbackBase_common_marginal hp m hm) hs)) D := by
  let b := measurablePullbackBase hp
  let hc := complementaryCutSingular_of_isometry hF T hT
  let hr := cutMassReadout_of_branching_isometry hF T hT hMass
    (measurablePullbackBase_common_marginal hp m hm) hs
  let hw := eventOverlapWitness_of_ACCompleteLiftFamily P hp m hm hFull
  let R := unmarkedPartialRowRepresentation hp hF hc hT hr
  let S : Set (SupportedPartialRow b P univ) := ∅
  obtain ⟨D₀,F₀,hD,hI⟩ := original_positive_section_of_branching_isometry
    P hp m hm hFull hF hs T hT hMass S (by simp [S]) (by simp [S])
  let D : PositiveBandArrow T P :=
    ⟨D₀, fun ν _ _ => originalDecoder_isFiniteMeasure hD ν, hD.sourceBand, hD.add, hD.smul⟩
  refine ⟨D,hD,complete_source_band_correspondence hp m hm hFull hMass R D ?_ hD.imageMass ?_ ?_⟩
  · intro A y
    have hA : MeasurableSet[b.sigma] (p ⁻¹' A.1) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A.1,A.2,rfl⟩
    have hEq : recoveredBandProjection (eventBandReadoutFamily b P T (p ⁻¹' A.1)) (T y) = R.out A y := by
      have hfam : eventBandReadoutFamily b P T (p ⁻¹' A.1) = eventBandGenerators b P T (p ⁻¹' A.1) :=
        funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
      rw [hfam, recoveredBandProjection_eq]
      exact originalEventBand_eq_baseCut hF hc hT hr hMass hw hA (T y)
    exact (finiteDecoder_congr (D := D₀) _ _ hEq.symm).trans
      ((hD.restrict (T y) (hp A.2)).trans (congrArg (fun u : Measure X => u.restrict (p ⁻¹' A.1)) (hD.recover y)))
  · intro J U _ ν _ hν
    let inst (C : Set X) (i : SupportedPartialRow b P C) :
        IsFiniteMeasure (eventBandReadoutFamily b P T C i) := recoveredBandProjection_isFiniteMeasure _ _
    refine bandReadout_transfers_control D (fun C => eventBandReadoutFamily b P T C) ?_ U ν hν
    intro η _ C hC
    exact (hD.readout η hC).trans
      (congrArg (fun u : Measure Ω => u univ) (recoveredBandProjection_eq _ _))
  · intro u _ hu
    let := hI.finite u hu
    exact ⟨F₀ u, inferInstance, hI.image u hu, hI.recover u hu⟩

#print axioms complete_source_band_correspondence
#print axioms original_abstract_source_band_correspondence_unmarked
end InvariantsAndUniversality.MeasureGeometry


namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q)
variable {D : PositiveBandArrow T P} (hD : MarkedPositiveArrowDecoder P T p q D)
set_option maxHeartbeats 300000

include hp hq hD in
theorem markedPositiveArrow_map_ac {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hv : CountablyGeneratedAC T v) (hu : u ≪ v) : D.map u ≪ D.map v := by
  let f := u.rnDeriv v
  let C (n : ℕ) := {x | f x ≤ (↑(n + 1) : ℝ≥0∞)}
  let A (n : ℕ) := disjointed C n
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_le (Measure.measurable_rnDeriv u v) measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed hC n
  have hcover : ∀ᵐ x ∂u, x ∈ ⋃ n, A n := by
    rw [show (⋃ n, A n) = ⋃ n, C n from iUnion_disjointed]
    filter_upwards [hu.ae_le (Measure.rnDeriv_lt_top u v)] with x hx
    apply mem_iUnion.mpr
    by_contra! hh
    have hz : (∞ : ℝ≥0∞) ≤ f x := by
      rw [← ENNReal.iSup_natCast]
      apply iSup_le
      intro n
      exact (show (↑n : ℝ≥0∞) ≤ ↑(n+1) from by exact_mod_cast Nat.le_succ n).trans
        (le_of_not_ge (show ¬ f x ≤ (↑(n+1) : ℝ≥0∞) from hh n))
    exact (not_lt_of_ge hz) hx
  let w (n : ℕ) := u.restrict (A n)
  have hs : Measure.sum w = u := (Measure.restrict_iUnion (disjoint_disjointed C) hA).symm.trans
    (Measure.restrict_eq_self_of_ae_mem hcover)
  let : IsFiniteMeasure (Measure.sum w) := by rw [hs]; infer_instance
  have hSum : CountablyGeneratedAC T (Measure.sum w) := hs ▸ hv.trans_ac hu
  have hN (n : ℕ) : D.map (w n) ≪ D.map v := by
    let c : ℝ≥0 := ↑(n + 1)
    have hm : v.withDensity f = u := Measure.withDensity_rnDeriv_eq u v hu
    have hW : w n ≤ c • v := by
      change u.restrict (A n) ≤ c • v
      rw [← hm,restrict_withDensity (hA n)]
      have hle : (v.restrict (A n)).withDensity f ≤
          (v.restrict (A n)).withDensity (fun _ => (c : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (μ := v) (hA n)] with x hx
        have ht := (disjointed_le C n) hx
        change f x ≤ (↑(n + 1) : ℝ≥0∞) at ht
        simpa only [c,ENNReal.coe_natCast] using ht
      refine hle.trans ?_
      rw [withDensity_const]
      exact smul_le_smul_left (c : ℝ≥0∞) Measure.restrict_le_self
    exact ((D.le_map hW).trans_eq (D.smul c v)).absolutelyContinuous.trans
      ((Measure.AbsolutelyContinuous.refl _).smul_left (c : ℝ≥0∞))
  have he := (finiteDecoder_congr (D := D.map) _ _ hs.symm).trans (hD.map_sum hp hq w hSum)
  exact he.symm ▸ Measure.absolutelyContinuous_sum_left hN

include hp hq hD in
theorem markedPositiveArrow_transfers_control_on_band {J : Type*}
    (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)] (hU : ∀ j, CountablyGeneratedAC T (U j))
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC U ν) :
    CountablyGeneratedAC (fun j => D.map (U j)) (D.map ν) := by
  obtain ⟨w,hw,hPieces⟩ := generatedAC_principal_pieces U ν hν
  let : IsFiniteMeasure (Measure.sum w) := by rw [hw]; infer_instance
  let : ∀ n, IsFiniteMeasure (w n) :=
    fun n => isFiniteMeasure_of_le (Measure.sum w) (Measure.le_sum w n)
  have hm : CountablyGeneratedAC T (Measure.sum w) := hw ▸ hν.of_generators hU
  have hN (n : ℕ) : CountablyGeneratedAC (fun j => D.map (U j)) (D.map (w n)) := by
    rcases hPieces n with hz | ⟨j,hj⟩
    · have he := (finiteDecoder_congr (D := D.map) _ _ hz).trans D.zero
      exact he.symm ▸ CountablyGeneratedAC.zero _
    · exact (CountablyGeneratedAC.generator (fun j => D.map (U j)) j).trans_ac
        (markedPositiveArrow_map_ac hp hq hD (hU j) hj)
  have he := (finiteDecoder_congr (D := D.map) _ _ hw.symm).trans (hD.map_sum hp hq w hm)
  exact he.symm ▸ CountablyGeneratedAC.sum hN

/-- Projection to the image band can be made on both the test and its
countable controlling laws; the discarded remainders are singular. -/
theorem finiteBandPart_transfers_control {J : Type*}
    (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC U ν) :
    CountablyGeneratedAC (fun j => finiteBandPart T (U j)) (finiteBandPart T ν) := by
  obtain ⟨L,hL,hν⟩ := hν
  let : Countable L := hL.to_subtype
  refine ⟨L,hL,?_⟩
  intro E hE
  obtain ⟨A,hEA,hA,h0⟩ := exists_measurable_superset_of_null hE
  let w := (finiteBandPart T ν).restrict A
  have hW : CountablyGeneratedAC T w := (finiteBandPart_mem T ν).mono Measure.restrict_le_self
  have hs (j : L) : w ⟂ₘ U j := by
    have hj := (Measure.le_sum (fun j : L => finiteBandPart T (U j)) j).absolutelyContinuous h0
    have hx : w ⟂ₘ finiteBandPart T (U j) := by
      refine ⟨Aᶜ,hA.compl,?_,by simpa using hj⟩
      simp [w,Measure.restrict_apply' hA,compl_inter_self]
    have hy : w ⟂ₘ finiteBandRest T (U j) :=
      hW.singular_of_each (fun y => (finiteBandRest_singular T (U j) y).symm)
    exact (finiteBandPart_add_rest T (U j)) ▸ hx.add_right hy
  have hWAC : w ≪ Measure.sum (fun j : L => U j) :=
    (Measure.restrict_le_self.trans (finiteBandPart_le T ν)).absolutelyContinuous.trans hν
  have hz : w = 0 := (Measure.MutuallySingular.self_iff _).mp
    ((Measure.MutuallySingular.sum_right.mpr hs).mono_ac .rfl hWAC)
  apply measure_mono_null hEA
  rw [← Measure.restrict_apply_univ A, show (finiteBandPart T ν).restrict A = w from rfl,hz]
  simp

include hp hq in
theorem markedBandPositiveDecoder_toArrow_transfers_control
    (D₀ : MarkedBandPositiveDecoder P T p q) {J : Type*}
    (U : J → Measure Ω) [∀ j, IsFiniteMeasure (U j)]
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC U ν) :
    CountablyGeneratedAC (fun j => D₀.toArrow.map (U j)) (D₀.toArrow.map ν) := by
  let V (j : J) := finiteBandPart T (U j)
  let ζ := finiteBandPart T ν
  have h := markedPositiveArrow_transfers_control_on_band hp hq D₀.toArrow_is_marked
    V (fun j => finiteBandPart_mem T (U j)) ζ (finiteBandPart_transfers_control U ν hν)
  have he (j : J) : D₀.toArrow.map (V j) = D₀.toArrow.map (U j) :=
    D₀.toArrow_agrees (V j) (finiteBandPart_mem T (U j))
  have hz : D₀.toArrow.map ζ = D₀.toArrow.map ν := D₀.toArrow_agrees ζ (finiteBandPart_mem T ν)
  rw [← hz, ← funext he]
  exact h

#print axioms markedBandPositiveDecoder_toArrow_transfers_control
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {q : Ω → B}
set_option maxHeartbeats 300000

/-- Exact arbitrary-rank marked correspondence for the actual stitched
decoder; no kernel, global carrier or hidden finite-rank assumption. -/
theorem original_abstract_source_band_correspondence_marked
    [Nonempty Y] (hp : Measurable p) (hq : Measurable q) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) (y₀ : Y) :
    ∃ (D : MarkedBandPositiveDecoder P T p q),
      CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk}
        (markedPartialRowRepresentation hp hq m hm hqm hF hM hT) D.toArrow := by
  obtain ⟨D₀,I,E,hD,hI,hE,SI,hS⟩ :=
    original_marked_global_decoder_section_stitch P T hp hq m hm hqm hFull hF hM hT y₀
  let D : MarkedBandPositiveDecoder P T p q :=
    ⟨fun ν _ _ => D₀ ν, hD.finite hp hq, hD.mem, fun u v _ _ _ _ => hD.add u v,
      fun c u _ _ => hD.smul c u, hD.row, hD.base⟩
  let R := markedPartialRowRepresentation hp hq m hm hqm hF hM hT
  have hMass (y : Y) : T y univ = P y univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ, Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using congrArg (fun σ : Measure B => σ univ) ((hqm y).trans (hm y).symm)
  refine ⟨D,complete_source_band_correspondence hp m hm (hFull.acComplete hp) hMass R D.toArrow ?_
    (D.toArrow_is_marked.mass hp hq) (markedBandPositiveDecoder_toArrow_transfers_control hp hq D) ?_⟩
  · intro A y
    exact markedDecoder_physical_partial hp hq m hqm D.toArrow_is_marked y A.2
  · intro r _ hr
    let := hI.finite r hr
    have hIR := hI.image r hr
    exact ⟨I r,inferInstance,hIR,(D.toArrow_agrees _ hIR).trans (hI.recover r hr)⟩

#print axioms original_abstract_source_band_correspondence_marked
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] {p : X → B}
set_option maxHeartbeats 220000

/-- Native signed band projection, obtained from the finite-measure band
part by the already checked Jordan extension, not a new spatial cut. -/
noncomputable def sourceBandProjectionArrow {Z I J : Type*} [MeasurableSpace Z]
    (U : I → Measure Z) (G : J → Measure Z) [∀ j, IsFiniteMeasure (G j)] :
    PositiveBandArrow U U where
  map := finiteBandPart G
  finite := fun μ _ _ => isFiniteMeasure_of_le μ (finiteBandPart_le G μ)
  mem := fun μ _ hμ => hμ.mono (finiteBandPart_le G μ)
  add := finiteBandPart_add G
  smul := fun c μ _ => finiteBandPart_smul_nnreal G μ c

theorem signedArrow_comp_on_positive {J K L X₀ X₁ X₂ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {G : J → Measure X₀} {H : K → Measure X₁} {V : L → Measure X₂}
    (A : PositiveBandArrow G H) (B₀ : PositiveBandArrow H V)
    (u : Measure X₀) [IsFiniteMeasure u] (hu : CountablyGeneratedAC G u) :
    letI := A.finite u hu
    letI := B₀.finite (A.map u) (A.mem u hu)
    (B₀.toSignedLinear (A.toSignedLinear ⟨u.toSignedMeasure,signed_toSignedMeasure_mem G u hu⟩)).1 =
      (B₀.map (A.map u)).toSignedMeasure := by
  let := A.finite u hu
  have he : A.toSignedLinear ⟨u.toSignedMeasure,signed_toSignedMeasure_mem G u hu⟩ =
      ⟨(A.map u).toSignedMeasure,signed_toSignedMeasure_mem H _ (A.mem u hu)⟩ :=
    Subtype.ext (A.signedVal_positive u hu)
  rw [he]
  exact B₀.signedVal_positive _ (A.mem u hu)

/-- The displayed (D P_{Phi V}=P_V D) identity also holds as equality
of native real-linear operators on the full signed image band. -/
theorem CompleteSourceBandCorrespondence.signed_intertwine
    {R : PartialRowRepresentation P T p} {D : PositiveBandArrow T P}
    (h : CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk} R D)
    {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)] :
    D.toSignedLinear.comp (sourceBandProjectionArrow T (partialRowBandImage R G)).toSignedLinear =
      (sourceBandProjectionArrow P G).toSignedLinear.comp D.toSignedLinear := by
  apply signedBand_linear_eq_of_positive T P
  intro u _ hu
  apply Subtype.ext
  let := D.finite u hu
  let := D.finite (finiteBandPart (partialRowBandImage R G) u)
    (hu.mono (finiteBandPart_le (partialRowBandImage R G) u))
  exact (signedArrow_comp_on_positive (sourceBandProjectionArrow T (partialRowBandImage R G)) D u hu).trans
    ((finite_signed_conversion_congr (h.intertwine G u hu)).trans
      (signedArrow_comp_on_positive D (sourceBandProjectionArrow P G) u hu).symm)

#print axioms CompleteSourceBandCorrespondence.signed_intertwine
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 300000
variable {X Ω B : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]

/-- Concrete measure algebra: a measurable event is represented by its
restriction of the whole law. This representation identifies exactly a.e.
equal events, not just events of the same mass. -/
abbrev EventMeasureAlgebra (μ : Measure X) :=
  {u : Measure X // ∃ A : Set X, MeasurableSet A ∧ u = μ.restrict A}

noncomputable def EventMeasureAlgebra.ofSet (μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    EventMeasureAlgebra μ := ⟨μ.restrict A,A,hA,rfl⟩

theorem restrict_le_iff_event_aeLE (μ : Measure X) {A C : Set X}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    μ.restrict A ≤ μ.restrict C ↔ A ≤ᵐ[μ] C := by
  refine ⟨?_,Measure.restrict_mono_ae⟩
  intro h
  have e := h (A \ C)
  rw [Measure.restrict_apply' hA,Measure.restrict_apply' hC] at e
  have h₁ : (A \ C) ∩ A = A \ C := inter_eq_left.mpr sdiff_subset
  have h₂ : (A \ C) ∩ C = ∅ := by ext x; simp
  rw [h₁,h₂,measure_empty] at e
  change ∀ᵐ x ∂μ, x ∈ A → x ∈ C
  rw [ae_iff]
  have he : {x | ¬ (x ∈ A → x ∈ C)} = A \ C := by
    ext x; change (¬ (x ∈ A → x ∈ C)) ↔ (x ∈ A ∧ x ∉ C); tauto
  rw [he]
  exact nonpos_iff_eq_zero.mp e

theorem EventMeasureAlgebra.ofSet_eq_iff (μ : Measure X) {A C : Set X}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ofSet μ hA = ofSet μ hC ↔ A =ᵐ[μ] C := by
  refine ⟨?_, fun e => Subtype.ext (Measure.restrict_congr_set e)⟩
  intro e
  have he : μ.restrict A = μ.restrict C := congrArg Subtype.val e
  have hf := (restrict_le_iff_event_aeLE μ hA hC).mp he.le
  have hg := (restrict_le_iff_event_aeLE μ hC hA).mp he.ge
  filter_upwards [hf,hg] with x h₁ h₂
  exact propext ⟨h₁,h₂⟩

theorem EventMeasureAlgebra.allSup (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set (EventMeasureAlgebra μ)) : ∃ u, IsLUB s u := by
  classical
  choose A hA hEq using fun i : s => i.val.property
  obtain ⟨J,hJ,hcover⟩ := finiteMeasure_countable_essential_cover μ A hA
  let : Countable J := hJ.to_subtype
  let U := ⋃ j : J, A j.1
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun j : J => hA j.1)
  refine ⟨ofSet μ hU,?_,?_⟩
  · intro a ha
    let i : s := ⟨a,ha⟩
    change a.1 ≤ μ.restrict U
    rw [show a.1 = μ.restrict (A i) from hEq i]
    apply Measure.restrict_mono_ae
    change ∀ᵐ x ∂μ, x ∈ A i → x ∈ U
    rw [ae_iff]
    have he : {x | ¬ (x ∈ A i → x ∈ U)} = A i \ U := by
      ext x; change (¬ (x ∈ A i → x ∈ U)) ↔ (x ∈ A i ∧ x ∉ U); tauto
    rw [he]
    exact hcover i
  · intro v hv
    obtain ⟨V,hV,hvEq⟩ := v.property
    change μ.restrict U ≤ v.1
    rw [hvEq]
    apply Measure.restrict_mono_ae
    have hu (j : J) : A j.1 ≤ᵐ[μ] V := by
      have he : j.1.val.1 ≤ v.1 := hv j.1.2
      rw [hEq j.1,hvEq] at he
      exact (restrict_le_iff_event_aeLE μ (hA _) hV).mp he
    filter_upwards [ae_all_iff.mpr hu] with x hx hxu
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxu
    exact hx j hxj

noncomputable instance (μ : Measure X) [IsFiniteMeasure μ] :
    CompleteLattice (EventMeasureAlgebra μ) :=
  letI : SupSet (EventMeasureAlgebra μ) := ⟨fun s => Classical.choose (EventMeasureAlgebra.allSup μ s)⟩
  completeLatticeOfSup _ (fun s => Classical.choose_spec (EventMeasureAlgebra.allSup μ s))

/-- Choose a representative only for an already given quotient element. -/
noncomputable def EventMeasureAlgebra.rep {μ : Measure X} (u : EventMeasureAlgebra μ) : Set X :=
  Classical.choose u.property

theorem EventMeasureAlgebra.rep_measurable {μ : Measure X} (u : EventMeasureAlgebra μ) :
    MeasurableSet (EventMeasureAlgebra.rep u) := (Classical.choose_spec u.property).1

theorem EventMeasureAlgebra.rep_restrict {μ : Measure X} (u : EventMeasureAlgebra μ) :
    u.1 = μ.restrict (EventMeasureAlgebra.rep u) := (Classical.choose_spec u.property).2

/-- Event pullback, on concrete measure-algebra representatives. -/
noncomputable def measureAlgebraPullback {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) : EventMeasureAlgebra (ρ.map p) →o EventMeasureAlgebra ρ where
  toFun u := EventMeasureAlgebra.ofSet ρ (hp (EventMeasureAlgebra.rep_measurable u))
  monotone' := by
    intro u v huv
    change u.1 ≤ v.1 at huv
    rw [EventMeasureAlgebra.rep_restrict u, EventMeasureAlgebra.rep_restrict v] at huv
    exact Measure.restrict_mono_ae (ae_of_ae_map hp.aemeasurable
      ((restrict_le_iff_event_aeLE (ρ.map p) (EventMeasureAlgebra.rep_measurable u)
        (EventMeasureAlgebra.rep_measurable v)).mp huv))

theorem measureAlgebraPullback_ofSet {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) {A : Set X} (hA : MeasurableSet A) :
    measureAlgebraPullback hp ρ (EventMeasureAlgebra.ofSet (ρ.map p) hA) =
      EventMeasureAlgebra.ofSet ρ (hp hA) := by
  let u := EventMeasureAlgebra.ofSet (ρ.map p) hA
  let C := EventMeasureAlgebra.rep u
  have hC := EventMeasureAlgebra.rep_measurable u
  have he := EventMeasureAlgebra.rep_restrict u
  have hea := (EventMeasureAlgebra.ofSet_eq_iff (ρ.map p) hA hC).mp (Subtype.ext he)
  change EventMeasureAlgebra.ofSet ρ (hp hC) = EventMeasureAlgebra.ofSet ρ (hp hA)
  exact (EventMeasureAlgebra.ofSet_eq_iff ρ (hp hC) (hp hA)).mpr
    (ae_of_ae_map hp.aemeasurable hea.symm)

theorem measureAlgebraPullback_to_base {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) (u : EventMeasureAlgebra (ρ.map p)) :
    (measureAlgebraPullback hp ρ u).1.map p = u.1 := by
  obtain ⟨A,hA,he⟩ := u.property
  have hu : u = EventMeasureAlgebra.ofSet (ρ.map p) hA := Subtype.ext he
  rw [hu,measureAlgebraPullback_ofSet hp ρ hA]
  exact (Measure.restrict_map hp hA).symm

theorem measureAlgebraPullback_le_iff {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) (u v : EventMeasureAlgebra (ρ.map p)) :
    measureAlgebraPullback hp ρ u ≤ measureAlgebraPullback hp ρ v ↔ u ≤ v := by
  refine ⟨?_,fun h => (measureAlgebraPullback hp ρ).monotone h⟩
  intro h
  have h' : (measureAlgebraPullback hp ρ u).1 ≤ (measureAlgebraPullback hp ρ v).1 := h
  have he := Measure.map_mono h' hp
  rwa [measureAlgebraPullback_to_base hp ρ u,measureAlgebraPullback_to_base hp ρ v] at he

#print axioms EventMeasureAlgebra.allSup
#print axioms measureAlgebraPullback_le_iff
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 280000
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

namespace EventMeasureAlgebra
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem ofSet_sup {A C : Set X} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ofSet μ hA ⊔ ofSet μ hC = ofSet μ (hA.union hC) := by
  refine le_antisymm (sup_le (Measure.restrict_mono_set _ subset_union_left)
    (Measure.restrict_mono_set _ subset_union_right)) ?_
  let s := ofSet μ hA ⊔ ofSet μ hC
  obtain ⟨E,hE,he⟩ := s.property
  change μ.restrict (A ∪ C) ≤ s.1
  rw [he]
  apply Measure.restrict_mono_ae
  have ha : μ.restrict A ≤ s.1 := show ofSet μ hA ≤ s from le_sup_left
  have hc : μ.restrict C ≤ s.1 := show ofSet μ hC ≤ s from le_sup_right
  rw [he] at ha hc
  filter_upwards [(restrict_le_iff_event_aeLE μ hA hE).mp ha,
    (restrict_le_iff_event_aeLE μ hC hE).mp hc] with x ha hc h
  exact h.elim ha hc

theorem ofSet_inf {A C : Set X} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    ofSet μ hA ⊓ ofSet μ hC = ofSet μ (hA.inter hC) := by
  have hleft : ofSet μ (hA.inter hC) ≤ ofSet μ hA :=
    Measure.restrict_mono_set _ inter_subset_left
  have hright : ofSet μ (hA.inter hC) ≤ ofSet μ hC :=
    Measure.restrict_mono_set _ inter_subset_right
  apply le_antisymm _ (le_inf hleft hright)
  let s := ofSet μ hA ⊓ ofSet μ hC
  obtain ⟨E,hE,he⟩ := s.property
  change s.1 ≤ μ.restrict (A ∩ C)
  rw [he]
  apply Measure.restrict_mono_ae
  have ha : s.1 ≤ μ.restrict A := show s ≤ ofSet μ hA from inf_le_left
  have hc : s.1 ≤ μ.restrict C := show s ≤ ofSet μ hC from inf_le_right
  rw [he] at ha hc
  filter_upwards [(restrict_le_iff_event_aeLE μ hE hA).mp ha,
    (restrict_le_iff_event_aeLE μ hE hC).mp hc] with x ha hc h
  exact ⟨ha h,hc h⟩

theorem ofSet_top : ofSet μ MeasurableSet.univ = ⊤ := by
  apply le_antisymm le_top
  obtain ⟨E,hE,he⟩ := (⊤ : EventMeasureAlgebra μ).property
  change (⊤ : EventMeasureAlgebra μ).1 ≤ μ.restrict univ
  rw [he,Measure.restrict_univ]
  exact Measure.restrict_le_self

theorem ofSet_bot : ofSet μ MeasurableSet.empty = ⊥ := by
  apply le_antisymm _ bot_le
  change μ.restrict ∅ ≤ (⊥ : EventMeasureAlgebra μ).1
  rw [Measure.restrict_empty]
  exact Measure.zero_le _

noncomputable def notEvent (u : EventMeasureAlgebra μ) : EventMeasureAlgebra μ :=
  ofSet μ (rep_measurable u).compl

omit [IsFiniteMeasure μ] in
theorem notEvent_ofSet {A : Set X} (hA : MeasurableSet A) :
    notEvent μ (ofSet μ hA) = ofSet μ hA.compl := by
  let u := ofSet μ hA
  have hr := rep_restrict u
  have he := (ofSet_eq_iff μ hA (rep_measurable u)).mp (Subtype.ext hr)
  exact (ofSet_eq_iff μ (rep_measurable u).compl hA.compl).mpr
    (he.symm.mono (fun _ h => propext (not_congr (iff_of_eq h))))

/-- Its arbitrary joins and the event Boolean operations together give
the usual complete measure algebra on an arbitrary measurable space. -/
@[instance_reducible] noncomputable def booleanAlgebra : BooleanAlgebra (EventMeasureAlgebra μ) where
  __ := (inferInstance : CompleteLattice (EventMeasureAlgebra μ))
  compl := notEvent μ
  le_sup_inf := by
    intro u v w
    obtain ⟨A,hA,ha⟩ := u.property
    obtain ⟨C,hC,hc⟩ := v.property
    obtain ⟨E,hE,he⟩ := w.property
    rw [show u = ofSet μ hA from Subtype.ext ha, show v = ofSet μ hC from Subtype.ext hc,
      show w = ofSet μ hE from Subtype.ext he, ofSet_sup,ofSet_sup,ofSet_inf,ofSet_inf,ofSet_sup]
    exact Measure.restrict_mono_set μ (by
      intro x h
      simp only [mem_inter_iff,mem_union] at h ⊢
      tauto)
  inf_compl_le_bot := by
    intro u
    obtain ⟨A,hA,ha⟩ := u.property
    change u ⊓ notEvent μ u ≤ ⊥
    rw [show u = ofSet μ hA from Subtype.ext ha,notEvent_ofSet,ofSet_inf,
      show ofSet μ (hA.inter hA.compl) = ofSet μ MeasurableSet.empty from
        Subtype.ext (congrArg (fun C => μ.restrict C) (inter_compl_self A)),ofSet_bot]
  top_le_sup_compl := by
    intro u
    obtain ⟨A,hA,ha⟩ := u.property
    change ⊤ ≤ u ⊔ notEvent μ u
    rw [show u = ofSet μ hA from Subtype.ext ha,notEvent_ofSet,ofSet_sup,
      show ofSet μ (hA.union hA.compl) = ofSet μ MeasurableSet.univ from
        Subtype.ext (congrArg (fun C => μ.restrict C) (union_compl_self A)),ofSet_top]
noncomputable instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (EventMeasureAlgebra μ) where
  __ := (inferInstance : CompleteLattice (EventMeasureAlgebra μ))
  __ := booleanAlgebra μ
end EventMeasureAlgebra

theorem measureAlgebraPullback_complement {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (u : EventMeasureAlgebra (ρ.map p)) :
    measureAlgebraPullback hp ρ uᶜ = (measureAlgebraPullback hp ρ u)ᶜ := by
  obtain ⟨A,hA,he⟩ := u.property
  change measureAlgebraPullback hp ρ (EventMeasureAlgebra.notEvent (ρ.map p) u) =
      EventMeasureAlgebra.notEvent ρ (measureAlgebraPullback hp ρ u)
  rw [show u = EventMeasureAlgebra.ofSet (ρ.map p) hA from Subtype.ext he,
    EventMeasureAlgebra.notEvent_ofSet,measureAlgebraPullback_ofSet hp ρ hA,
    EventMeasureAlgebra.notEvent_ofSet,measureAlgebraPullback_ofSet hp ρ hA.compl]

#print axioms EventMeasureAlgebra.instCompleteBooleanAlgebra
#print axioms measureAlgebraPullback_complement
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions
set_option maxHeartbeats 220000
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]

theorem measureAlgebraPullback_surjective_iff_eventTrace {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) : Function.Surjective (measureAlgebraPullback hp ρ) ↔ EventTrace p ρ := by
  refine ⟨?_,?_⟩
  · intro hs C hC
    obtain ⟨u,hu⟩ := hs (EventMeasureAlgebra.ofSet ρ hC)
    let A := EventMeasureAlgebra.rep u
    have hA : MeasurableSet A := EventMeasureAlgebra.rep_measurable u
    change EventMeasureAlgebra.ofSet ρ (hp hA) = EventMeasureAlgebra.ofSet ρ hC at hu
    exact ⟨A,hA,((EventMeasureAlgebra.ofSet_eq_iff ρ (hp hA) hC).mp hu).symm⟩
  · intro h v
    obtain ⟨C,hC,hv⟩ := v.property
    obtain ⟨A,hA,he⟩ := h C hC
    refine ⟨EventMeasureAlgebra.ofSet (ρ.map p) hA,?_⟩
    rw [measureAlgebraPullback_ofSet hp ρ hA]
    exact Subtype.ext ((Measure.restrict_congr_set he).symm.trans hv.symm)

/-- The onto map on all measurable event classes; it is an order
isomorphism, so it preserves all existing meets and joins. -/
noncomputable def measureAlgebraIso_of_eventTrace {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) (h : EventTrace p ρ) :
    EventMeasureAlgebra (ρ.map p) ≃o EventMeasureAlgebra ρ :=
  OrderIso.ofSurjective
    ⟨⟨measureAlgebraPullback hp ρ,
      fun a b h => le_antisymm ((measureAlgebraPullback_le_iff hp ρ a b).mp h.le)
        ((measureAlgebraPullback_le_iff hp ρ b a).mp h.ge)⟩,
      fun {a b} => measureAlgebraPullback_le_iff hp ρ a b⟩
    ((measureAlgebraPullback_surjective_iff_eventTrace hp ρ).mpr h)

theorem measureAlgebraPullback_mass {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) (u : EventMeasureAlgebra (ρ.map p)) :
    (measureAlgebraPullback hp ρ u).1 univ = u.1 univ := by
  rw [← measureAlgebraPullback_to_base hp ρ u,Measure.map_apply hp MeasurableSet.univ,preimage_univ]

theorem measureAlgebraIso_mass {p : Ω → X} (hp : Measurable p)
    (ρ : Measure Ω) (h : EventTrace p ρ) (u : EventMeasureAlgebra (ρ.map p)) :
    (measureAlgebraIso_of_eventTrace hp ρ h u).1 univ = u.1 univ :=
  measureAlgebraPullback_mass hp ρ u

/-- The actual Concentration Lemma's extreme branch, on the whole
measure algebra, with the same arbitrary measurable and AC-full scope. -/
theorem concentration_extreme_measureAlgebra {P : Y → Measure Ω}
    (p : Ω → X) (hp : Measurable p) (m : Measure X) (hm : ∀ y, (P y).map p = m)
    (hFull : ACCompleteLiftFamily P p m) (y : Y) [IsFiniteMeasure (P y)] :
    AffineExtremeLift (Set.range P) (P y) ↔ Function.Surjective (measureAlgebraPullback hp (P y)) := by
  have h1 : ∀ v ∈ Set.range P, v.map p = (P y).map p := by
    rintro _ ⟨z,rfl⟩
    exact (hm z).trans (hm y).symm
  have h2 : SameMarginalACSaturatedAt p (Set.range P) (P y) := by
    intro ν hν hn
    exact hFull y ν hν (hn.trans (hm y))
  exact (affineExtremeLift_iff_eventTrace p hp (Set.range P) (P y) h1 h2).trans
    (measureAlgebraPullback_surjective_iff_eventTrace hp (P y)).symm

#print axioms concentration_extreme_measureAlgebra
#print axioms measureAlgebraIso_of_eventTrace
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] {p : X → B}
set_option maxHeartbeats 260000

/-- If two projectors agree on one finite reference, they agree on its
entire principal band; compare only its two relative carriers. -/
theorem finiteBandPart_same_on_principal {J K : Type*}
    (G : J → Measure Ω) (L : K → Measure Ω) [∀ j, IsFiniteMeasure (G j)]
    [∀ k, IsFiniteMeasure (L k)] (ρ η : Measure Ω)
    [IsFiniteMeasure ρ] [IsFiniteMeasure η] (hη : η ≪ ρ)
    (he : finiteBandPart G ρ = finiteBandPart L ρ) :
    finiteBandPart G η = finiteBandPart L η := by
  have ha : bandCarrier G ρ =ᵐ[ρ] bandCarrier L ρ :=
    (EventMeasureAlgebra.ofSet_eq_iff ρ (bandCarrier_measurable G ρ) (bandCarrier_measurable L ρ)).mp
      (Subtype.ext he)
  exact (finiteBandPart_eq_restrict_of_ac G hη).trans
    ((Measure.restrict_congr_set (hη.ae_le ha)).trans (finiteBandPart_eq_restrict_of_ac L hη).symm)

variable {R : PartialRowRepresentation P T p} {D : PositiveBandArrow T P}

/-- Under an extreme source lift, every abstract source band projects
as one base cut on the entire principal source band. The corresponding
image projection is the already computed partial-row cut on the
entire principal image band. No statement about invisible host events. -/
theorem CompleteSourceBandCorrespondence.extreme_principal_trace
    (h : CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk} R D)
    (y : Y) (hTrace : EventTrace p (P y))
    {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)] :
    ∃ (A : MeasurableBasePatch B),
      (∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ P y →
        finiteBandPart G ν = ν.restrict (p ⁻¹' A.1)) ∧
      (∀ (η : Measure Ω) [IsFiniteMeasure η], η ≪ T y →
        finiteBandPart (partialRowBandImage R G) η =
          finiteBandPart (fun _ : Unit => R.out A y) η) := by
  let C := bandCarrier G (P y)
  obtain ⟨A,hA,hEq⟩ := hTrace C (bandCarrier_measurable G (P y))
  let a : MeasurableBasePatch B := ⟨A,hA⟩
  have hS : finiteBandPart G (P y) = (P y).restrict (p ⁻¹' A) :=
    Measure.restrict_congr_set hEq
  have hr : CountablyGeneratedAC G ((P y).restrict (p ⁻¹' A)) :=
    hS ▸ finiteBandPart_mem G (P y)
  let r : PartialRowsInBand P p G := ⟨(a,y),hr⟩
  let v := R.out a y
  have hv : v ≤ finiteBandPart (partialRowBandImage R G) (T y) :=
    finiteBandPart_greatest _ (CountablyGeneratedAC.generator (partialRowBandImage R G) r) (R.below _ _)
  have hm : v univ = ((P y).restrict (p ⁻¹' A)) univ := by
    have hc := R.commonMeet a y y
    simpa only [inf_idem] using hc
  have he : finiteBandPart (partialRowBandImage R G) (T y) = v := by
    apply Eq.symm
    apply Measure.eq_of_le_of_measure_univ_eq hv
    exact hm.trans ((congrArg (fun u : Measure X => u univ) hS).symm.trans (h.readout G y).symm)
  have hvp : finiteBandPart (fun _ : Unit => v) (T y) = v :=
    finiteBandPart_eq_of_split (fun _ : Unit => v)
      (he ▸ finiteBandPart_add_rest (partialRowBandImage R G) (T y))
      (CountablyGeneratedAC.generator (fun _ : Unit => v) ())
      (fun _ => finiteBandRest_singular (partialRowBandImage R G) (T y) r)
  refine ⟨a,?_,?_⟩
  · intro ν _ hν
    exact (finiteBandPart_eq_restrict_of_ac G hν).trans
      (Measure.restrict_congr_set (hν.ae_le hEq))
  · intro η _ hη
    exact finiteBandPart_same_on_principal _ _ _ _ hη (he.trans hvp.symm)

#print axioms CompleteSourceBandCorrespondence.extreme_principal_trace
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] {p : X → B}
set_option maxHeartbeats 260000

omit [∀ y, IsFiniteMeasure (T y)] in
theorem signedProjections_agree_on_principal {J K : Type*}
    (G : J → Measure Ω) (L : K → Measure Ω) [∀ j, IsFiniteMeasure (G j)]
    [∀ k, IsFiniteMeasure (L k)] (ρ : Measure Ω)
    (hEq : ∀ (η : Measure Ω) [IsFiniteMeasure η], η ≪ ρ →
      finiteBandPart G η = finiteBandPart L η)
    (s : signedGeneratedBand T) (hs : s.1.totalVariation ≪ ρ) :
    (sourceBandProjectionArrow T G).toSignedLinear s =
      (sourceBandProjectionArrow T L).toSignedLinear s := by
  apply Subtype.ext
  have hu : s.1.toJordanDecomposition.posPart ≪ ρ :=
    (show s.1.toJordanDecomposition.posPart ≤ s.1.totalVariation from
       Measure.le_add_right le_rfl).absolutelyContinuous.trans hs
  have hv : s.1.toJordanDecomposition.negPart ≪ ρ :=
    (show s.1.toJordanDecomposition.negPart ≤ s.1.totalVariation from
       Measure.le_add_left le_rfl).absolutelyContinuous.trans hs
  obtain ⟨hpos,hneg⟩ := (signed_parts_sum T s.1).mp s.2
  let := (sourceBandProjectionArrow T G).finite _ hpos
  let := (sourceBandProjectionArrow T G).finite _ hneg
  let := (sourceBandProjectionArrow T L).finite _ hpos
  let := (sourceBandProjectionArrow T L).finite _ hneg
  apply congrArg₂ (· - ·)
  · exact finite_signed_conversion_congr (hEq _ hu)
  · exact finite_signed_conversion_congr (hEq _ hv)

variable {R : PartialRowRepresentation P T p} {D : PositiveBandArrow T P}

/-- The actual transported band and its single trace cut give the same
signed decoder operation under an extreme lift, using the checked
Phase 17 intertwining identity on the whole image band. -/
theorem CompleteSourceBandCorrespondence.extreme_signed_decode_cut
    (h : CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk} R D)
    (y : Y) (hTrace : EventTrace p (P y))
    {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)] :
    ∃ (A : MeasurableBasePatch B),
      (∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ P y →
        finiteBandPart G ν = ν.restrict (p ⁻¹' A.1)) ∧
      ∀ s : signedGeneratedBand T, s.1.totalVariation ≪ T y →
        D.toSignedLinear ((sourceBandProjectionArrow T (fun _ : Unit => R.out A y)).toSignedLinear s) =
          (sourceBandProjectionArrow P G).toSignedLinear (D.toSignedLinear s) := by
  obtain ⟨A,hP,hT⟩ := h.extreme_principal_trace y hTrace G
  refine ⟨A,hP,?_⟩
  intro s hs
  have he := signedProjections_agree_on_principal (T := T)
    (partialRowBandImage R G) (fun _ : Unit => R.out A y) (T y) hT s hs
  exact (congrArg D.toSignedLinear he.symm).trans
    (congrArg (fun f : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P => f s)
      (h.signed_intertwine G))

#print axioms CompleteSourceBandCorrespondence.extreme_signed_decode_cut
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
universe ux uo ub uy ui uk
variable {X : Type ux} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] {p : X → B}
variable {R : PartialRowRepresentation P T p} {D : PositiveBandArrow T P}
set_option maxHeartbeats 260000

/-- Literal extreme-lift trace on the whole complete Boolean measure
algebra, composed with the existing signed metric decoder. -/
theorem concentration_extreme_signed_measureAlgebra
    (h : CompleteSourceBandCorrespondence.{ux,uo,ub,uy,ui,uk} R D)
    (hp : Measurable p) (m : Measure B) (hm : ∀ y, (P y).map p = m)
    (hFull : ACCompleteLiftFamily P p m) (y : Y)
    (hE : AffineExtremeLift (Set.range P) (P y)) :
    ∃ (e : EventMeasureAlgebra ((P y).map p) ≃o EventMeasureAlgebra (P y)),
      (∀ u, e u = measureAlgebraPullback hp (P y) u) ∧
      (∀ u, (e u).1 univ = u.1 univ) ∧
      (∀ u, e uᶜ = (e u)ᶜ) ∧
      ∀ {J : Type ui} (G : J → Measure X) [∀ j, IsFiniteMeasure (G j)],
        ∃ (A : MeasurableBasePatch B),
          (∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ P y →
            finiteBandPart G ν = ν.restrict (p ⁻¹' A.1)) ∧
          ∀ s : signedGeneratedBand T, s.1.totalVariation ≪ T y →
            D.toSignedLinear ((sourceBandProjectionArrow T (fun _ : Unit => R.out A y)).toSignedLinear s) =
              (sourceBandProjectionArrow P G).toSignedLinear (D.toSignedLinear s) := by
  have hS := (concentration_extreme_measureAlgebra p hp m hm hFull y).mp hE
  have hTr := (measureAlgebraPullback_surjective_iff_eventTrace hp (P y)).mp hS
  let e := measureAlgebraIso_of_eventTrace hp (P y) hTr
  refine ⟨e, fun _ => rfl, measureAlgebraIso_mass hp (P y) hTr, ?_, ?_⟩
  · intro u
    exact measureAlgebraPullback_complement hp (P y) u
  · intro J G _
    exact h.extreme_signed_decode_cut y hTr G

#print axioms concentration_extreme_signed_measureAlgebra
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 350000

section CompactLifts
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- Pullback on the real compactly-supported continuous test spaces;
compactness of the source makes every pullback an allowed test. -/
def compactTestPullback (p : C(S,X)) : C_c(X, ℝ) →ₗ[ℝ] C_c(S, ℝ) where
  toFun f := continuousMapEquiv (f.toContinuousMap.comp p)
  map_add' f g := by ext s; rfl
  map_smul' c f := by ext s; rfl

omit [T2Space S] [CompactSpace X] [T2Space X] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem compactTestPullback_apply (p : C(S,X)) (f : C_c(X,ℝ)) (s : S) :
    compactTestPullback p f s = f (p s) := rfl

omit [T2Space S] [CompactSpace X] [T2Space X] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace X] [BorelSpace X] in
theorem compactTestPullback_injective (p : C(S,X)) (hp : Surjective p) :
    Injective (compactTestPullback p) := by
  intro f g h
  ext x
  obtain ⟨s,rfl⟩ := hp x
  exact congrArg (fun u : C_c(S,ℝ) => u s) h

/-- Inner regular finite Borel measures in these Hausdorff spaces are
regular, so use only the stated stock Radon assumptions. -/
theorem regular_of_finite_innerRegular {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    [ν.InnerRegular] : ν.Regular := by
  let : ν.InnerRegularCompactLTTop := ⟨fun _ h _ hr => Measure.InnerRegular.innerRegular h.1 _ hr⟩
  infer_instance

/-- §11.7 positive extension step: every finite Radon law on a compact
Hausdorff base has a finite Radon lift along a continuous surjection.
No countable base, selector, or unproved positive extension is used. -/
theorem compactRadon_lift_of_surjective (p : C(S,X)) (hp : Surjective p)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ ν.Regular ∧ ν.map p = μ := by
  let L := compactTestPullback p
  let E : C_c(X,ℝ) ≃ₗ[ℝ] L.range := LinearEquiv.ofInjective L (compactTestPullback_injective p hp)
  let F : C_c(S,ℝ) →ₗ.[ℝ] ℝ :=
    ⟨L.range,(integralPositiveLinearMap μ).toLinearMap.comp E.symm.toLinearMap⟩
  let Pos : PointedCone ℝ C_c(S,ℝ) :=
    { carrier := { f | ∀ s, 0 ≤ f s }
      zero_mem' := by intro s; simp
      add_mem' := fun hf hg s => add_nonneg (hf s) (hg s)
      smul_mem' := by
        intro c f hf s
        change 0 ≤ (c : ℝ) * f s
        exact mul_nonneg c.property (hf s) }
  have hNonneg (v : F.domain) (hv : (v : C_c(S,ℝ)) ∈ Pos) : 0 ≤ F v := by
    have hz : 0 ≤ E.symm v := by
      intro x
      obtain ⟨s,rfl⟩ := hp x
      have he : L (E.symm v) = v := congrArg Subtype.val (E.apply_symm_apply v)
      have hy := congrArg (fun u : C_c(S,ℝ) => u s) he
      have hvs : 0 ≤ (v : C_c(S,ℝ)) s := hv s
      change (E.symm v) (p s) = (v : C_c(S,ℝ)) s at hy
      exact hy.symm ▸ hvs
    exact (integralPositiveLinearMap μ).map_nonneg hz
  have hCofinal (g : C_c(S,ℝ)) : ∃ v : F.domain, (v : C_c(S,ℝ)) + g ∈ Pos := by
    let b : ℝ := ‖g.toBoundedContinuousFunction‖
    let c : C_c(X,ℝ) := continuousMapEquiv (ContinuousMap.const X b)
    refine ⟨E c,?_⟩
    change ∀ s : S, 0 ≤ b + g s
    intro s
    have hb : |g s| ≤ b := BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction s
    linarith [neg_le_abs (g s)]
  obtain ⟨g,hg,hgp⟩ := riesz_extension Pos F hNonneg hCofinal
  let Λ : C_c(S,ℝ) →ₚ[ℝ] ℝ := ⟨g, by
    intro f u hf
    have hfu : u - f ∈ Pos := sub_nonneg.mpr hf
    have h := hgp (u - f) hfu
    change g f ≤ g u
    rw [map_sub,sub_nonneg] at h
    exact h⟩
  let ν := RealRMK.rieszMeasure Λ
  let : ν.Regular := RealRMK.regular_rieszMeasure Λ
  let : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let : (ν.map p).InnerRegular := Measure.InnerRegular.map_of_continuous p.continuous
  let : (ν.map p).Regular := regular_of_finite_innerRegular _
  refine ⟨ν,inferInstance,inferInstance,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : AEStronglyMeasurable (fun x : X => f x) (ν.map p) :=
    f.continuous.measurable.aestronglyMeasurable
  refine (integral_map (μ := ν) p.continuous.measurable.aemeasurable hf).trans ?_
  change (∫ s, (L f) s ∂ν) = (integralPositiveLinearMap μ) f
  rw [show (∫ s, (L f) s ∂ν) = Λ (L f) from RealRMK.integral_rieszMeasure Λ (L f)]
  have hl := hg (E f)
  change g (L f) = (integralPositiveLinearMap μ) (E.symm (E f)) at hl
  change g (L f) = (integralPositiveLinearMap μ) f
  simpa only [E.symm_apply_apply] using hl

#print axioms compactRadon_lift_of_surjective
end CompactLifts
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology
open scoped ENNReal NNReal CompactlySupported
set_option maxHeartbeats 350000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- Finite Radon restriction expressed as the law on a closed carrier. -/
theorem closedSubtype_comap_regular {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    [μ.Regular] {A : Set Z} (hA : IsClosed A) :
    let i : A → Z := Subtype.val
    IsFiniteMeasure (μ.comap i) ∧ (μ.comap i).Regular ∧
      (μ.comap i).map i = μ.restrict A := by
  let i : A → Z := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hA.measurableSet
  have he : range i = A := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  let : IsFiniteMeasure (μ.comap i) := ⟨by
    rw [hi.comap_apply, image_univ,he]
    exact measure_lt_top μ A⟩
  let : (μ.comap i).InnerRegular := ⟨Measure.InnerRegular.innerRegular.comap hi
    (fun _ ha => hi.measurableSet_image' ha)
    (fun _ _ hK => hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK)⟩
  exact ⟨inferInstance, regular_of_finite_innerRegular _,
    (hi.map_comap μ).trans (congrArg (fun C => μ.restrict C) he)⟩

omit [CompactSpace S] [CompactSpace X] in
/-- The exact compact carrier construction of §11.7, with marginal
μ restricted to the compact projection, and zero off the carrier. -/
theorem compactRadon_lift_restrict_image (p : C(S,X))
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] {C : Set S} (hC : IsCompact C) :
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ ν.Regular ∧ ν Cᶜ = 0 ∧
      ν.map p = μ.restrict (p '' C) := by
  let A := p '' C
  let i : C → S := Subtype.val
  let j : A → X := Subtype.val
  have hA : IsCompact A := hC.image p.continuous
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let g : C(C,A) :=
    ⟨fun x => ⟨p x.1, ⟨x.1,x.2,rfl⟩⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : Surjective g := by
    rintro ⟨a,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨hf,hr,hq⟩ := closedSubtype_comap_regular μ hA.isClosed
  let : IsFiniteMeasure (μ.comap j) := hf
  let : (μ.comap j).Regular := hr
  obtain ⟨σ,hσ,hσR,hσm⟩ := compactRadon_lift_of_surjective g hg (μ.comap j)
  let : IsFiniteMeasure σ := hσ
  let : σ.Regular := hσR
  let ν := σ.map i
  let : ν.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_subtype_val
  have hi : Measurable i := (MeasurableEmbedding.subtype_coe hC.isClosed.measurableSet).measurable
  have hj : Measurable j := (MeasurableEmbedding.subtype_coe hA.isClosed.measurableSet).measurable
  refine ⟨ν,inferInstance,regular_of_finite_innerRegular ν,?_,?_⟩
  · have hEmpty : i ⁻¹' Cᶜ = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (hx x.2),False.elim⟩
    rw [Measure.map_apply hi hC.isClosed.measurableSet.compl,hEmpty,measure_empty]
  · change (σ.map i).map p = μ.restrict A
    rw [Measure.map_map p.continuous.measurable hi]
    have he : (p : S → X) ∘ i = j ∘ (g : C → A) := rfl
    rw [he,← Measure.map_map hj g.continuous.measurable,hσm]
    exact hq

/-- On a compact carrier the maximal image fragment is attained, at
the level of the full marginal on every base event (not just total mass). -/
theorem compactRadon_availability_exact (p : C(S,X)) (hp : Surjective p)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] {C : Set S} (hC : IsCompact C) :
    (∀ ν : Measure S, ν.map p = μ →
      (ν.restrict C).map p ≤ μ.restrict (p '' C)) ∧
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ ν.Regular ∧ ν.map p = μ ∧
      (ν.restrict C).map p = μ.restrict (p '' C) := by
  let A := p '' C
  have hA : MeasurableSet A := (hC.image p.continuous).isClosed.measurableSet
  have hc : MeasurableSet C := hC.isClosed.measurableSet
  have hpc : Measurable (p : S → X) := p.continuous.measurable
  refine ⟨?_,?_⟩
  · intro ν hν
    let w := (ν.restrict C).map p
    have hw : w ≤ μ := (Measure.map_mono Measure.restrict_le_self hpc).trans_eq hν
    have h0 : w Aᶜ = 0 := by
      rw [Measure.map_apply hpc hA.compl,Measure.restrict_apply' hc]
      have hE : p ⁻¹' Aᶜ ∩ C = ∅ := by
        ext x
        exact ⟨fun hx => False.elim (hx.1 ⟨x,hx.2,rfl⟩),False.elim⟩
      rw [hE,measure_empty]
    have he : w.restrict A = w := by
      have h := Measure.restrict_add_restrict_compl (μ := w) hA
      rwa [Measure.restrict_zero_set h0,add_zero] at h
    change w ≤ μ.restrict A
    exact he.symm.trans_le (Measure.restrict_mono_measure hw _)
  · obtain ⟨σ,hσ,hσR,hσc,hσA⟩ := compactRadon_lift_restrict_image p μ hC
    obtain ⟨ρ,hρ,hρR,hρm⟩ := compactRadon_lift_of_surjective p hp μ
    let : IsFiniteMeasure σ := hσ
    let : σ.Regular := hσR
    let : IsFiniteMeasure ρ := hρ
    let : ρ.Regular := hρR
    let τ := ρ.restrict (p ⁻¹' Aᶜ)
    let : τ.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    let ν := σ + τ
    refine ⟨ν,inferInstance,regular_of_finite_innerRegular ν,?_,?_⟩
    · change (σ + τ).map p = μ
      rw [Measure.map_add _ _ hpc,hσA,← Measure.restrict_map hpc hA.compl,hρm,
        Measure.restrict_add_restrict_compl hA]
    · have h1 : σ.restrict C = σ := by
        have hh := Measure.restrict_add_restrict_compl (μ := σ) hc
        rwa [Measure.restrict_zero_set hσc,add_zero] at hh
      have h2 : τ.restrict C = 0 := by
        have hE : C ∩ p ⁻¹' Aᶜ = ∅ := by
          ext x
          exact ⟨fun hx => False.elim (hx.2 ⟨x,hx.1,rfl⟩),False.elim⟩
        change (ρ.restrict (p ⁻¹' Aᶜ)).restrict C = 0
        rw [Measure.restrict_restrict hc,hE,Measure.restrict_empty]
      change ((σ + τ).restrict C).map p = _
      rw [Measure.restrict_add,h1,h2,add_zero,hσA]

#print axioms compactRadon_lift_restrict_image
#print axioms compactRadon_availability_exact
end InvariantsAndUniversality.MeasureGeometry



namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported
set_option maxHeartbeats 350000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- The actual Radon subspace, not a Hausdorff claim about all Borel
finite measures in the nonmetrizable weak topology. -/
abbrev CompactRadonFiniteMeasure (S : Type*) [TopologicalSpace S] [MeasurableSpace S] :=
  {ν : FiniteMeasure S // (ν : Measure S).Regular}

noncomputable def compactRadonize (ν : FiniteMeasure S) : CompactRadonFiniteMeasure S :=
  ⟨⟨RealRMK.rieszMeasure (integralPositiveLinearMap (ν : Measure S)),
      ⟨isCompact_univ.measure_lt_top⟩⟩, RealRMK.regular_rieszMeasure _⟩

theorem compactRadonize_test (ν : FiniteMeasure S) (f : C_c(S,ℝ)) :
    (∫ x, f x ∂((compactRadonize ν).1 : Measure S)) = ∫ x, f x ∂(ν : Measure S) :=
  RealRMK.integral_rieszMeasure _ f

theorem compactRadonize_univ (ν : FiniteMeasure S) :
    ((compactRadonize ν).1 : Measure S) univ = (ν : Measure S) univ := by
  let f : C_c(S,ℝ) := continuousMapEquiv (ContinuousMap.const S (1 : ℝ))
  have he := compactRadonize_test ν f
  change (∫ _ : S, (1 : ℝ) ∂((compactRadonize ν).1 : Measure S)) =
    ∫ _ : S, (1 : ℝ) ∂(ν : Measure S) at he
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem compactRadonize_fixes (ν : CompactRadonFiniteMeasure S) :
    compactRadonize ν.1 = ν := by
  let : (ν.1 : Measure S).Regular := ν.2
  exact Subtype.ext (Subtype.ext (RealRMK.rieszMeasure_integralPositiveLinearMap (μ := (ν.1 : Measure S))))

theorem compactRadonize_continuous :
    Continuous (compactRadonize : FiniteMeasure S → CompactRadonFiniteMeasure S) := by
  apply continuous_induced_rng.mpr
  apply FiniteMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let fc : C_c(S,ℝ) := continuousMapEquiv f
  have he : (fun ν : FiniteMeasure S => ∫ x, f x ∂((compactRadonize ν).1 : Measure S)) =
      (fun ν : FiniteMeasure S => ∫ x, f x ∂(ν : Measure S)) :=
    funext (fun ν => compactRadonize_test ν fc)
  change Continuous (fun ν : FiniteMeasure S => ∫ x, f x ∂((compactRadonize ν).1 : Measure S))
  rw [he]
  exact FiniteMeasure.continuous_integral_continuousMap f

theorem compactRadon_budget_isCompact (b : ℝ≥0∞) (hb : b ≠ ∞) :
    IsCompact {ν : CompactRadonFiniteMeasure S | (ν.1 : Measure S) univ ≤ b} := by
  let C : Set (FiniteMeasure S) := {ν | ν.mass ≤ b.toNNReal}
  have he (ν : FiniteMeasure S) : ν ∈ C ↔ (ν : Measure S) univ ≤ b := by
    change ((ν : Measure S) univ).toNNReal ≤ b.toNNReal ↔ _
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (measure_ne_top _ _), ENNReal.coe_toNNReal hb]
  have hcomp : IsCompact C := isCompact_setOfPred_finiteMeasure_le_of_compactSpace S b.toNNReal
  have hImg : compactRadonize '' C = {ν : CompactRadonFiniteMeasure S | (ν.1 : Measure S) univ ≤ b} := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨ν,hν,rfl⟩
      exact (compactRadonize_univ ν).le.trans ((he ν).mp hν)
    · intro hr
      exact ⟨r.1,(he r.1).mpr hr,compactRadonize_fixes r⟩
  exact hImg ▸ hcomp.image compactRadonize_continuous

def compactRadonLiftSet (p : C(S,X)) (μ : Measure X) : Set (CompactRadonFiniteMeasure S) :=
  {ν | (ν.1 : Measure S).map p = μ}

omit [T2Space S] in
theorem compactRadonLiftSet_isClosed (p : C(S,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    IsClosed (compactRadonLiftSet p μ) := by
  have he : compactRadonLiftSet p μ =
      ⋂ f : C_c(X,ℝ), {ν : CompactRadonFiniteMeasure S |
        (∫ x, f (p x) ∂(ν.1 : Measure S)) = ∫ x, f x ∂μ} := by
    ext ν
    let : (ν.1 : Measure S).Regular := ν.2
    let : ((ν.1 : Measure S).map p).InnerRegular := Measure.InnerRegular.map_of_continuous p.continuous
    let : ((ν.1 : Measure S).map p).Regular := regular_of_finite_innerRegular _
    have hInt (f : C_c(X,ℝ)) :
        (∫ x, f x ∂((ν.1 : Measure S).map p)) = ∫ x, f (p x) ∂(ν.1 : Measure S) :=
      integral_map (μ := (ν.1 : Measure S)) p.continuous.measurable.aemeasurable
        (show AEStronglyMeasurable (fun x => f x) ((ν.1 : Measure S).map p) from
          f.continuous.measurable.aestronglyMeasurable)
    rw [mem_iInter]
    constructor
    · intro hv f
      change (ν.1 : Measure S).map p = μ at hv
      exact (hInt f).symm.trans (congrArg (fun w : Measure X => ∫ x, f x ∂w) hv)
    · intro hh
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro f
      exact (hInt f).trans (hh f)
  rw [he]
  apply isClosed_iInter
  intro f
  have hc := (FiniteMeasure.continuous_integral_continuousMap (f.toContinuousMap.comp p)).comp
    (continuous_subtype_val : Continuous (Subtype.val : CompactRadonFiniteMeasure S → FiniteMeasure S))
  exact isClosed_eq hc continuous_const

theorem compactRadonLiftSet_isCompact (p : C(S,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    IsCompact (compactRadonLiftSet p μ) := by
  have hcl := compactRadonLiftSet_isClosed p μ
  refine (compactRadon_budget_isCompact (S := S) (μ univ) (measure_ne_top _ _)).of_isClosed_subset hcl ?_
  intro ν hν
  change (ν.1 : Measure S).map p = μ at hν
  change (ν.1 : Measure S) univ ≤ μ univ
  exact ((Measure.map_apply p.continuous.measurable MeasurableSet.univ).symm.trans
    (congrArg (fun w : Measure X => w univ) hν)).le

#print axioms compactRadonLiftSet_isCompact
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported
set_option maxHeartbeats 340000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- The compact-face argument needs only the already separating scalar
tests, not a locally convex structure on all finite Borel laws. -/
theorem compact_midpoint_face_exists {A I : Type*} [TopologicalSpace A]
    (K : Set A) (hK : IsCompact K) (hcl : IsClosed K) (hNe : K.Nonempty)
    (mid : A → A → A → Prop) (f : I → A → ℝ)
    (hcont : ∀ i, Continuous (f i))
    (haff : ∀ {i : I} x y z, mid x y z → f i x + f i y = f i z + f i z)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ i, f i x ≠ f i y) :
    ∃ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, mid x y z → x = z ∧ y = z := by
  classical
  let Face (C : Set A) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ C, mid x y z → x ∈ C ∧ y ∈ C
  let P : Set (Set A) := {C | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ Face C}
  have hMem : K ∈ P := ⟨Subset.rfl,hNe,hcl,fun _ hx _ hy _ _ _ => ⟨hx,hy⟩⟩
  obtain ⟨C,hCK,hMin⟩ := zorn_superset_nonempty P (fun c hc hchain hne => by
    let D (i : c) : Set A := i.1
    let B := ⋂ i : c, D i
    let : Nonempty c := hne.to_subtype
    have hneB : B.Nonempty := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
      (by
        intro i j
        rcases eq_or_ne i j with (h | h)
        · subst j; exact ⟨i,Subset.rfl,Subset.rfl⟩
        · rcases hchain.total i.2 j.2 with (hij | hji)
          · exact ⟨i,Subset.rfl,hij⟩
          · exact ⟨j,hji,Subset.rfl⟩)
      (fun i => (hc i.2).2.1)
      (fun i => hK.of_isClosed_subset (hc i.2).2.2.1 (hc i.2).1)
      (fun i => (hc i.2).2.2.1)
    refine ⟨B,⟨?_,hneB,isClosed_iInter (fun i => (hc i.2).2.2.1),?_⟩,?_⟩
    · let i : c := Classical.choice (inferInstance : Nonempty c)
      exact (iInter_subset D i).trans (hc i.2).1
    · intro x hx y hy z hz hmid
      have h (i : c) := (hc i.2).2.2.2 x hx y hy z (mem_iInter.mp hz i) hmid
      exact ⟨mem_iInter.mpr (fun i => (h i).1),mem_iInter.mpr (fun i => (h i).2)⟩
    · intro D' hD
      exact iInter_subset D ⟨D',hD⟩) K hMem
  have hC : C ∈ P := hMin.1
  have hSub : C.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨i,hi⟩ := hsep x (hCK hx) y (hCK hy) hxy
    obtain ⟨m,hm,hmax⟩ := (hK.of_isClosed_subset hC.2.2.1 hCK).exists_isMaxOn
      hC.2.1 (hcont i).continuousOn
    let B := C ∩ {a | f i a = f i m}
    have hBC : B ⊆ C := inter_subset_left
    have hB : B ∈ P := by
      refine ⟨hBC.trans hCK,⟨m,hm,rfl⟩,hC.2.2.1.inter (isClosed_eq (hcont i) continuous_const),?_⟩
      intro u hu v hv w hw hmid
      have huv := (hC.2.2.2) u hu v hv w hw.1 hmid
      have huM : f i u ≤ f i m := hmax huv.1
      have hvM : f i v ≤ f i m := hmax huv.2
      have hwM : f i w = f i m := hw.2
      have hA := haff (i := i) u v w hmid
      have hU : f i u = f i m := by linarith
      have hV : f i v = f i m := by linarith
      exact ⟨⟨huv.1,hU⟩,⟨huv.2,hV⟩⟩
    have hCB : C ⊆ B := hMin.2 hB hBC
    exact hi (((hCB hx).2 : f i x = f i m).trans ((hCB hy).2 : f i y = f i m).symm)
  obtain ⟨z,hz⟩ := hC.2.1
  refine ⟨z,hCK hz,?_⟩
  intro x hx y hy hmid
  have h := (hC.2.2.2) x hx y hy z hz hmid
  exact ⟨hSub h.1 hz,hSub h.2 hz⟩

/-- A continuous compact Hausdorff surjection always has a midpoint
extreme finite Radon lift of a given finite Radon law. -/
theorem compactRadon_extreme_lift (p : C(S,X)) (hp : Surjective p)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ ν.Regular ∧ ν.map p = μ ∧
      ∀ σ τ : Measure S, IsFiniteMeasure σ → IsFiniteMeasure τ → σ.Regular → τ.Regular →
        σ.map p = μ → τ.map p = μ → σ + τ = ν + ν → σ = ν ∧ τ = ν := by
  let K := compactRadonLiftSet p μ
  obtain ⟨ν,hν,hνR,hνm⟩ := compactRadon_lift_of_surjective p hp μ
  let R (u : CompactRadonFiniteMeasure S) : Measure S := u.1
  let m (a b c : CompactRadonFiniteMeasure S) := R a + R b = R c + R c
  let f (u : C_c(S,ℝ)) (a : CompactRadonFiniteMeasure S) := ∫ x, u x ∂(R a)
  have hAff {i : C_c(S,ℝ)} (a b c : CompactRadonFiniteMeasure S) (h : m a b c) :
      f i a + f i b = f i c + f i c := by
    have he := congrArg (fun w : Measure S => ∫ x, i x ∂w) h
    simpa only [integral_add_measure i.integrable i.integrable, f] using he
  have hSep (a b : CompactRadonFiniteMeasure S) (hne : a ≠ b) : ∃ i, f i a ≠ f i b := by
    by_contra! he
    let : (R a).Regular := a.2
    let : (R b).Regular := b.2
    have hev : R a = R b := Measure.ext_of_integral_eq_on_compactlySupported (μ := R a) (ν := R b) he
    exact hne (Subtype.ext (Subtype.ext hev))
  obtain ⟨z,hz,h⟩ := compact_midpoint_face_exists K (compactRadonLiftSet_isCompact p μ)
    (compactRadonLiftSet_isClosed p μ) ⟨⟨⟨ν,hν⟩,hνR⟩,hνm⟩ m f
    (fun i => (FiniteMeasure.continuous_integral_continuousMap i).comp continuous_subtype_val)
    hAff (fun x _ y _ => hSep x y)
  refine ⟨R z,inferInstance,z.2,hz,?_⟩
  intro σ τ hσ hτ hσR hτR hσm hτm hmid
  let a : CompactRadonFiniteMeasure S := ⟨⟨σ,hσ⟩,hσR⟩
  let b : CompactRadonFiniteMeasure S := ⟨⟨τ,hτ⟩,hτR⟩
  have he := h a hσm b hτm hmid
  exact ⟨congrArg R he.1,congrArg R he.2⟩

#print axioms compactRadon_extreme_lift
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 260000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

theorem regular_of_le_finite_regular {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {σ ρ : Measure Z} [IsFiniteMeasure ρ] [ρ.Regular]
    (h : σ ≤ ρ) : σ.Regular := by
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le ρ h
  let : σ.InnerRegular := ⟨by
    intro A hA r hr
    let δ := σ A - r
    have hδ : δ ≠ 0 := by
      intro hz
      exact (not_le_of_gt hr) (tsub_eq_zero_iff_le.mp hz)
    obtain ⟨C,hCA,hC,hsmall⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top ρ A) hδ
    refine ⟨C,hCA,hC,?_⟩
    by_contra! hle
    have hsum := measure_sdiff_add_inter (μ := σ) A hC.isClosed.measurableSet
    rw [inter_eq_right.mpr hCA] at hsum
    have h1 : σ (A \ C) < δ := (h _).trans_lt hsmall
    have hrfin : r ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top σ A) (le_of_lt hr)
    have h2 : σ (A \ C) + r < δ + r :=
      (ENNReal.add_lt_add_iff_right hrfin).mpr h1
    exact (lt_irrefl (σ A)) (hsum.symm.trans_le
      (add_le_add le_rfl hle) |>.trans_lt (h2.trans_eq (tsub_add_cancel_of_le hr.le)))⟩
  exact regular_of_finite_innerRegular σ

omit [CompactSpace S] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem compactRadon_midpointExtreme_all_lifts (p : C(S,X))
    (μ : Measure X) (ν : Measure S) [IsFiniteMeasure ν] [ν.Regular]
    (h : ∀ σ τ : Measure S, IsFiniteMeasure σ → IsFiniteMeasure τ → σ.Regular → τ.Regular →
      σ.map p = μ → τ.map p = μ → σ + τ = ν + ν → σ = ν ∧ τ = ν) :
    InvariantsAndUniversality.MeasureExtensions.MidpointExtremeLift {σ | σ.map p = μ} ν := by
  intro σ hσ τ hτ he
  have hσle : σ ≤ ν + ν := (Measure.le_add_right le_rfl).trans_eq he
  have hτle : τ ≤ ν + ν := (Measure.le_add_left le_rfl).trans_eq he
  let : (ν + ν).Regular := regular_of_finite_innerRegular _
  exact h σ τ (isFiniteMeasure_of_le _ hσle) (isFiniteMeasure_of_le _ hτle)
    (regular_of_le_finite_regular hσle) (regular_of_le_finite_regular hτle) hσ hτ he

#print axioms regular_of_le_finite_regular
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureExtensions
set_option maxHeartbeats 240000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- The compact Radon extreme has the retained whole measured Boolean
algebra via the actual pullback, not merely the same measure type. -/
theorem compactRadon_extreme_lift_retains_measureAlgebra (p : C(S,X)) (hp : Surjective p)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    ∃ (ν : Measure S) (_ : IsFiniteMeasure ν),
      ν.Regular ∧ ν.map p = μ ∧
      MidpointExtremeLift {σ | σ.map p = μ} ν ∧
      ∃ e : EventMeasureAlgebra (ν.map p) ≃o EventMeasureAlgebra ν,
        (∀ u, e u = measureAlgebraPullback p.continuous.measurable ν u) ∧
        (∀ u, (e u).1 univ = u.1 univ) ∧ (∀ u, e uᶜ = (e u)ᶜ) := by
  obtain ⟨ν,hν,hνR,hνm,hνE⟩ := compactRadon_extreme_lift p hp μ
  let : IsFiniteMeasure ν := hν
  let : ν.Regular := hνR
  let F : Set (Measure S) := {σ | σ.map p = μ}
  have hE : MidpointExtremeLift F ν := compactRadon_midpointExtreme_all_lifts p μ ν hνE
  have hM : ∀ ⦃σ : Measure S⦄, σ ∈ F → σ.map p = ν.map p :=
    fun {σ} h => (show σ.map p = μ from h).trans hνm.symm
  have hSat : SameMarginalACSaturatedAt p F ν :=
    fun _ _ h => h.trans hνm
  have hT := (midpointExtremeLift_iff_eventTrace p p.continuous.measurable F ν hM hSat).mp hE
  let e := measureAlgebraIso_of_eventTrace p.continuous.measurable ν hT
  refine ⟨ν,hν,hνR,hνm,hE,e,fun _ => rfl,measureAlgebraIso_mass _ ν hT,?_⟩
  intro u
  exact measureAlgebraPullback_complement p.continuous.measurable ν u

#print axioms compactRadon_extreme_lift_retains_measureAlgebra
end InvariantsAndUniversality.MeasureGeometry


namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported
set_option maxHeartbeats 280000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- Represent a real compact-carrier evaluation by all continuous
nonnegative majorants of the indicator. This uses outer regularity,
not existence of a sequential approximation by continuous tests. -/
theorem radon_evalCompact_ge_iff_majorants (ν : Measure S) [IsFiniteMeasure ν] [ν.Regular]
    {C : Set S} (hC : IsCompact C) (r : ℝ) :
    r ≤ ν.real C ↔ ∀ f : C(S,ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ C, 1 ≤ f x) →
      r ≤ ∫ x, f x ∂ν := by
  have hInd {A : Set S} (hA : MeasurableSet A) :
      (∫ x, A.indicator (fun _ : S => (1 : ℝ)) x ∂ν) = ν.real A := by
    rw [integral_indicator hA,integral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ]
  have hc := hC.isClosed.measurableSet
  refine ⟨?_,?_⟩
  · intro h f hn hf
    rw [← hInd hc] at h
    apply h.trans (integral_mono ((integrable_const (1 : ℝ)).indicator hc)
      (continuousMapEquiv f).integrable ?_)
    intro x
    by_cases hx : x ∈ C
    · simpa [hx] using hf x hx
    · simpa [hx] using hn x
  · intro h
    by_contra! hlt
    have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hlt.le
    rw [measureReal_def] at hlt
    have hc_lt : ν C < ENNReal.ofReal r :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
        (by simpa only [ENNReal.toReal_ofReal hr] using hlt)
    obtain ⟨U,hCU,hU,hUμ⟩ := Set.exists_isOpen_lt_of_lt C _ hc_lt
    obtain ⟨f,hfC,_,hfU,hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hC hU hCU
    have hlow := h f (fun x => (hf01 x).1) (fun x hx => (hfC hx).symm.le)
    have hle : (∫ x, f x ∂ν) ≤ ν.real U := by
      rw [← hInd hU.measurableSet]
      apply integral_mono (continuousMapEquiv f).integrable
        ((integrable_const (1 : ℝ)).indicator hU.measurableSet)
      intro x
      by_cases hx : x ∈ U
      · simpa [hx] using (hf01 x).2
      · have he : f x = 0 := by
          by_contra hn
          exact hx (hfU (subset_tsupport _ hn))
        simp [hx,he]
    have hUreal : ν.real U < r := by
      have he := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hUμ
      simpa only [measureReal_def,ENNReal.toReal_ofReal hr] using he
    exact (not_lt_of_ge (hlow.trans hle)) hUreal

/-- Evaluation at a compact set is upper semicontinuous on finite
Radon laws even for nonmetrizable compact Hausdorff spaces. -/
theorem compactRadon_evalCompact_upperSemicontinuous {C : Set S} (hC : IsCompact C) :
    UpperSemicontinuous (fun ν : CompactRadonFiniteMeasure S => (ν.1 : Measure S).real C) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  let G := {f : C(S,ℝ) // (∀ x, 0 ≤ f x) ∧ (∀ x ∈ C, 1 ≤ f x)}
  have he : (fun ν : CompactRadonFiniteMeasure S => (ν.1 : Measure S).real C) ⁻¹' Ici r =
      ⋂ f : G, {ν : CompactRadonFiniteMeasure S | r ≤ ∫ x, f.1 x ∂(ν.1 : Measure S)} := by
    ext ν
    let : (ν.1 : Measure S).Regular := ν.2
    change r ≤ (ν.1 : Measure S).real C ↔ _
    rw [mem_iInter]
    exact (radon_evalCompact_ge_iff_majorants (ν.1 : Measure S) hC r).trans
      ⟨fun h f => h f.1 f.2.1 f.2.2,fun h f h₀ h₁ => h ⟨f,h₀,h₁⟩⟩
  rw [he]
  apply isClosed_iInter
  intro f
  exact isClosed_le continuous_const
    ((FiniteMeasure.continuous_integral_continuousMap f.1).comp continuous_subtype_val)

#print axioms compactRadon_evalCompact_upperSemicontinuous
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported
open InvariantsAndUniversality.MeasureExtensions
set_option maxHeartbeats 350000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
variable [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X]
variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]

/-- The affine maximum face of the unrestricted Radon lift family. -/
def compactRadonCarrierFace (p : C(S,X)) (μ : Measure X) (C : Set S) :
    Set (CompactRadonFiniteMeasure S) :=
  {ν | ν ∈ compactRadonLiftSet p μ ∧ μ.real (p '' C) ≤ (ν.1 : Measure S).real C}

theorem compactRadonCarrierFace_isCompact (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] {C : Set S} (hC : IsCompact C) :
    IsCompact (compactRadonCarrierFace p μ C) := by
  have ht := (upperSemicontinuous_iff_isClosed_preimage.mp
    (compactRadon_evalCompact_upperSemicontinuous hC)) (μ.real (p '' C))
  exact (compactRadonLiftSet_isCompact p μ).inter_right ht

theorem compactRadonCarrierFace_isClosed (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] {C : Set S} (hC : IsCompact C) :
    IsClosed (compactRadonCarrierFace p μ C) :=
  (compactRadonLiftSet_isClosed p μ).inter
    ((upperSemicontinuous_iff_isClosed_preimage.mp
      (compactRadon_evalCompact_upperSemicontinuous hC)) (μ.real (p '' C)))

theorem compactRadon_carrierMass_le (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] (hp : Surjective p) {C : Set S} (hC : IsCompact C)
    (ν : Measure S) (hν : ν.map p = μ) :
    ν C ≤ μ (p '' C) := by
  have he := (compactRadon_availability_exact p hp μ hC).1 ν hν univ
  simpa only [Measure.map_apply p.continuous.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] using he

theorem compactRadonCarrierFace_exact_marginal (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] (hp : Surjective p) {C : Set S} (hC : IsCompact C)
    {ν : CompactRadonFiniteMeasure S} (hν : ν ∈ compactRadonCarrierFace p μ C) :
    ((ν.1 : Measure S).restrict C).map p = μ.restrict (p '' C) := by
  apply Measure.eq_of_le_of_measure_univ_eq
    ((compactRadon_availability_exact p hp μ hC).1 (ν.1 : Measure S) hν.1)
  rw [Measure.map_apply p.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
  exact le_antisymm (compactRadon_carrierMass_le p μ hp hC _ hν.1)
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hν.2)

theorem compactRadonCarrierFace_nonempty (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] (hp : Surjective p) {C : Set S} (hC : IsCompact C) :
    (compactRadonCarrierFace p μ C).Nonempty := by
  obtain ⟨ν,hν,hνR,hνm,hνC⟩ := (compactRadon_availability_exact p hp μ hC).2
  have hm := congrArg (fun ζ : Measure X => ζ univ) hνC
  rw [Measure.map_apply p.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at hm
  exact ⟨⟨⟨ν,hν⟩,hνR⟩,hνm,(congrArg ENNReal.toReal hm).ge⟩

omit [TopologicalSpace S] [CompactSpace S] [T2Space S] [CompactSpace X] [T2Space X] [BorelSpace S] [BorelSpace X] in
theorem finite_measure_real_add (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v] (C : Set S) :
    (u + v).real C = u.real C + v.real C := by
  rw [Measure.real,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

/-- A midpoint in the maximizing set can only have endpoints in that
same set. This is the literal affine-face restriction. -/
theorem compactRadonCarrierFace_midpoint (p : C(S,X)) (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] (hp : Surjective p) {C : Set S} (hC : IsCompact C)
    {a b z : CompactRadonFiniteMeasure S}
    (ha : a ∈ compactRadonLiftSet p μ) (hb : b ∈ compactRadonLiftSet p μ)
    (hz : z ∈ compactRadonCarrierFace p μ C)
    (hmid : (a.1 : Measure S) + (b.1 : Measure S) = (z.1 : Measure S) + (z.1 : Measure S)) :
    a ∈ compactRadonCarrierFace p μ C ∧ b ∈ compactRadonCarrierFace p μ C := by
  have hA : (a.1 : Measure S).real C ≤ μ.real (p '' C) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      (compactRadon_carrierMass_le p μ hp hC _ ha)
  have hB : (b.1 : Measure S).real C ≤ μ.real (p '' C) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      (compactRadon_carrierMass_le p μ hp hC _ hb)
  have hZ : μ.real (p '' C) ≤ (z.1 : Measure S).real C := hz.2
  have he := congrArg (fun σ : Measure S => σ.real C) hmid
  rw [finite_measure_real_add,finite_measure_real_add] at he
  have h₁ : μ.real (p '' C) ≤ (a.1 : Measure S).real C := by linarith
  have h₂ : μ.real (p '' C) ≤ (b.1 : Measure S).real C := by linarith
  exact ⟨⟨ha,h₁⟩,⟨hb,h₂⟩⟩

/-- Literal compact-carrier maximizing extreme lift. Its entire
restricted marginal equals μ|p(C), and its canonical pullback
retains the whole measured Boolean algebra. -/
theorem compactRadon_carrier_maximizing_extreme (p : C(S,X)) (hp : Surjective p)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] {C : Set S} (hC : IsCompact C) :
    ∃ (ν : Measure S) (_ : IsFiniteMeasure ν),
      ν.Regular ∧ ν.map p = μ ∧ (ν.restrict C).map p = μ.restrict (p '' C) ∧
      AffineExtremeLift {σ | σ.map p = μ} ν ∧
      ∃ e : EventMeasureAlgebra (ν.map p) ≃o EventMeasureAlgebra ν,
        (∀ u, e u = measureAlgebraPullback p.continuous.measurable ν u) ∧
        (∀ u, (e u).1 univ = u.1 univ) ∧ (∀ u, e uᶜ = (e u)ᶜ) := by
  let K := compactRadonCarrierFace p μ C
  let R (u : CompactRadonFiniteMeasure S) : Measure S := u.1
  let mid (a b c : CompactRadonFiniteMeasure S) := R a + R b = R c + R c
  let f (u : C_c(S,ℝ)) (a : CompactRadonFiniteMeasure S) := ∫ x, u x ∂(R a)
  have hAff {i : C_c(S,ℝ)} (a b c : CompactRadonFiniteMeasure S) (hhh : mid a b c) :
      f i a + f i b = f i c + f i c := by
    have he := congrArg (fun w : Measure S => ∫ x, i x ∂w) hhh
    simpa only [integral_add_measure i.integrable i.integrable,f] using he
  have hSep (a b : CompactRadonFiniteMeasure S) (hne : a ≠ b) : ∃ i, f i a ≠ f i b := by
    by_contra! he
    let : (R a).Regular := a.2
    let : (R b).Regular := b.2
    have hev : R a = R b := Measure.ext_of_integral_eq_on_compactlySupported (μ := R a) (ν := R b) he
    exact hne (Subtype.ext (Subtype.ext hev))
  obtain ⟨z,hz,hzExtreme⟩ := compact_midpoint_face_exists K (compactRadonCarrierFace_isCompact p μ hC)
    (compactRadonCarrierFace_isClosed p μ hC) (compactRadonCarrierFace_nonempty p μ hp hC) mid f
    (fun i => (FiniteMeasure.continuous_integral_continuousMap i).comp continuous_subtype_val)
    hAff (fun x _ y _ => hSep x y)
  let ν := R z
  have hνm : ν.map p = μ := hz.1
  let : ν.Regular := z.2
  have hEaux (σ τ : Measure S) (hσ : IsFiniteMeasure σ) (hτ : IsFiniteMeasure τ)
      (hσR : σ.Regular) (hτR : τ.Regular) (hσm : σ.map p = μ) (hτm : τ.map p = μ)
      (hmid : σ + τ = ν + ν) : σ = ν ∧ τ = ν := by
    let a : CompactRadonFiniteMeasure S := ⟨⟨σ,hσ⟩,hσR⟩
    let b : CompactRadonFiniteMeasure S := ⟨⟨τ,hτ⟩,hτR⟩
    have h := compactRadonCarrierFace_midpoint p μ hp hC (a := a) (b := b) hσm hτm hz hmid
    have he := hzExtreme a h.1 b h.2 hmid
    exact ⟨congrArg R he.1,congrArg R he.2⟩
  let F : Set (Measure S) := {σ | σ.map p = μ}
  have hE : MidpointExtremeLift F ν := compactRadon_midpointExtreme_all_lifts p μ ν hEaux
  have hM : ∀ ⦃σ : Measure S⦄, σ ∈ F → σ.map p = ν.map p :=
    fun {σ} h => (show σ.map p = μ from h).trans hνm.symm
  have hSat : SameMarginalACSaturatedAt p F ν :=
    fun _ _ h => h.trans hνm
  have hT := (midpointExtremeLift_iff_eventTrace p p.continuous.measurable F ν hM hSat).mp hE
  have hAffE := (affineExtremeLift_iff_eventTrace p p.continuous.measurable F ν hM hSat).mpr hT
  let e := measureAlgebraIso_of_eventTrace p.continuous.measurable ν hT
  refine ⟨ν,inferInstance,z.2,hνm,compactRadonCarrierFace_exact_marginal p μ hp hC hz,hAffE,
    e,fun _ => rfl,measureAlgebraIso_mass _ ν hT,?_⟩
  intro u
  exact measureAlgebraPullback_complement p.continuous.measurable ν u

#print axioms compactRadon_carrier_maximizing_extreme
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal NNReal
set_option maxHeartbeats 220000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The topological ingredient in the Stone clopen outer-mass formula:
no measurable or countable basis assumption. -/
theorem compact_has_clopen_neighborhood {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    ∃ D : Clopens X, K ⊆ (D : Set X) ∧ (D : Set X) ⊆ U := by
  classical
  choose D hD₁ hD₂ hD₃ using fun x : K => hB.exists_subset_of_mem_open (hKU x.2) hU
  obtain ⟨E,hE⟩ := hK.elim_finite_subcover D (fun x => (hD₁ x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hD₂ ⟨x,hx⟩⟩)
  refine ⟨⟨⋃ x ∈ E, D x,isClopen_biUnion_finset (fun x _ => hD₁ x)⟩,hE,?_⟩
  exact iUnion₂_subset (fun x _ => hD₃ x)

variable [MeasurableSpace X]
theorem compactRadon_measure_eq_clopen_outer (μ : Measure X) [μ.OuterRegular]
    {K : Set X} (hK : IsCompact K)
    (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    μ K = ⨅ (D : Clopens X) (_ : K ⊆ (D : Set X)), μ (D : Set X) := by
  apply le_antisymm
  · exact le_iInf fun D => le_iInf fun hD => measure_mono hD
  · by_contra! h
    obtain ⟨U,hKU,hU,hμU⟩ := Set.exists_isOpen_lt_of_lt K _ h
    obtain ⟨D,hKD,hDU⟩ := compact_has_clopen_neighborhood hK hU hKU hB
    exact (not_lt_of_ge (iInf_le_of_le D (iInf_le _ hKD)))
      ((measure_mono hDU).trans_lt hμU)

/-- The precise numerical formula after exhibiting the clopen
representation, independently of how the representing Stone spaces
were constructed. -/
theorem compactRadon_carrier_mass_clopen_formula (p : C(S,X)) (μ : Measure X)
    [μ.OuterRegular] {C : Set S} (hC : IsCompact C)
    (hB : IsTopologicalBasis {A : Set X | IsClopen A}) :
    μ (p '' C) = ⨅ (D : Clopens X) (_ : C ⊆ p ⁻¹' (D : Set X)), μ (D : Set X) := by
  simpa only [image_subset_iff] using
    compactRadon_measure_eq_clopen_outer μ (hC.image p.continuous) hB

#print axioms compactRadon_carrier_mass_clopen_formula
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 280000
variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]

/-- The finite Boolean Stone coding only; it deliberately does not
commute with raw countable unions/intersections. -/
structure RawClopenCoding (Ω S : Type*) [MeasurableSpace Ω] [TopologicalSpace S] where
  hat : Set Ω → Set S
  clopen : ∀ A, MeasurableSet A → IsClopen (hat A)
  empty : hat ∅ = ∅
  univ : hat univ = univ
  compl : ∀ A, MeasurableSet A → hat Aᶜ = (hat A)ᶜ
  union : ∀ A B, MeasurableSet A → MeasurableSet B → hat (A ∪ B) = hat A ∪ hat B

variable (H : RawClopenCoding Ω S)

theorem RawClopenCoding.inter {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    H.hat (A ∩ B) = H.hat A ∩ H.hat B := by
  have he : (Aᶜ ∪ Bᶜ)ᶜ = A ∩ B := by ext x; simp
  rw [← he, H.compl _ (hA.compl.union hB.compl),H.union _ _ hA.compl hB.compl,
    H.compl _ hA,H.compl _ hB,compl_union,compl_compl,compl_compl]

theorem RawClopenCoding.sdiff {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    H.hat (A \ B) = H.hat A \ H.hat B := by
  change H.hat (A ∩ Bᶜ) = H.hat A ∩ (H.hat B)ᶜ
  rw [H.inter hA hB.compl,H.compl _ hB]

theorem RawClopenCoding.mono {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ⊆ B) : H.hat A ⊆ H.hat B := by
  have he := H.inter hA hB
  rw [inter_eq_left.mpr h] at he
  exact he.symm ▸ inter_subset_right

variable [MeasurableSpace S] [BorelSpace S]

/-- A finite positive law on Stone gives a genuinely finitely additive
charge on original measurable sets. -/
theorem RawClopenCoding.charge_union (ρ : Measure S) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    ρ (H.hat (A ∪ B)) = ρ (H.hat A) + ρ (H.hat B) := by
  rw [H.union _ _ hA hB]
  apply measure_union _ (H.clopen B hB).isClosed.measurableSet
  rw [disjoint_iff_inter_eq_empty,← H.inter hA hB,disjoint_iff_inter_eq_empty.mp hd,H.empty]

/-- The right side of the printed test, with the raw empty intersection
on Ω and the potentially nonempty Stone intersection on S. -/
def rawEmptyTailNull (ρ : Measure S) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
    ρ (⋂ n, H.hat (A n)) = 0

/-- Finite unions only, both below and above the Stone correspondence. -/
def rawPrefix (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => ∅
  | n+1 => rawPrefix A n ∪ A n

theorem rawPrefix_measurable {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    ∀ n, MeasurableSet (rawPrefix A n)
  | 0 => MeasurableSet.empty
  | n+1 => (rawPrefix_measurable hA n).union (hA n)

omit [MeasurableSpace Ω] in
theorem rawPrefix_monotone (A : ℕ → Set Ω) : Monotone (rawPrefix A) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

omit [MeasurableSpace Ω] in
theorem rawPrefix_subset_total (A : ℕ → Set Ω) (n : ℕ) :
    rawPrefix A n ⊆ ⋃ i, A i := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih => exact union_subset ih (subset_iUnion _ n)

omit [MeasurableSpace S] [BorelSpace S] in
theorem rawPrefix_hats_subset_total (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) :
    H.hat (rawPrefix A n) ⊆ ⋃ i, H.hat (A i) := by
  induction n with
  | zero => simp only [rawPrefix,H.empty,empty_subset]
  | succ n ih =>
    rw [rawPrefix, H.union _ _ (rawPrefix_measurable hA n) (hA n)]
    exact union_subset ih (subset_iUnion (fun i => H.hat (A i)) n)

theorem rawClopen_countable_union_of_tail (ρ : Measure S) (hTail : rawEmptyTailNull H ρ)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    ρ (H.hat (⋃ i, A i)) = ∑' i, ρ (H.hat (A i)) := by
  let U := ⋃ i, A i
  let V := ⋃ i, H.hat (A i)
  let B (n : ℕ) := U \ rawPrefix A n
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hB (n : ℕ) : MeasurableSet (B n) := hU.diff (rawPrefix_measurable hA n)
  have hAnti : Antitone B := fun _ _ h => sdiff_subset_sdiff_right (rawPrefix_monotone A h)
  have hB0 : (⋂ n, B n) = ∅ := by
    ext x
    refine ⟨?_,False.elim⟩
    intro hx
    have hxU := (mem_iInter.mp hx 0).1
    obtain ⟨n,hn⟩ := mem_iUnion.mp hxU
    have hrest := (mem_iInter.mp hx (n+1)).2
    exact hrest (Or.inr hn)
  have hVU : V ⊆ H.hat U := iUnion_subset (fun i => H.mono (hA i) hU (subset_iUnion _ i))
  have he : H.hat U \ V = ⋂ n, H.hat (B n) := by
    ext x
    refine ⟨?_,?_⟩
    · intro hx
      apply mem_iInter.mpr
      intro n
      rw [show B n = U \ rawPrefix A n from rfl,H.sdiff hU (rawPrefix_measurable hA n)]
      exact ⟨hx.1,fun hn => hx.2 (rawPrefix_hats_subset_total H A hA n hn)⟩
    · intro hx
      have hQ (n : ℕ) : x ∈ H.hat U \ H.hat (rawPrefix A n) := by
        have hn := mem_iInter.mp hx n
        rwa [show B n = U \ rawPrefix A n from rfl,H.sdiff hU (rawPrefix_measurable hA n)] at hn
      refine ⟨(hQ 0).1,?_⟩
      intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv
      have hsub : A i ⊆ rawPrefix A (i+1) := subset_union_right
      exact (hQ (i+1)).2 (H.mono (hA i) (rawPrefix_measurable hA _) hsub hi)
  have hnull : ρ (H.hat U \ V) = 0 := he ▸ hTail B hB hAnti hB0
  have hDisjoint : Pairwise (Disjoint on (fun i => H.hat (A i))) := by
    intro i j hij
    rw [Function.onFun,disjoint_iff_inter_eq_empty,← H.inter (hA i) (hA j),
      disjoint_iff_inter_eq_empty.mp (hd hij),H.empty]
  exact (measure_eq_measure_of_null_sdiff hVU hnull).symm.trans
    (measure_iUnion hDisjoint (fun i => (H.clopen _ (hA i)).isClosed.measurableSet))

/-- Exactly the original σ-algebra carries the charge as a measure, iff
all decreasing raw-empty Stone tests have zero mass. -/
theorem rawClopen_charge_countablyAdditive_iff (ρ : Measure S) [IsFiniteMeasure ρ] :
    (∃! ν : Measure Ω, ∀ A : Set Ω, MeasurableSet A → ν A = ρ (H.hat A)) ↔
      rawEmptyTailNull H ρ := by
  refine ⟨?_,?_⟩
  · rintro ⟨ν,hν,_⟩ A hA ha hE
    have hu : ν univ = ρ univ := (hν _ MeasurableSet.univ).trans (congrArg ρ H.univ)
    let : IsFiniteMeasure ν := ⟨hu ▸ measure_lt_top ρ univ⟩
    have hHat : Antitone (fun n => H.hat (A n)) :=
      fun i j hij => H.mono (hA j) (hA i) (ha hij)
    calc
      _ = ⨅ n, ρ (H.hat (A n)) :=
        hHat.measure_iInter (fun n => (H.clopen _ (hA n)).isClosed.measurableSet.nullMeasurableSet)
          ⟨0,measure_ne_top _ _⟩
      _ = ⨅ n, ν (A n) := iInf_congr (fun n => (hν _ (hA n)).symm)
      _ = ν (⋂ n, A n) := (ha.measure_iInter (fun n => (hA n).nullMeasurableSet)
        ⟨0,measure_ne_top _ _⟩).symm
      _ = 0 := hE ▸ measure_empty
  · intro h
    let ν : Measure Ω := Measure.ofMeasurable (fun A _ => ρ (H.hat A))
      (by rw [H.empty,measure_empty])
      (by intro A hA hd; exact rawClopen_countable_union_of_tail H ρ h A hA hd)
    have hν (A : Set Ω) (hA : MeasurableSet A) : ν A = ρ (H.hat A) :=
      Measure.ofMeasurable_apply A hA
    exact ⟨ν,hν,fun _ hu => Measure.ext (fun A hA => (hu A hA).trans (hν A hA).symm)⟩

#print axioms rawClopen_charge_countablyAdditive_iff
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 360000

variable {Ω : Type*}

/-- A concrete Boolean algebra of actual subsets, with no countable
closure assumed. -/
structure ConcreteSetAlgebra (Ω : Type*) where
  events : Set (Set Ω)
  empty_mem : ∅ ∈ events
  compl_mem : ∀ ⦃A⦄, A ∈ events → Aᶜ ∈ events
  union_mem : ∀ ⦃A B⦄, A ∈ events → B ∈ events → A ∪ B ∈ events

variable (A : ConcreteSetAlgebra Ω)

abbrev ConcreteSetAlgebra.Event := ↥A.events
theorem ConcreteSetAlgebra.univ_mem : univ ∈ A.events := by
  have he := A.compl_mem A.empty_mem
  rwa [compl_empty] at he

theorem ConcreteSetAlgebra.inter_mem {U V : Set Ω} (hU : U ∈ A.events) (hV : V ∈ A.events) :
    U ∩ V ∈ A.events := by
  have h := A.compl_mem (A.union_mem (A.compl_mem hU) (A.compl_mem hV))
  simpa using h

theorem ConcreteSetAlgebra.biInter_mem {I : Type*} (s : Finset I)
    (f : I → A.Event) : (⋂ i ∈ s, (f i).1) ∈ A.events := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.univ_mem
  | @insert i s hi ih =>
    simpa only [Finset.mem_insert,iInter_iInter_eq_or_left] using A.inter_mem (f i).2 ih

theorem ConcreteSetAlgebra.biUnion_mem {I : Type*} (s : Finset I)
    (f : I → A.Event) : (⋃ i ∈ s, (f i).1) ∈ A.events := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.empty_mem
  | @insert i s hi ih =>
    simpa only [Finset.mem_insert,iUnion_iUnion_eq_or_left] using A.union_mem (f i).2 ih

noncomputable def rawStoneEval (x : Ω) (u : A.Event) : Bool := by
  classical
  exact if x ∈ u.1 then true else false

/-- The Stone space of a concrete set algebra, realized as the closed
space of Boolean profiles generated by point evaluations. -/
abbrev RawStoneSpace := ↥(closure (range (rawStoneEval A)))
instance : CompactSpace (RawStoneSpace A) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

noncomputable def rawStonePoint (x : Ω) : RawStoneSpace A :=
  ⟨rawStoneEval A x,subset_closure (mem_range_self _)⟩

theorem rawStonePoint_dense : DenseRange (rawStonePoint A) := by
  intro u
  rw [closure_subtype, ← range_comp]
  exact u.2

def rawStoneHat (u : A.Event) : Set (RawStoneSpace A) := {x | x.1 u = true}

theorem rawStoneHat_isClopen (u : A.Event) : IsClopen (rawStoneHat A u) :=
  (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply u).comp continuous_subtype_val)

theorem rawStoneHat_at_point (u : A.Event) (x : Ω) :
    rawStonePoint A x ∈ rawStoneHat A u ↔ x ∈ u.1 := by
  classical
  change (if x ∈ u.1 then true else false) = true ↔ x ∈ u.1
  by_cases h : x ∈ u.1 <;> simp [h]

theorem rawStoneHat_preimage (u : A.Event) : rawStonePoint A ⁻¹' rawStoneHat A u = u.1 :=
  Set.ext (fun x => rawStoneHat_at_point A u x)

/-- A clopen on the concrete Stone space is determined by its raw trace. -/
theorem rawStone_clopen_eq_of_trace {U V : Set (RawStoneSpace A)}
    (hU : IsClopen U) (hV : IsClopen V) (h : rawStonePoint A ⁻¹' U = rawStonePoint A ⁻¹' V) :
    U = V := by
  have ho : IsOpen ((U ∩ Vᶜ) ∪ (V ∩ Uᶜ)) :=
    (hU.isOpen.inter hV.isClosed.isOpen_compl).union (hV.isOpen.inter hU.isClosed.isOpen_compl)
  apply Set.ext
  intro x
  by_contra hneq
  have hex : ((U ∩ Vᶜ) ∪ (V ∩ Uᶜ)).Nonempty := ⟨x,by
    simp only [mem_union,mem_inter_iff,mem_compl_iff]; tauto⟩
  have hD : Dense (range (rawStonePoint A)) := rawStonePoint_dense A
  obtain ⟨y,hy,hy'⟩ := hD.exists_mem_open ho hex
  obtain ⟨z,rfl⟩ := hy
  have hx : rawStonePoint A z ∈ U ↔ rawStonePoint A z ∈ V :=
    Iff.of_eq (congrArg (fun W : Set Ω => z ∈ W) h)
  simp only [mem_union,mem_inter_iff,mem_compl_iff] at hy'
  tauto

theorem rawStoneHat_empty : rawStoneHat A ⟨∅,A.empty_mem⟩ = ∅ := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _) isClopen_empty
  rw [rawStoneHat_preimage]
  rfl

theorem rawStoneHat_univ : rawStoneHat A ⟨univ,A.univ_mem⟩ = univ := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _) isClopen_univ
  rw [rawStoneHat_preimage]
  rfl

theorem rawStoneHat_compl (u : A.Event) :
    rawStoneHat A ⟨u.1ᶜ,A.compl_mem u.2⟩ = (rawStoneHat A u)ᶜ := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _) (rawStoneHat_isClopen A _).compl
  rw [preimage_compl,rawStoneHat_preimage,rawStoneHat_preimage]

theorem rawStoneHat_union (u v : A.Event) :
    rawStoneHat A ⟨u.1 ∪ v.1,A.union_mem u.2 v.2⟩ = rawStoneHat A u ∪ rawStoneHat A v := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _)
    ((rawStoneHat_isClopen A _).union (rawStoneHat_isClopen A _))
  rw [preimage_union,rawStoneHat_preimage,rawStoneHat_preimage,rawStoneHat_preimage]

theorem rawStoneHat_order_iff (u v : A.Event) :
    rawStoneHat A u ⊆ rawStoneHat A v ↔ u.1 ⊆ v.1 := by
  constructor
  · intro hs x hx
    exact (rawStoneHat_at_point A v x).mp (hs ((rawStoneHat_at_point A u x).mpr hx))
  · intro hs
    have he : rawStoneHat A u ∪ rawStoneHat A v = rawStoneHat A v := by
      rw [← rawStoneHat_union]
      apply congrArg (rawStoneHat A)
      exact Subtype.ext (union_eq_right.mpr hs)
    exact he ▸ subset_union_left

#print axioms rawStoneHat_order_iff
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal
set_option maxHeartbeats 350000
variable {Ω : Type*} (A : ConcreteSetAlgebra Ω)

theorem rawStoneHat_biInter {I : Type*} (e : Finset I) (u : I → A.Event) :
    rawStoneHat A ⟨⋂ i ∈ e, (u i).1,A.biInter_mem e u⟩ = ⋂ i ∈ e, rawStoneHat A (u i) := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _)
    (isClopen_biInter_finset (fun i _ => rawStoneHat_isClopen A (u i)))
  simp only [preimage_iInter,rawStoneHat_preimage]

theorem rawStoneHat_biUnion {I : Type*} (e : Finset I) (u : I → A.Event) :
    rawStoneHat A ⟨⋃ i ∈ e, (u i).1,A.biUnion_mem e u⟩ = ⋃ i ∈ e, rawStoneHat A (u i) := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _)
    (isClopen_biUnion_finset (fun i _ => rawStoneHat_isClopen A (u i)))
  simp only [preimage_iUnion,rawStoneHat_preimage]

/-- The event clopens form a basis: separate one point from each point
of the compact closed complement, and use a finite subcover. -/
theorem rawStoneHat_basis : IsTopologicalBasis (range (rawStoneHat A)) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨u,rfl⟩
    exact (rawStoneHat_isClopen A u).isOpen
  · intro x U hx hU
    have hSep (y : ↥(Uᶜ : Set (RawStoneSpace A))) : ∃ u : A.Event, x ∈ rawStoneHat A u ∧ y.1 ∉ rawStoneHat A u := by
      have hxy : x ≠ y.1 := fun e => y.2 (e ▸ hx)
      have hn : x.1 ≠ y.1.1 := fun he => hxy (Subtype.ext he)
      obtain ⟨u,hu⟩ : ∃ u, x.1 u ≠ y.1.1 u := by
        by_contra! hh
        exact hn (funext hh)
      by_cases hxt : x.1 u = true
      · exact ⟨u,hxt,fun hyt => hu (hxt.trans hyt.symm)⟩
      · have hyt : y.1.1 u = true := by
          cases ex : x.1 u <;> cases ey : y.1.1 u <;> simp_all
        refine ⟨⟨u.1ᶜ,A.compl_mem u.2⟩,?_⟩
        rw [rawStoneHat_compl]
        exact ⟨hxt,fun hy => hy hyt⟩
    choose u hu hn using hSep
    obtain ⟨e,he⟩ := (hU.isClosed_compl.isCompact : IsCompact Uᶜ).elim_finite_subcover
      (fun y : ↥(Uᶜ : Set (RawStoneSpace A)) => (rawStoneHat A (u y))ᶜ)
      (fun y => (rawStoneHat_isClopen A (u y)).isClosed.isOpen_compl)
      (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hn ⟨y,hy⟩⟩)
    let R : A.Event := ⟨⋂ j ∈ e, (u j).1,A.biInter_mem e u⟩
    refine ⟨rawStoneHat A R,mem_range_self R,?_⟩
    have heq : rawStoneHat A R = ⋂ j ∈ e, rawStoneHat A (u j) := rawStoneHat_biInter A e u
    rw [heq]
    refine ⟨mem_iInter₂.mpr (fun j _ => hu j),?_⟩
    intro y hy
    by_contra hny
    obtain ⟨j,hj,hjn⟩ := mem_iUnion₂.mp (he hny)
    exact hjn (mem_iInter₂.mp hy j hj)

/-- Surjectivity is on the entire clopen algebra, not just generators. -/
theorem rawStoneHat_surj_clopen {C : Set (RawStoneSpace A)} (hC : IsClopen C) :
    ∃ u : A.Event, rawStoneHat A u = C := by
  classical
  have hLoc (x : C) : ∃ u : A.Event, x.1 ∈ rawStoneHat A u ∧ rawStoneHat A u ⊆ C := by
    obtain ⟨U,⟨u,rfl⟩,hx,hu⟩ := (rawStoneHat_basis A).exists_subset_of_mem_open x.2 hC.isOpen
    exact ⟨u,hx,hu⟩
  choose u hx hU using hLoc
  obtain ⟨e,he⟩ := hC.isClosed.isCompact.elim_finite_subcover
    (fun x : C => rawStoneHat A (u x)) (fun x => (rawStoneHat_isClopen A _).isOpen)
    (fun x hh => mem_iUnion.mpr ⟨⟨x,hh⟩,hx ⟨x,hh⟩⟩)
  refine ⟨⟨⋃ i ∈ e, (u i).1,A.biUnion_mem e u⟩,?_⟩
  rw [rawStoneHat_biUnion]
  exact le_antisymm (iUnion₂_subset (fun i _ => hU i)) he

variable {B : ConcreteSetAlgebra Ω}
def rawStoneCoordRestrict (h : A.events ⊆ B.events) (v : B.Event → Bool) : A.Event → Bool :=
  fun x => v ⟨x.1,h x.2⟩

theorem continuous_rawStoneCoordRestrict (h : A.events ⊆ B.events) :
    Continuous (rawStoneCoordRestrict A h) :=
  continuous_pi (fun x : A.Event => continuous_apply (⟨x.1,h x.2⟩ : B.Event))

/-- Restricting Stone characters along an actual algebra inclusion is a
continuous surjection. This uses compactness, not a pointwise selector. -/
noncomputable def rawStoneRestrict (h : A.events ⊆ B.events) :
    C(RawStoneSpace B,RawStoneSpace A) := by
  have hRange : rawStoneCoordRestrict A h '' range (rawStoneEval B) = range (rawStoneEval A) := by
    rw [← range_comp]
    rfl
  let f : RawStoneSpace B → (A.Event → Bool) := rawStoneCoordRestrict A h ∘ Subtype.val
  have hf : Continuous f := (continuous_rawStoneCoordRestrict A h).comp continuous_subtype_val
  have hmem (x : RawStoneSpace B) : f x ∈ closure (range (rawStoneEval A)) := by
    rw [← hRange]
    exact image_closure_subset_closure_image (continuous_rawStoneCoordRestrict A h) ⟨x.1,x.2,rfl⟩
  exact ⟨fun x => ⟨f x,hmem x⟩,hf.subtype_mk _⟩

theorem rawStoneRestrict_surjective (h : A.events ⊆ B.events) : Surjective (rawStoneRestrict A h) := by
  intro y
  let f : RawStoneSpace B → A.Event → Bool := rawStoneCoordRestrict A h ∘ Subtype.val
  have hf := (continuous_rawStoneCoordRestrict A h).comp
    (continuous_subtype_val : Continuous (Subtype.val : RawStoneSpace B → (B.Event → Bool)))
  have hC : IsClosed (range f) := (isCompact_range hf).isClosed
  have he : range (rawStoneEval A) ⊆ range f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨rawStonePoint B x,rfl⟩
  obtain ⟨z,hz⟩ := closure_minimal he hC y.2
  exact ⟨z,Subtype.ext hz⟩

theorem rawStoneRestrict_hat (h : A.events ⊆ B.events) (u : A.Event) :
    (rawStoneRestrict A h) ⁻¹' rawStoneHat A u = rawStoneHat B ⟨u.1,h u.2⟩ := rfl

#print axioms rawStoneHat_surj_clopen
#print axioms rawStoneRestrict_surjective
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal NNReal
set_option maxHeartbeats 260000
variable {Ω : Type*}

/-- Use the full Borel σ-field of the possibly nonmetrizable Stone
space, not the coordinate-generated product σ-field. -/
local instance rawStoneBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance rawStoneBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) :=
  ⟨rfl⟩

theorem rawStoneHat_basis_all_clopens (A : ConcreteSetAlgebra Ω) :
    IsTopologicalBasis {K : Set (RawStoneSpace A) | IsClopen K} := by
  have h : range (rawStoneHat A) = {K | IsClopen K} := by
    ext K
    exact ⟨fun ⟨u,he⟩ => he ▸ rawStoneHat_isClopen A u,rawStoneHat_surj_clopen A⟩
  exact h ▸ rawStoneHat_basis A

/-- Literal clopen least-cover formula for an algebra inclusion's
surjective Stone map. The infimum is over original events containing R. -/
theorem actualStone_outer_mass_formula (A B : ConcreteSetAlgebra Ω)
    (h : A.events ⊆ B.events) (μ : Measure (RawStoneSpace A)) [μ.OuterRegular]
    (R : B.Event) :
    μ (rawStoneRestrict A h '' rawStoneHat B R) =
      ⨅ (M : A.Event) (_ : R.1 ⊆ M.1), μ (rawStoneHat A M) := by
  rw [compactRadon_carrier_mass_clopen_formula (rawStoneRestrict A h) μ
    (rawStoneHat_isClopen B R).isClosed.isCompact (rawStoneHat_basis_all_clopens A)]
  have he (M : A.Event) :
      rawStoneHat B R ⊆ (rawStoneRestrict A h) ⁻¹' rawStoneHat A M ↔ R.1 ⊆ M.1 := by
    rw [rawStoneRestrict_hat]
    exact rawStoneHat_order_iff B R ⟨M.1,h M.2⟩
  apply le_antisymm
  · refine le_iInf (fun M => le_iInf (fun hM => ?_))
    let D : Clopens (RawStoneSpace A) := ⟨rawStoneHat A M,rawStoneHat_isClopen A M⟩
    exact iInf_le_of_le D (iInf_le _ ((he M).mpr hM))
  · refine le_iInf (fun D => le_iInf (fun hD => ?_))
    obtain ⟨M,hM⟩ := rawStoneHat_surj_clopen A D.isClopen
    rw [← hM] at hD ⊢
    exact iInf_le_of_le M (iInf_le _ ((he M).mp hD))

variable [MeasurableSpace Ω]

/-- The algebra consists of the measurable sets on the original Ω,
with no identification modulo any measure. -/
def measurableConcreteSetAlgebra (Ω : Type*) [MeasurableSpace Ω] : ConcreteSetAlgebra Ω :=
  ⟨{U | MeasurableSet U},MeasurableSet.empty,
    (by intro U hU; exact hU.compl),(by intro U V hU hV; exact hU.union hV)⟩

noncomputable def rawMeasurableStoneCoding :
    RawClopenCoding Ω (RawStoneSpace (measurableConcreteSetAlgebra Ω)) := by
  classical
  let A := measurableConcreteSetAlgebra Ω
  let H (U : Set Ω) : Set (RawStoneSpace A) := if h : MeasurableSet U then rawStoneHat A ⟨U,h⟩ else ∅
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro U hU
    simpa only [H,dite_eq_left hU] using rawStoneHat_isClopen A ⟨U,hU⟩
  · simpa only [H,dite_eq_left MeasurableSet.empty] using rawStoneHat_empty A
  · simpa only [H,dite_eq_left MeasurableSet.univ] using rawStoneHat_univ A
  · intro U hU
    simpa only [H,dite_eq_left hU,dite_eq_left hU.compl] using rawStoneHat_compl A ⟨U,hU⟩
  · intro U V hU hV
    simpa only [H,dite_eq_left hU,dite_eq_left hV,dite_eq_left (hU.union hV)] using
      rawStoneHat_union A ⟨U,hU⟩ ⟨V,hV⟩

theorem rawMeasurableStoneCoding_hat {U : Set Ω} (hU : MeasurableSet U) :
    (rawMeasurableStoneCoding (Ω := Ω)).hat U =
      rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U,hU⟩ := by
  classical
  change (if h : MeasurableSet U then rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U,h⟩ else ∅) = _
  rw [dite_eq_left hU]

/-- The printed raw σ-algebra criterion on the actual constructed Stone
space, evaluated on the full Borel space upstairs. -/
theorem actualStone_raw_charge_countablyAdditive_iff
    (ρ : Measure (RawStoneSpace (measurableConcreteSetAlgebra Ω))) [IsFiniteMeasure ρ] :
    (∃! ν : Measure Ω, ∀ (U : Set Ω) (hU : MeasurableSet U),
      ν U = ρ (rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U,hU⟩)) ↔
    ∀ (U : ℕ → Set Ω) (hU : ∀ n, MeasurableSet (U n)), Antitone U → (⋂ n, U n) = ∅ →
      ρ (⋂ n, rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U n,hU n⟩) = 0 := by
  let H := rawMeasurableStoneCoding (Ω := Ω)
  have hL :
      (∃! ν : Measure Ω, ∀ (U : Set Ω) (hU : MeasurableSet U),
        ν U = ρ (rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U,hU⟩)) ↔
      (∃! ν : Measure Ω, ∀ (U : Set Ω), MeasurableSet U → ν U = ρ (H.hat U)) :=
    by
      constructor
      · rintro ⟨ν,hν,hn⟩
        exact ⟨ν,fun U hU => (hν U hU).trans (congrArg ρ (rawMeasurableStoneCoding_hat hU)).symm,
          fun w hw => hn w (fun U hU => (hw U hU).trans (congrArg ρ (rawMeasurableStoneCoding_hat hU)))⟩
      · rintro ⟨ν,hν,hn⟩
        exact ⟨ν,fun U hU => (hν U hU).trans (congrArg ρ (rawMeasurableStoneCoding_hat hU)),
          fun w hw => hn w (fun U hU => (hw U hU).trans (congrArg ρ (rawMeasurableStoneCoding_hat hU)).symm)⟩
  exact hL.trans ((rawClopen_charge_countablyAdditive_iff H ρ).trans (Iff.intro
      (fun ht U hU hm hz => by
        have h := ht U hU hm hz
        simpa only [show ∀ n, H.hat (U n) =
          rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U n,hU n⟩ from
            fun n => rawMeasurableStoneCoding_hat (hU n)] using h)
      (fun ht U hU hm hz => by
        have h := ht U hU hm hz
        simpa only [show ∀ n, H.hat (U n) =
          rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U n,hU n⟩ from
            fun n => rawMeasurableStoneCoding_hat (hU n)] using h)))

#print axioms actualStone_outer_mass_formula
#print axioms actualStone_raw_charge_countablyAdditive_iff
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option maxHeartbeats 420000
variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [T2Space S]
variable [MeasurableSpace S] [BorelSpace S]

omit [BorelSpace S] in
/-- Clopens determine finite regular measures on a clopen-basis space.
This needs regularity; agreement on clopen evaluations alone is not a
countable-generation claim about Borel events. -/
theorem finiteRegular_eq_of_clopen_basis (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular] (hB : IsTopologicalBasis {C : Set S | IsClopen C})
    (he : ∀ C : Set S, IsClopen C → μ C = ν C) : μ = ν := by
  apply Measure.ext
  intro A hA
  apply Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq
    Measure.InnerRegular.innerRegular Measure.InnerRegular.innerRegular _ hA
  intro K hK
  rw [compactRadon_measure_eq_clopen_outer μ hK hB,compactRadon_measure_eq_clopen_outer ν hK hB]
  exact iInf_congr (fun D => iInf_congr (fun _ => he D D.isClopen))

/-- The signed counterpart of the raw empty-tail test. Necessity is
tested on every clopen piece of each tail intersection, and then
uses regularity to eliminate cancellation. -/
theorem rawClopen_signed_countablyAdditive_iff (H : RawClopenCoding Ω S)
    (θ : SignedMeasure S) [θ.toJordanDecomposition.posPart.Regular]
    [θ.toJordanDecomposition.negPart.Regular]
    (hB : IsTopologicalBasis {C : Set S | IsClopen C})
    (hSurj : ∀ D : Set S, IsClopen D → ∃ A : Set Ω, MeasurableSet A ∧ H.hat A = D) :
    (∃ v : SignedMeasure Ω, ∀ A : Set Ω, MeasurableSet A → v A = θ (H.hat A)) ↔
      rawEmptyTailNull H θ.totalVariation := by
  let P := θ.toJordanDecomposition.posPart
  let N := θ.toJordanDecomposition.negPart
  refine ⟨?_,?_⟩
  · rintro ⟨v,hv⟩ A hA hAnti hA0
    let F := ⋂ n, H.hat (A n)
    have hF : MeasurableSet F := MeasurableSet.iInter (fun n => (H.clopen _ (hA n)).isClosed.measurableSet)
    have hZero (D : Set S) (hD : IsClopen D) : θ (F ∩ D) = 0 := by
      obtain ⟨C,hC,hCD⟩ := hSurj D hD
      let B (n : ℕ) := A n ∩ C
      let Z (n : ℕ) := H.hat (B n)
      have hBs (n : ℕ) : MeasurableSet (B n) := (hA n).inter hC
      have hBa : Antitone B := fun _ _ h => inter_subset_inter (hAnti h) Subset.rfl
      have hZa : Antitone Z := fun i j hij => H.mono (hBs j) (hBs i) (hBa hij)
      have hZs (n : ℕ) : MeasurableSet (Z n) := (H.clopen _ (hBs n)).isClosed.measurableSet
      have h0 : (⋂ n, B n) = ∅ := by
        change (⋂ n, A n ∩ C) = _
        rw [← iInter_inter, hA0,empty_inter]
      have hZF : (⋂ n, Z n) = F ∩ D := by
        change (⋂ n, H.hat (A n ∩ C)) = (⋂ n, H.hat (A n)) ∩ D
        rw [iInter_inter]
        exact iInter_congr (fun n => (H.inter (hA n) hC).trans (congrArg (fun T => H.hat (A n) ∩ T) hCD))
      have h₁ := VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat (v := v) hBa hBs
      have h₂ := VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat (v := θ) hZa hZs
      rw [h0,VectorMeasure.empty] at h₁
      rw [hZF] at h₂
      have hEq : (fun n => v (B n)) = (fun n => θ (Z n)) := funext (fun n => hv _ (hBs n))
      rw [hEq] at h₁
      exact tendsto_nhds_unique h₂ h₁
    let : (P.restrict F).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    let : (N.restrict F).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    have hPN : P.restrict F = N.restrict F := by
      apply finiteRegular_eq_of_clopen_basis _ _ hB
      intro D hD
      have he := (θ.apply_eq_posPart_real_sub_negPart_real (hF.inter hD.isClosed.measurableSet)).symm.trans
        (hZero D hD)
      have heq : P.real (F ∩ D) = N.real (F ∩ D) := sub_eq_zero.mp he
      rw [Measure.restrict_apply hD.isClosed.measurableSet,Measure.restrict_apply hD.isClosed.measurableSet,
        inter_comm D F]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
    have hsing : P.restrict F ⟂ₘ N.restrict F :=
      θ.toJordanDecomposition.mutuallySingular.mono Measure.restrict_le_self Measure.restrict_le_self
    have hp0 : P.restrict F = 0 :=
      (Measure.MutuallySingular.self_iff _).mp (hPN.symm ▸ hsing)
    have hn0 : N.restrict F = 0 := hPN.symm.trans hp0
    change (P + N) F = 0
    rw [Measure.add_apply,← Measure.restrict_apply_univ F,← Measure.restrict_apply_univ (μ := N) F,
      hp0,hn0]
    simp
  · intro h
    have hP : rawEmptyTailNull H P := fun A hA hAnti hEmpty => by
      have hz := h A hA hAnti hEmpty
      change (P + N) _ = 0 at hz
      exact (add_eq_zero.mp (by simpa only [Measure.add_apply] using hz)).1
    have hN : rawEmptyTailNull H N := fun A hA hAnti hEmpty => by
      have hz := h A hA hAnti hEmpty
      change (P + N) _ = 0 at hz
      exact (add_eq_zero.mp (by simpa only [Measure.add_apply] using hz)).2
    obtain ⟨p,hp,_⟩ := (rawClopen_charge_countablyAdditive_iff H P).mpr hP
    obtain ⟨n,hn,_⟩ := (rawClopen_charge_countablyAdditive_iff H N).mpr hN
    let : IsFiniteMeasure p := ⟨by rw [hp _ MeasurableSet.univ,H.univ]; exact measure_lt_top _ _⟩
    let : IsFiniteMeasure n := ⟨by rw [hn _ MeasurableSet.univ,H.univ]; exact measure_lt_top _ _⟩
    refine ⟨p.toSignedMeasure - n.toSignedMeasure,?_⟩
    intro A hA
    rw [_root_.sub_apply,Measure.toSignedMeasure_apply,Measure.toSignedMeasure_apply,
      ite_eq_left hA,ite_eq_left hA, measureReal_def,measureReal_def,hp A hA,hn A hA]
    exact (θ.apply_eq_posPart_real_sub_negPart_real (H.clopen A hA).isClosed.measurableSet).symm

#print axioms rawClopen_signed_countablyAdditive_iff
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option maxHeartbeats 260000
variable {Ω : Type*}
local instance rawStoneBorelExact (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance rawStoneBorelSpaceExact (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) :=
  ⟨rfl⟩

/-- Literal §11.7 restriction is pushforward, in both directions after
representing the charges by finite regular Borel laws. -/
theorem actualStone_restrict_charge_iff (A B : ConcreteSetAlgebra Ω)
    (h : A.events ⊆ B.events) (μ : Measure (RawStoneSpace A)) (ν : Measure (RawStoneSpace B))
    [IsFiniteMeasure μ] [μ.Regular] [IsFiniteMeasure ν] [ν.Regular] :
    ν.map (rawStoneRestrict A h) = μ ↔
      ∀ u : A.Event, ν (rawStoneHat B ⟨u.1,h u.2⟩) = μ (rawStoneHat A u) := by
  let p := rawStoneRestrict A h
  have hEval (u : A.Event) : ν.map p (rawStoneHat A u) = ν (rawStoneHat B ⟨u.1,h u.2⟩) := by
    rw [Measure.map_apply p.continuous.measurable (rawStoneHat_isClopen A u).isClosed.measurableSet]
    rw [rawStoneRestrict_hat]
  constructor
  · intro he u
    exact (hEval u).symm.trans (congrArg (fun ζ : Measure (RawStoneSpace A) => ζ (rawStoneHat A u)) he)
  · intro he
    let : (ν.map p).InnerRegular := Measure.InnerRegular.map_of_continuous p.continuous
    let : (ν.map p).Regular := regular_of_finite_innerRegular _
    apply finiteRegular_eq_of_clopen_basis _ _ (rawStoneHat_basis_all_clopens A)
    intro C hC
    obtain ⟨u,rfl⟩ := rawStoneHat_surj_clopen A hC
    exact (hEval u).trans (he u)

variable [MeasurableSpace Ω]

theorem actualStone_signed_charge_countablyAdditive_iff
    (θ : SignedMeasure (RawStoneSpace (measurableConcreteSetAlgebra Ω)))
    [θ.toJordanDecomposition.posPart.Regular] [θ.toJordanDecomposition.negPart.Regular] :
    (∃ v : SignedMeasure Ω, ∀ (U : Set Ω) (hU : MeasurableSet U),
      v U = θ (rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U,hU⟩)) ↔
    ∀ (U : ℕ → Set Ω) (hU : ∀ n, MeasurableSet (U n)), Antitone U → (⋂ n, U n) = ∅ →
      θ.totalVariation (⋂ n, rawStoneHat (measurableConcreteSetAlgebra Ω) ⟨U n,hU n⟩) = 0 := by
  let A := measurableConcreteSetAlgebra Ω
  let H := rawMeasurableStoneCoding (Ω := Ω)
  have hs (C : Set (RawStoneSpace A)) (hC : IsClopen C) :
      ∃ U : Set Ω, MeasurableSet U ∧ H.hat U = C := by
    obtain ⟨u,hu⟩ := rawStoneHat_surj_clopen A hC
    exact ⟨u.1,u.2,(rawMeasurableStoneCoding_hat u.2).trans hu⟩
  have he := rawClopen_signed_countablyAdditive_iff H θ (rawStoneHat_basis_all_clopens A) hs
  refine Iff.trans ?_ (he.trans ?_)
  · constructor
    · rintro ⟨v,hv⟩
      exact ⟨v,fun U hU => (hv U hU).trans (congrArg θ (rawMeasurableStoneCoding_hat hU)).symm⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,fun U hU => (hv U hU).trans (congrArg θ (rawMeasurableStoneCoding_hat hU))⟩
  · constructor <;> intro ht U hU hAnti h0
    · have hv := ht U hU hAnti h0
      simpa only [show ∀ n, H.hat (U n) =
        rawStoneHat A ⟨U n,hU n⟩ from fun n => rawMeasurableStoneCoding_hat (hU n)] using hv
    · have hv := ht U hU hAnti h0
      simpa only [show ∀ n, H.hat (U n) =
        rawStoneHat A ⟨U n,hU n⟩ from fun n => rawMeasurableStoneCoding_hat (hU n)] using hv

#print axioms actualStone_restrict_charge_iff
#print axioms actualStone_signed_charge_countablyAdditive_iff
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 400000
variable {Ω : Type*}

/-- A finite positive charge on the actual events of a concrete Boolean algebra.
No countable additivity or topological regularity is imposed on the charge. -/
structure FinitePositiveEventCharge (A : ConcreteSetAlgebra Ω) where
  value : A.Event → ℝ≥0∞
  empty : value ⟨∅, A.empty_mem⟩ = 0
  finite_univ : value ⟨univ, A.univ_mem⟩ ≠ ∞
  add_disjoint : ∀ (u v : A.Event), Disjoint u.1 v.1 →
    value ⟨u.1 ∪ v.1, A.union_mem u.2 v.2⟩ = value u + value v

variable {A : ConcreteSetAlgebra Ω} (c : FinitePositiveEventCharge A)

theorem FinitePositiveEventCharge.mono {u v : A.Event} (h : u.1 ⊆ v.1) :
    c.value u ≤ c.value v := by
  let w : A.Event := ⟨v.1 ∩ u.1ᶜ, A.inter_mem v.2 (A.compl_mem u.2)⟩
  have hd : Disjoint u.1 w.1 := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  have he : (⟨u.1 ∪ w.1, A.union_mem u.2 w.2⟩ : A.Event) = v := by
    apply Subtype.ext
    change u.1 ∪ (v.1 ∩ u.1ᶜ) = v.1
    ext x
    have hh := @h x
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [← he, c.add_disjoint u w hd]
  exact le_add_right (le_refl _)

theorem FinitePositiveEventCharge.finite (u : A.Event) : c.value u ≠ ∞ :=
  ne_top_of_le_ne_top c.finite_univ (c.mono (Set.subset_univ _))

theorem FinitePositiveEventCharge.biUnion_sum {I : Type*} (s : Finset I) (f : I → A.Event)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).1 (f j).1) :
    c.value ⟨⋃ i ∈ s, (f i).1, A.biUnion_mem s f⟩ = ∑ i ∈ s, c.value (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⟨⋃ i ∈ (∅ : Finset I), (f i).1, A.biUnion_mem ∅ f⟩ : A.Event) =
        ⟨∅, A.empty_mem⟩ := Subtype.ext (by simp)
    simp [c.empty]
  | @insert i s hi ih =>
    let w : A.Event := ⟨⋃ j ∈ s, (f j).1, A.biUnion_mem s f⟩
    have he : (⟨⋃ j ∈ insert i s, (f j).1, A.biUnion_mem (insert i s) f⟩ : A.Event) =
        ⟨(f i).1 ∪ w.1, A.union_mem (f i).2 w.2⟩ := Subtype.ext (by
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, w])
    have hd1 : Disjoint (f i).1 w.1 := Set.disjoint_iUnion₂_right.mpr (fun j hj =>
      hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun he => hi (he ▸ hj)))
    rw [he, c.add_disjoint _ _ hd1, Finset.sum_insert hi]
    congr 1
    exact ih (fun j hj k hk hne => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)

/-- The raw atom for one finite clopen pattern. An empty pattern cell has zero charge. -/
noncomputable def rawStonePatternCell (A : ConcreteSetAlgebra Ω) (s : Finset A.Event)
    (t : s → Bool) : A.Event := by
  classical
  let f : s → A.Event := fun i => if t i = true then i.1 else ⟨(i.1).1ᶜ,A.compl_mem (i.1).2⟩
  exact ⟨⋂ i ∈ (Finset.univ : Finset s), (f i).1, A.biInter_mem Finset.univ f⟩

theorem mem_rawStonePatternCell (s : Finset A.Event) (t : s → Bool) (x : Ω) :
    x ∈ (rawStonePatternCell A s t).1 ↔ (fun i : s => rawStoneEval A x i.1) = t := by
  classical
  change x ∈ ⋂ i ∈ (Finset.univ : Finset s),
      (if t i = true then i.1 else ⟨(i.1).1ᶜ,A.compl_mem (i.1).2⟩ : A.Event).1 ↔ _
  simp only [Set.mem_iInter₂, Finset.mem_univ, forall_true_left, funext_iff]
  apply forall_congr'
  intro i
  cases ht : t i <;> by_cases h : x ∈ (i.1).1 <;> simp [rawStoneEval, h]

theorem rawStonePatternCells_disjoint (s : Finset A.Event) {t u : s → Bool} (h : t ≠ u) :
    Disjoint (rawStonePatternCell A s t).1 (rawStonePatternCell A s u).1 :=
  Set.disjoint_left.mpr (fun x hx hy => h
    (((mem_rawStonePatternCell s t x).mp hx).symm.trans ((mem_rawStonePatternCell s u x).mp hy)))

theorem rawStonePatternCells_union (s : Finset A.Event) :
    (⋃ t ∈ (Finset.univ : Finset (s → Bool)), (rawStonePatternCell A s t).1) = univ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion₂.mpr
    ⟨(fun i : s => rawStoneEval A x i.1), Finset.mem_univ _, (mem_rawStonePatternCell _ _ _).mpr rfl⟩⟩

theorem rawStonePatternCells_select (s : Finset A.Event) (i : s) :
    (⋃ t ∈ ((Finset.univ : Finset (s → Bool)).filter (fun t => t i = true)),
      (rawStonePatternCell A s t).1) = (i.1).1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp hx
    have hb := (Finset.mem_filter.mp ht).2
    have hv := congrFun ((mem_rawStonePatternCell s t x).mp hx) i
    exact (rawStoneHat_at_point A i.1 x).mp (hv.trans hb)
  · intro hx
    let t : s → Bool := fun i => rawStoneEval A x i.1
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (rawStoneHat_at_point A i.1 x).mpr hx⟩,
      (mem_rawStonePatternCell s t x).mpr rfl⟩

local instance stoneBorelCharge (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) :=
  borel (RawStoneSpace A)
local instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Finite atomic witness, before Radonizing: there is one mass-weighted
point evaluation for every nonempty atom of the finite partition. -/
noncomputable def rawChargePatternMeasure (s : Finset A.Event) (t : s → Bool) :
    Measure (RawStoneSpace A) := by
  classical
  let u := rawStonePatternCell A s t
  exact if h : u.1.Nonempty then c.value u • Measure.dirac (rawStonePoint A h.some) else 0

theorem rawChargePatternMeasure_apply (s : Finset A.Event) (t : s → Bool) :
    rawChargePatternMeasure c s t univ = c.value (rawStonePatternCell A s t) := by
  classical
  unfold rawChargePatternMeasure
  dsimp only
  split
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  · rename_i h
    have he : rawStonePatternCell A s t = ⟨∅, A.empty_mem⟩ :=
      Subtype.ext (Set.not_nonempty_iff_eq_empty.mp h)
    simp [he, c.empty]

theorem rawChargePatternMeasure_hat (s : Finset A.Event) (t : s → Bool) (i : s) :
    rawChargePatternMeasure c s t (rawStoneHat A i.1) =
      if t i = true then c.value (rawStonePatternCell A s t) else 0 := by
  classical
  unfold rawChargePatternMeasure
  dsimp only
  split
  · rename_i h
    have hv := congrFun ((mem_rawStonePatternCell s t h.some).mp h.some_mem) i
    have hb : rawStonePoint A h.some ∈ rawStoneHat A i.1 ↔ t i = true :=
      show rawStoneEval A h.some i.1 = true ↔ _ by rw [hv]
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator, smul_eq_mul]
    by_cases ht : t i = true <;> simp [ht, hb]
  · rename_i h
    have he : rawStonePatternCell A s t = ⟨∅, A.empty_mem⟩ :=
      Subtype.ext (Set.not_nonempty_iff_eq_empty.mp h)
    simp [he, c.empty]

theorem rawCharge_exists_finite_measures (s : Finset A.Event) :
    ∃ ν : FiniteMeasure (RawStoneSpace A),
      (ν : Measure (RawStoneSpace A)) univ = c.value ⟨univ, A.univ_mem⟩ ∧
      ∀ u ∈ s, (ν : Measure (RawStoneSpace A)) (rawStoneHat A u) = c.value u := by
  classical
  let m : Measure (RawStoneSpace A) :=
    ∑ t : s → Bool, rawChargePatternMeasure c s t
  have hm : m univ = c.value ⟨univ, A.univ_mem⟩ := by
    rw [show m = ∑ t ∈ (Finset.univ : Finset (s → Bool)), rawChargePatternMeasure c s t from rfl,
      Measure.finsetSum_apply]
    simp only [rawChargePatternMeasure_apply]
    rw [← c.biUnion_sum Finset.univ (rawStonePatternCell A s)
      (fun t _ u _ h => rawStonePatternCells_disjoint s h)]
    exact congrArg c.value (Subtype.ext (rawStonePatternCells_union s))
  let : IsFiniteMeasure m := ⟨by rw [hm]; exact lt_top_iff_ne_top.mpr c.finite_univ⟩
  refine ⟨⟨m, inferInstance⟩, hm, fun u hu => ?_⟩
  let i : s := ⟨u, hu⟩
  change m (rawStoneHat A i.1) = c.value i.1
  rw [show m = ∑ t ∈ (Finset.univ : Finset (s → Bool)), rawChargePatternMeasure c s t from rfl,
    Measure.finsetSum_apply]
  simp only [rawChargePatternMeasure_hat, ← Finset.sum_filter]
  rw [← c.biUnion_sum _ (rawStonePatternCell A s)
    (fun t _ v _ h => rawStonePatternCells_disjoint s h)]
  exact congrArg c.value (Subtype.ext (rawStonePatternCells_select s i))

open scoped CompactlySupported
/-- The clopen step indicator tests a Radon representative with the
ordinary real integral. -/
noncomputable def rawStoneHatIndicator (A : ConcreteSetAlgebra Ω) (u : A.Event) :
    C(RawStoneSpace A, ℝ) :=
  ⟨(rawStoneHat A u).indicator (fun _ => 1),
    (rawStoneHat_isClopen A u).continuous_indicator continuous_const⟩

theorem rawStone_integral_hatIndicator (μ : Measure (RawStoneSpace A)) (u : A.Event) :
    (∫ x, rawStoneHatIndicator A u x ∂μ) = μ.real (rawStoneHat A u) := by
  change (∫ x, (rawStoneHat A u).indicator (fun _ => (1 : ℝ)) x ∂μ) = _
  rw [integral_indicator (rawStoneHat_isClopen A u).isClosed.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one]

theorem rawStone_continuous_hatValue (u : A.Event) :
    Continuous (fun ν : CompactRadonFiniteMeasure (RawStoneSpace A) =>
      (ν.1 : Measure (RawStoneSpace A)).real (rawStoneHat A u)) := by
  simp_rw [← rawStone_integral_hatIndicator]
  exact (FiniteMeasure.continuous_integral_continuousMap
    (rawStoneHatIndicator A u)).comp continuous_subtype_val

theorem rawStone_compactRadonize_hat (ν : FiniteMeasure (RawStoneSpace A)) (u : A.Event) :
    ((compactRadonize ν).1 : Measure (RawStoneSpace A)) (rawStoneHat A u) =
      (ν : Measure (RawStoneSpace A)) (rawStoneHat A u) := by
  let f : C_c(RawStoneSpace A,ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
    (rawStoneHatIndicator A u)
  have he := compactRadonize_test ν f
  change (∫ x, rawStoneHatIndicator A u x ∂((compactRadonize ν).1 : Measure (RawStoneSpace A))) =
    ∫ x, rawStoneHatIndicator A u x ∂(ν : Measure (RawStoneSpace A)) at he
  rw [rawStone_integral_hatIndicator, rawStone_integral_hatIndicator] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- On every finite clopen algebra the positive functional is a finite
weighted sum of point evaluations. RealRMK gives the regular witness for
those tests; compactness of one common mass ball realizes all tests at once. -/
theorem rawCharge_existsUnique_regularRadon :
    ∃! ν : CompactRadonFiniteMeasure (RawStoneSpace A),
      ∀ u, (ν.1 : Measure (RawStoneSpace A)) (rawStoneHat A u) = c.value u := by
  classical
  let b := c.value ⟨univ,A.univ_mem⟩
  let K : Set (CompactRadonFiniteMeasure (RawStoneSpace A)) := {ν |
    (ν.1 : Measure (RawStoneSpace A)) univ ≤ b}
  let D (u : A.Event) : Set (CompactRadonFiniteMeasure (RawStoneSpace A)) := {ν |
    (ν.1 : Measure (RawStoneSpace A)).real (rawStoneHat A u) = (c.value u).toReal}
  have hc : IsCompact K := compactRadon_budget_isCompact b c.finite_univ
  have hD (u : A.Event) : IsClosed (D u) :=
    isClosed_eq (rawStone_continuous_hatValue u) continuous_const
  have he (u : A.Event) (ν : CompactRadonFiniteMeasure (RawStoneSpace A)) :
      ν ∈ D u ↔ (ν.1 : Measure (RawStoneSpace A)) (rawStoneHat A u) = c.value u :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (c.finite u)
  obtain ⟨ν, _, hν⟩ := hc.inter_iInter_nonempty D hD (fun s => by
    obtain ⟨m,hm,ht⟩ := rawCharge_exists_finite_measures c s
    refine ⟨compactRadonize m, ?_, Set.mem_iInter₂.mpr (fun u hu => (he u _).mpr ?_)⟩
    · change ((compactRadonize m).1 : Measure (RawStoneSpace A)) univ ≤ b
      rw [compactRadonize_univ, hm]
    · exact (rawStone_compactRadonize_hat m u).trans (ht u hu))
  have hν' (u : A.Event) := (he u ν).mp (Set.mem_iInter.mp hν u)
  refine ⟨ν,hν',fun ρ hρ => ?_⟩
  let : (ν.1 : Measure (RawStoneSpace A)).Regular := ν.2
  let : (ρ.1 : Measure (RawStoneSpace A)).Regular := ρ.2
  apply Subtype.ext
  apply Subtype.ext
  refine finiteRegular_eq_of_clopen_basis (ρ.1 : Measure (RawStoneSpace A))
    (ν.1 : Measure (RawStoneSpace A)) (rawStoneHat_basis_all_clopens A) ?_
  intro U hU
  obtain ⟨u,rfl⟩ := rawStoneHat_surj_clopen A hU
  exact (hρ u).trans (hν' u).symm

/-- The canonical representative lives on the Borel sigma algebra of
the Stone topology, not on the original collection of raw events. -/
noncomputable def rawChargeRadon : CompactRadonFiniteMeasure (RawStoneSpace A) :=
  Classical.choose (rawCharge_existsUnique_regularRadon c)

theorem rawChargeRadon_hat (u : A.Event) :
    ((rawChargeRadon c).1 : Measure (RawStoneSpace A)) (rawStoneHat A u) = c.value u :=
  (Classical.choose_spec (rawCharge_existsUnique_regularRadon c)).1 u

noncomputable def radonRawCharge (ν : CompactRadonFiniteMeasure (RawStoneSpace A)) :
    FinitePositiveEventCharge A where
  value u := (ν.1 : Measure (RawStoneSpace A)) (rawStoneHat A u)
  empty := by rw [rawStoneHat_empty, measure_empty]
  finite_univ := measure_ne_top _ _
  add_disjoint u v huv := by
    rw [rawStoneHat_union]
    apply measure_union _ (rawStoneHat_isClopen A v).isClosed.measurableSet
    have he := (rawStoneHat_order_iff A u ⟨v.1ᶜ,A.compl_mem v.2⟩).mpr
      (fun _ hx => Set.disjoint_left.mp huv hx)
    rw [rawStoneHat_compl] at he
    exact Set.disjoint_left.mpr (fun _ hx => he hx)

#print axioms rawCharge_existsUnique_regularRadon
#print axioms rawChargeRadon_hat

theorem FinitePositiveEventCharge.ext_value {d e : FinitePositiveEventCharge A}
    (h : ∀ u, d.value u = e.value u) : d = e := by
  cases d
  cases e
  cases funext h
  rfl

theorem rawChargeRadon_of_radonRawCharge (ν : CompactRadonFiniteMeasure (RawStoneSpace A)) :
    rawChargeRadon (radonRawCharge ν) = ν :=
  ((Classical.choose_spec (rawCharge_existsUnique_regularRadon (radonRawCharge ν))).2
    ν (fun _ => rfl)).symm

theorem radonRawCharge_of_rawChargeRadon :
    radonRawCharge (rawChargeRadon c) = c :=
  FinitePositiveEventCharge.ext_value (rawChargeRadon_hat c)

/-- Finite positive raw charges and finite regular Borel measures
on the concrete Stone space, with exact clopen evaluation. -/
noncomputable def rawChargeRadonEquiv (A : ConcreteSetAlgebra Ω) :
    FinitePositiveEventCharge A ≃ CompactRadonFiniteMeasure (RawStoneSpace A) :=
  ⟨rawChargeRadon, radonRawCharge,
    radonRawCharge_of_rawChargeRadon, rawChargeRadon_of_radonRawCharge⟩

theorem rawChargeRadon_mass :
    ((rawChargeRadon c).1 : Measure (RawStoneSpace A)) univ = c.value ⟨univ,A.univ_mem⟩ := by
  rw [← rawChargeRadon_hat c ⟨univ,A.univ_mem⟩,rawStoneHat_univ]

/-- The first step-functional norm bound holds on the entire continuous
space; in particular it holds on the clopen step subspace. -/
theorem rawChargeRadon_functional_bound (f : C(RawStoneSpace A,ℝ)) :
    ‖∫ x, f x ∂((rawChargeRadon c).1 : Measure (RawStoneSpace A))‖ ≤
      (c.value ⟨univ,A.univ_mem⟩).toReal * ‖f‖ := by
  let μ : Measure (RawStoneSpace A) := (rawChargeRadon c).1
  have hle : ∀ x, ‖f x‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f
  calc
    ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖ :=
      by simpa only [mul_comm] using
        (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hle))
    _ = (c.value ⟨univ,A.univ_mem⟩).toReal * ‖f‖ := by
      change (μ univ).toReal * ‖f‖ = _
      rw [show μ univ = _ from rawChargeRadon_mass c]

def RawChargeExtends {B : ConcreteSetAlgebra Ω} (h : A.events ⊆ B.events)
    (d : FinitePositiveEventCharge B) : Prop :=
  ∀ u : A.Event, d.value ⟨u.1,h u.2⟩ = c.value u

theorem rawChargeRadon_map_iff {B : ConcreteSetAlgebra Ω} (h : A.events ⊆ B.events)
    (d : FinitePositiveEventCharge B) :
    ((rawChargeRadon d).1 : Measure (RawStoneSpace B)).map (rawStoneRestrict A h) =
      ((rawChargeRadon c).1 : Measure (RawStoneSpace A)) ↔ RawChargeExtends c h d := by
  let ν : CompactRadonFiniteMeasure (RawStoneSpace B) := rawChargeRadon d
  let μ : CompactRadonFiniteMeasure (RawStoneSpace A) := rawChargeRadon c
  let : (ν.1 : Measure (RawStoneSpace B)).Regular := ν.2
  let : (μ.1 : Measure (RawStoneSpace A)).Regular := μ.2
  change (ν.1 : Measure (RawStoneSpace B)).map (rawStoneRestrict A h) = μ.1 ↔ _
  rw [actualStone_restrict_charge_iff A B h (μ.1 : Measure (RawStoneSpace A))
    (ν.1 : Measure (RawStoneSpace B))]
  simp only [ν, μ, rawChargeRadon_hat, RawChargeExtends]

/-- The exact carrier formula for all finite positive raw charge
extensions, including when neither algebra is sigma closed. -/
theorem rawCharge_max_extension_value {B : ConcreteSetAlgebra Ω} (h : A.events ⊆ B.events)
    (R : B.Event) :
    IsGreatest {v : ℝ≥0∞ | ∃ d : FinitePositiveEventCharge B, RawChargeExtends c h d ∧
      d.value R = v} (⨅ (M : A.Event) (_ : R.1 ⊆ M.1), c.value M) := by
  let μ : CompactRadonFiniteMeasure (RawStoneSpace A) := rawChargeRadon c
  let p := rawStoneRestrict A h
  let C := rawStoneHat B R
  let : (μ.1 : Measure (RawStoneSpace A)).Regular := μ.2
  have hC : IsClopen C := rawStoneHat_isClopen B R
  have he : (μ.1 : Measure (RawStoneSpace A)) (p '' C) =
      ⨅ (M : A.Event) (_ : R.1 ⊆ M.1), c.value M := by
    rw [actualStone_outer_mass_formula A B h (μ.1 : Measure (RawStoneSpace A)) R]
    simp only [μ, rawChargeRadon_hat]
  constructor
  · obtain ⟨ν,hf,hr,hm,hPart,_,_⟩ :=
      compactRadon_carrier_maximizing_extreme p (rawStoneRestrict_surjective A h)
        (μ.1 : Measure (RawStoneSpace A)) hC.isClosed.isCompact
    let : IsFiniteMeasure ν := hf
    let n : CompactRadonFiniteMeasure (RawStoneSpace B) := ⟨⟨ν,hf⟩,hr⟩
    refine ⟨radonRawCharge n, (rawChargeRadon_map_iff c h _).mp ?_, ?_⟩
    · rw [rawChargeRadon_of_radonRawCharge]
      exact hm
    · have hU := congrArg (fun ξ : Measure (RawStoneSpace A) => ξ univ) hPart
      rw [Measure.map_apply p.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hU
      exact hU.trans he
  · rintro v ⟨d,hd,rfl⟩
    apply le_iInf
    intro u
    apply le_iInf
    intro hRu
    exact (d.mono (v := ⟨u.1,h u.2⟩) hRu).trans_eq (hd u)

#print axioms rawChargeRadonEquiv
#print axioms rawChargeRadon_functional_bound
#print axioms rawChargeRadon_map_iff
#print axioms rawCharge_max_extension_value

/-- One positive functional, independent of the displayed clopen decomposition. -/
theorem rawCharge_clopen_step_functional {I : Type*} (s : Finset I) (u : I → A.Event)
    (a : I → ℝ) :
    (∫ x, (∑ i ∈ s, a i • rawStoneHatIndicator A (u i)) x
      ∂((rawChargeRadon c).1 : Measure (RawStoneSpace A))) =
      ∑ i ∈ s, a i * (c.value (u i)).toReal := by
  let μ : Measure (RawStoneSpace A) := (rawChargeRadon c).1
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let f : C(RawStoneSpace A,ℝ) := rawStoneHatIndicator A (u j)
    let g : C(RawStoneSpace A,ℝ) := ∑ i ∈ s, a i • rawStoneHatIndicator A (u i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    change (∫ x, (a j • f + g) x ∂μ) = _
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rw [integral_add ((f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, rawStone_integral_hatIndicator]
    rw [show μ.real (rawStoneHat A (u j)) = (c.value (u j)).toReal from
      congrArg ENNReal.toReal (rawChargeRadon_hat c (u j))]
    exact congrArg (fun t : ℝ => a j * (c.value (u j)).toReal + t) ih

#print axioms rawCharge_clopen_step_functional

section RawSigmaDirection
variable [MeasurableSpace Ω]
local notation "B₀" => measurableConcreteSetAlgebra Ω

/-- A charge is physically countably additive precisely when some
native measure has the charge's values on its original measurable events. -/
def RawChargeCountablyAdditive (d : FinitePositiveEventCharge B₀) : Prop :=
  ∃ m : Measure Ω, ∀ U : (B₀ : ConcreteSetAlgebra Ω).Event, m U.1 = d.value U

theorem rawCharge_uniform_emptyTail (h : A.events ⊆ (B₀ : ConcreteSetAlgebra Ω).events)
    (hCA : ∀ d : FinitePositiveEventCharge B₀, RawChargeExtends c h d →
      RawChargeCountablyAdditive d)
    (U : ℕ → (B₀ : ConcreteSetAlgebra Ω).Event) (hU : Antitone fun n => (U n).1) (hempty : (⋂ n, (U n).1) = ∅)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ n, ∀ d : FinitePositiveEventCharge B₀, RawChargeExtends c h d → d.value (U n) < ε := by
  classical
  let μ : CompactRadonFiniteMeasure (RawStoneSpace A) := rawChargeRadon c
  let p := rawStoneRestrict A h
  let K := compactRadonLiftSet p (μ.1 : Measure (RawStoneSpace A))
  let : (μ.1 : Measure (RawStoneSpace A)).Regular := μ.2
  let E (n : ℕ) : Set (CompactRadonFiniteMeasure (RawStoneSpace B₀)) :=
    {ν | ε.toReal ≤ (ν.1 : Measure (RawStoneSpace B₀)).real (rawStoneHat B₀ (U n))}
  by_cases htop : ε = ∞
  · subst ε
    exact ⟨0, fun d _ => lt_top_iff_ne_top.mpr (d.finite _)⟩
  have he (ν : CompactRadonFiniteMeasure (RawStoneSpace B₀)) (n : ℕ) :
      ν ∈ E n ↔ ε ≤ (ν.1 : Measure (RawStoneSpace B₀)) (rawStoneHat B₀ (U n)) :=
    ENNReal.toReal_le_toReal htop (measure_ne_top _ _)
  by_contra! hh
  have hK : IsCompact K := compactRadonLiftSet_isCompact p (μ.1 : Measure (RawStoneSpace A))
  have hE (n : ℕ) : IsClosed (E n) :=
    isClosed_le continuous_const (rawStone_continuous_hatValue (U n))
  obtain ⟨ν,hν,hEn⟩ := hK.inter_iInter_nonempty E hE (fun s => by
    obtain ⟨d,hd,hde⟩ := hh (s.sup id)
    refine ⟨rawChargeRadon d,(rawChargeRadon_map_iff c h d).mpr hd,
      Set.mem_iInter₂.mpr (fun n hn => (he _ _).mpr ?_)⟩
    rw [rawChargeRadon_hat]
    exact hde.trans (d.mono (hU (Finset.le_sup (f := id) hn))))
  let d := radonRawCharge ν
  have hd : RawChargeExtends c h d := (rawChargeRadon_map_iff c h d).mp (by
    rw [show rawChargeRadon d = ν from rawChargeRadon_of_radonRawCharge ν]
    exact hν)
  obtain ⟨m,hm⟩ := hCA d hd
  have hd' (n : ℕ) : ε ≤ m (U n).1 := (he ν n).mp (Set.mem_iInter.mp hEn n) |>.trans_eq (hm (U n)).symm
  have hEq := hU.measure_iInter (μ := m) (fun n => (U n).2.nullMeasurableSet)
    ⟨0, (hm (U 0)) ▸ d.finite (U 0)⟩
  rw [hempty, measure_empty] at hEq
  have hz : ε ≤ 0 := hEq ▸ le_iInf hd'
  exact (not_lt_of_ge hz) hε

/-- The actual raw-event consequence (ii) implies the exhaustive
outer-mass test in (i), in fact on the whole extension sigma algebra.
No raw countable union is interpreted as a Stone clopen join. -/
theorem rawCharge_allCA_outer_exhaustive (h : A.events ⊆ (B₀ : ConcreteSetAlgebra Ω).events)
    (hCA : ∀ d : FinitePositiveEventCharge B₀, RawChargeExtends c h d →
      RawChargeCountablyAdditive d)
    (U : ℕ → (B₀ : ConcreteSetAlgebra Ω).Event) (hU : Pairwise fun n m => Disjoint (U n).1 (U m).1)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (⨅ (M : A.Event) (_ : (U n).1 ⊆ M.1), c.value M) < ε := by
  let V (n : ℕ) : (B₀ : ConcreteSetAlgebra Ω).Event :=
    ⟨⋃ j : ℕ, ⋃ _ : n ≤ j, (U j).1,
      MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => (U j).2))⟩
  have hV : Antitone fun n => (V n).1 := by
    intro n m hnm x hx
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j,hnm.trans hj,hx⟩
  have h0 : (⋂ n, (V n).1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,_,hj⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx 0)
    obtain ⟨k,hjk,hk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx (j+1))
    exact Set.disjoint_left.mp (hU (by omega : j ≠ k)) hj hk
  obtain ⟨N,hN⟩ := rawCharge_uniform_emptyTail c h hCA V hV h0 ε hε
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨d,hd,he⟩ := (rawCharge_max_extension_value c h (U n)).1
  rw [← he]
  exact (d.mono (v := V N) (fun x hx => Set.mem_iUnion₂.mpr ⟨n,hn,hx⟩)).trans_lt (hN d hd)

#print axioms rawCharge_uniform_emptyTail
#print axioms rawCharge_allCA_outer_exhaustive
end RawSigmaDirection

end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Filter
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry

section RawHulls
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)

/-- In the raw join all sets live on Ω. Hulls are in the base sigma
algebra; their values are the outer measure, including on raw nonbase events. -/
abbrev rawBaseHull (U : Set Ω) : Set Ω := toMeasurable μ U

theorem rawBaseHull_outer (U : Set Ω) :
    μ (rawBaseHull μ U) = ⨅ (V : {V : Set Ω // MeasurableSet V}) (_ : U ⊆ V.1), μ V.1 := by
  apply le_antisymm
  · rw [measure_toMeasurable]
    exact le_iInf (fun V => le_iInf (fun hUV => measure_mono hUV))
  · exact iInf_le_of_le ⟨rawBaseHull μ U, measurableSet_toMeasurable _ _⟩
      (iInf_le _ (subset_toMeasurable μ U))

variable [IsFiniteMeasure μ]

theorem rawBaseHull_least_ae {U V : Set Ω} (hV : MeasurableSet V) (hUV : U ⊆ V) :
    rawBaseHull μ U ≤ᵐ[μ] V := by
  have he := μ.measure_toMeasurable_inter hV.compl (measure_ne_top μ U)
  have h0 : U ∩ Vᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx.2 (hUV hx.1))
  rw [h0, measure_empty] at he
  have hf : ∀ᵐ x ∂μ, x ∉ rawBaseHull μ U ∩ Vᶜ := ae_iff.mpr (by
    classical
    rw [show {a | ¬ a ∉ rawBaseHull μ U ∩ Vᶜ} = rawBaseHull μ U ∩ Vᶜ by
      ext a
      simp only [mem_ofPred_eq, not_not]]
    exact he)
  filter_upwards [hf] with x hx
  change x ∈ rawBaseHull μ U → x ∈ V
  by_contra! h
  exact hx ⟨h.1,h.2⟩

theorem rawBaseHull_mono_ae {U V : Set Ω} (hUV : U ⊆ V) :
    rawBaseHull μ U ≤ᵐ[μ] rawBaseHull μ V :=
  rawBaseHull_least_ae μ (measurableSet_toMeasurable μ _) (hUV.trans (subset_toMeasurable μ V))

theorem rawBaseHull_iUnion_ae {I : Type*} [Countable I] (U : I → Set Ω) :
    rawBaseHull μ (⋃ i, U i) =ᵐ[μ] ⋃ i, rawBaseHull μ (U i) := by
  have hle := rawBaseHull_least_ae μ (MeasurableSet.iUnion (fun i => measurableSet_toMeasurable μ (U i)))
    (iUnion_mono (fun i => subset_toMeasurable μ (U i)))
  have he : ∀ᵐ x ∂μ, ∀ i, x ∈ rawBaseHull μ (U i) → x ∈ rawBaseHull μ (⋃ i, U i) :=
    ae_all_iff.mpr (fun i => rawBaseHull_mono_ae μ (subset_iUnion U i))
  filter_upwards [hle,he] with x hl hx
  exact propext ⟨hl,fun hy => by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact hx i hi⟩

theorem rawBaseHull_baseCut_ae {B U : Set Ω} (hB : MeasurableSet B) :
    rawBaseHull μ (B ∩ U) =ᵐ[μ] B ∩ rawBaseHull μ U := by
  have hh : B ∩ U ⊆ B ∩ rawBaseHull μ U :=
    Set.inter_subset_inter Set.Subset.rfl (subset_toMeasurable μ U)
  have he := μ.measure_toMeasurable_inter hB (measure_ne_top μ U)
  change μ (rawBaseHull μ U ∩ B) = μ (U ∩ B) at he
  rw [inter_comm (rawBaseHull μ U) B, inter_comm U B] at he
  have hm : μ (B ∩ rawBaseHull μ U) = μ (rawBaseHull μ (B ∩ U)) :=
    he.trans (measure_toMeasurable _).symm
  have hle := rawBaseHull_least_ae μ (hB.inter (measurableSet_toMeasurable μ _)) hh
  have hq : rawBaseHull μ (B ∩ U) ∩ (B ∩ rawBaseHull μ U) =ᵐ[μ] rawBaseHull μ (B ∩ U) := by
    filter_upwards [hle] with x hx
    change (x ∈ rawBaseHull μ (B ∩ U) ∧ x ∈ B ∩ rawBaseHull μ U) =
      (x ∈ rawBaseHull μ (B ∩ U))
    exact propext ⟨And.left, fun h => ⟨h,hx h⟩⟩
  exact hq.symm.trans (ae_eq_of_subset_of_measure_ge inter_subset_right
    (hm.trans (measure_congr hq).symm).le ((measurableSet_toMeasurable μ _).inter
    (hB.inter (measurableSet_toMeasurable μ _))).nullMeasurableSet (measure_ne_top _ _))

section RawTraceWithoutFinite
omit [IsFiniteMeasure μ]
/-- A raw trace with respect to one cell, modulo the base outer null ideal.
The cell and the test need not be measurable for the base. -/
def RawCellTrace (D U : Set Ω) : Prop :=
  ∃ M : Set Ω, MeasurableSet M ∧ D ∩ U =ᵐ[μ] D ∩ M

theorem rawCellTrace_base {D U : Set Ω} (hU : MeasurableSet U) : RawCellTrace μ D U :=
  ⟨U,hU,Filter.EventuallyEq.rfl⟩

theorem rawCellTrace_compl {D U : Set Ω} (hU : RawCellTrace μ D U) :
    RawCellTrace μ D Uᶜ := by
  obtain ⟨M,hM,he⟩ := hU
  refine ⟨Mᶜ,hM.compl,?_⟩
  filter_upwards [he] with x hx
  change (x ∈ D ∧ x ∉ U) = (x ∈ D ∧ x ∉ M)
  change (x ∈ D ∧ x ∈ U) = (x ∈ D ∧ x ∈ M) at hx
  exact propext (by tauto)

theorem rawCellTrace_iUnion {D : Set Ω} {I : Type*} [Countable I] {U : I → Set Ω}
    (hU : ∀ i, RawCellTrace μ D (U i)) : RawCellTrace μ D (⋃ i, U i) := by
  choose M hM he using hU
  refine ⟨⋃ i, M i, MeasurableSet.iUnion hM,?_⟩
  rw [inter_iUnion, inter_iUnion]
  exact Filter.EventuallyEqSet.countable_iUnion he

/-- No extra active branch after splitting a stopped cell means its two
hulls are disjoint modulo base nullity. This pins the original trace. -/
theorem rawCellTrace_of_split_hulls {D U : Set Ω}
    (h : μ (rawBaseHull μ (D ∩ U) ∩ rawBaseHull μ (D ∩ Uᶜ)) = 0) :
    RawCellTrace μ D U := by
  refine ⟨rawBaseHull μ (D ∩ U),measurableSet_toMeasurable μ _,?_⟩
  have h0 : ∀ᵐ x ∂μ, x ∉ rawBaseHull μ (D ∩ U) ∩ rawBaseHull μ (D ∩ Uᶜ) :=
    ae_iff.mpr (by simpa using h)
  filter_upwards [h0] with x hx
  change (x ∈ D ∧ x ∈ U) = (x ∈ D ∧ x ∈ rawBaseHull μ (D ∩ U))
  apply propext
  refine ⟨fun q => ⟨q.1, subset_toMeasurable μ _ q⟩, fun q => ⟨q.1,?_⟩⟩
  by_contra hneg
  exact hx ⟨q.2, subset_toMeasurable μ _ ⟨q.1,hneg⟩⟩

/-- The raw trace persists through the actual generated sigma algebra.
No clopen countable join or simultaneous pointwise version is used. -/
theorem rawCellTrace_generate {D : Set Ω} {G : Set (Set Ω)}
    (hG : ∀ U ∈ G, RawCellTrace μ D U) {U : Set Ω}
    (hU : MeasurableSet[MeasurableSpace.generateFrom G] U) :
    RawCellTrace μ D U := by
  induction hU with
  | basic U hU => exact hG U hU
  | empty => exact rawCellTrace_base μ MeasurableSet.empty
  | compl U _ ih => exact rawCellTrace_compl μ ih
  | iUnion U _ ih => exact rawCellTrace_iUnion μ ih

#print axioms rawBaseHull_iUnion_ae
#print axioms rawBaseHull_baseCut_ae
#print axioms rawCellTrace_of_split_hulls
#print axioms rawCellTrace_generate
end RawTraceWithoutFinite
end RawHulls

open scoped symmDiff

abbrev RawMS {Ω : Type*} (s : MeasurableSpace Ω) (U : Set Ω) : Prop := @MeasurableSet Ω s U

section RawFiniteBlockSection
variable {Ω : Type*} {m n : MeasurableSpace Ω}

/-- The stopped partition is a countable base partition into finite
blocks, each supplied by its own finite output partition. Empty and
inactive cells may be retained. This is data on the original set. -/
structure RawFiniteBlocks (m n : MeasurableSpace Ω) where
  base : ℕ → Set Ω
  base_measurable : ∀ i, RawMS (m) (base i)
  base_disjoint : Pairwise fun i j => Disjoint (base i) (base j)
  base_cover : (⋃ i, base i) = univ
  width : ℕ → ℕ
  out : (i : ℕ) → Fin (width i) → Set Ω
  out_measurable : ∀ i j, RawMS (n) (out i j)
  out_disjoint : ∀ i, Pairwise fun j k => Disjoint (out i j) (out i k)
  out_cover : ∀ i, (⋃ j, out i j) = univ


abbrev RawFiniteBlocks.Index (b : RawFiniteBlocks m n) := Σ i : ℕ, Fin (b.width i)

def RawFiniteBlocks.cell (b : RawFiniteBlocks m n) (i : b.Index) : Set Ω :=
  b.base i.1 ∩ b.out i.1 i.2

theorem RawFiniteBlocks.cell_measurable (b : RawFiniteBlocks m n) (i : b.Index) :
    RawMS (m ⊔ n) (b.cell i) := by
  have hl : m ≤ m ⊔ n := le_sup_left
  have hr : n ≤ m ⊔ n := le_sup_right
  exact @MeasurableSet.inter Ω (m ⊔ n) _ _
    (hl _ (b.base_measurable i.1)) (hr _ (b.out_measurable i.1 i.2))

theorem RawFiniteBlocks.block_cover (b : RawFiniteBlocks m n) (i : ℕ) :
    (⋃ j, b.cell ⟨i,j⟩) = b.base i := by
  change (⋃ j, b.base i ∩ b.out i j) = b.base i
  rw [← inter_iUnion, b.out_cover i, inter_univ]

theorem RawFiniteBlocks.cell_cover (b : RawFiniteBlocks m n) :
    (⋃ i, b.cell i) = univ := by
  rw [iUnion_sigma]
  simp_rw [b.block_cover, b.base_cover]

theorem RawFiniteBlocks.cell_disjoint (b : RawFiniteBlocks m n) :
    Pairwise fun i j => Disjoint (b.cell i) (b.cell j) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hne
  by_cases h : i = k
  · subst k
    exact (b.out_disjoint i (fun h => hne (by cases h; rfl))).mono
      inter_subset_right inter_subset_right
  · exact (b.base_disjoint h).mono inter_subset_left inter_subset_left

end RawFiniteBlockSection

section RawFiniteBlockGeneration
variable {Ω : Type*} [m : MeasurableSpace Ω] {n : MeasurableSpace Ω}
variable (μ : @Measure Ω m)

/-- The relative completion contains only R-events; the error may be a
nonbase subset of a base-measurable null set. -/
def rawRelativeCompletedEvents (r : MeasurableSpace Ω) : Set (Set Ω) :=
  {U | RawMS (r) U ∧ ∃ M, RawMS (m) M ∧ U =ᵐ[μ] M}

theorem rawCellTrace_actual_join {D : Set Ω}
    (hN : ∀ U : Set Ω, RawMS (n) U →
      μ (rawBaseHull (m := m) μ (D ∩ U) ∩ rawBaseHull (m := m) μ (D ∩ Uᶜ)) = 0)
    {U : Set Ω} (hU : RawMS (m ⊔ n) U) :
    RawCellTrace (m := m) μ D U := by
  let G : Set (Set Ω) := {U | RawMS (m) U} ∪ {U | RawMS (n) U}
  have hle : m ⊔ n ≤ MeasurableSpace.generateFrom G := by
    refine sup_le ?_ ?_
    · exact fun C hC => MeasurableSpace.measurableSet_generateFrom (Or.inl hC)
    · exact fun C hC => MeasurableSpace.measurableSet_generateFrom (Or.inr hC)
  refine rawCellTrace_generate (m := m) μ (G := G) (fun V hV => ?_) (hle U hU)
  rcases hV with hV | hV
  · exact rawCellTrace_base (m := m) μ hV
  · exact rawCellTrace_of_split_hulls (m := m) μ (hN V hV)

/-- A trace error on the actual cell has an actual base-null cover. -/
theorem rawCellTrace_null_cover {D U : Set Ω} (h : RawCellTrace (m := m) μ D U) :
    ∃ (M Z : Set Ω), RawMS m M ∧ RawMS m Z ∧ μ Z = 0 ∧
      ∀ x ∉ Z, (x ∈ D ∩ U ↔ x ∈ D ∩ M) := by
  obtain ⟨M,hM,he⟩ := h
  let E := {x | ¬ ((x ∈ D ∩ U) = (x ∈ D ∩ M))}
  have h0 : μ E = 0 := ae_iff.mp he
  obtain ⟨Z,hZ,hZm,h0Z⟩ := @exists_measurable_superset_of_null Ω m μ E h0
  exact ⟨M,Z,hM,hZm,h0Z,fun x hx => Iff.of_eq (by
    by_contra hn
    exact hx (hZ hn))⟩

/-- Literal generation by the relative completion and all the original
finite-block cells. The cover of the pasted errors is countable; the
resulting error is itself in the raw join, not just in a completion
outside that join. -/
theorem rawFiniteBlocks_actual_join_generation (b : RawFiniteBlocks m n)
    (hTrace : ∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U → RawCellTrace (m := m) μ (b.cell i) U) :
    MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪ Set.range b.cell) = m ⊔ n := by
  have hl : m ≤ m ⊔ n := le_sup_left
  let T := MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪ Set.range b.cell)
  refine le_antisymm (MeasurableSpace.generateFrom_le (fun C hC => ?_)) ?_
  · rcases hC with hC | ⟨i,rfl⟩
    · exact hC.1
    · exact b.cell_measurable i
  · intro U hU
    choose M hM he using fun i => hTrace i U hU
    let V := ⋃ i, b.cell i ∩ M i
    have hVm : RawMS (m ⊔ n) V :=
      MeasurableSet.iUnion (fun i => (b.cell_measurable i).inter (hl _ (hM i)))
    have hVT : RawMS (T) V := by
      apply MeasurableSet.iUnion
      intro i
      apply MeasurableSet.inter
      · exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i,rfl⟩)
      · exact MeasurableSpace.measurableSet_generateFrom
          (Or.inl ⟨hl _ (hM i), M i, hM i, Filter.EventuallyEq.rfl⟩)
    have hUV : U =ᵐ[μ] V := by
      have h := Filter.EventuallyEqSet.countable_iUnion he
      rw [← iUnion_inter, b.cell_cover, univ_inter] at h
      exact h
    have hET : RawMS (T) (U ∆ V) := by
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl
        ⟨hU.symmDiff hVm,∅,@MeasurableSet.empty Ω m,
          by simpa using ae_eq_set_symmDiff hUV (Filter.EventuallyEq.rfl : V =ᵐ[μ] V)⟩)
    have hback : (U ∆ V) ∆ V = U := symmDiff_symmDiff_cancel_right V U
    rw [← hback]
    exact hET.symmDiff hVT

/-- The exact stopped-block output required by the generation half of
§11.7; separation is tested only on original N-events. -/
theorem rawFiniteBlocks_generation_of_stopped_splits (b : RawFiniteBlocks m n)
    (hStop : ∀ (i : b.Index) (U : Set Ω), RawMS (n) U →
      μ (rawBaseHull (m := m) μ (b.cell i ∩ U) ∩ rawBaseHull (m := m) μ (b.cell i ∩ Uᶜ)) = 0) :
    (∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U →
      ∃ (M Z : Set Ω), RawMS m M ∧ RawMS m Z ∧ μ Z = 0 ∧
        ∀ x ∉ Z, (x ∈ b.cell i ∩ U ↔ x ∈ b.cell i ∩ M)) ∧
    MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪ Set.range b.cell) = m ⊔ n := by
  have h (i : b.Index) (U : Set Ω) (hU : RawMS (m ⊔ n) U) :=
    rawCellTrace_actual_join (m := m) μ (hStop i) hU
  exact ⟨fun i U hU => rawCellTrace_null_cover (m := m) μ (h i U hU),
    rawFiniteBlocks_actual_join_generation (m := m) μ b h⟩

#print axioms RawFiniteBlocks.cell_cover
#print axioms rawCellTrace_actual_join
#print axioms rawCellTrace_null_cover
#print axioms rawFiniteBlocks_actual_join_generation
#print axioms rawFiniteBlocks_generation_of_stopped_splits
end RawFiniteBlockGeneration

section RawRankTestData
variable {Ω : Type*}

/-- All finite partitions of the original output sigma algebra, with
empty cells allowed. There is no countability restriction on the
collection from which the rank tests are chosen. -/
structure RawOutputFinitePartition (n : MeasurableSpace Ω) where
  width : ℕ
  cell : Fin width → Set Ω
  event : ∀ i, RawMS n (cell i)
  disjoint : Pairwise fun i j => Disjoint (cell i) (cell j)
  cover : (⋃ i, cell i) = univ

variable [m : MeasurableSpace Ω] (μ : @Measure Ω m)
variable {n : MeasurableSpace Ω}

noncomputable def rawFiniteHullCount (P : RawOutputFinitePartition n) (x : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin P.width => x ∈ rawBaseHull (m := m) μ (P.cell i))).card

theorem measurable_rawFiniteHullCount_level (P : RawOutputFinitePartition n) (k : ℕ) :
    RawMS m {x | k ≤ rawFiniteHullCount (m := m) μ P x} := by
  classical
  let S := {s : Finset (Fin P.width) // s.card = k}
  have he : {x | k ≤ rawFiniteHullCount (m := m) μ P x} =
      ⋃ s : S, ⋂ i ∈ s.1, rawBaseHull (m := m) μ (P.cell i) := by
    ext x
    constructor
    · intro hx
      change k ≤ (Finset.univ.filter (fun i : Fin P.width => x ∈ rawBaseHull (m := m) μ (P.cell i))).card at hx
      obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hx
      exact Set.mem_iUnion.mpr ⟨⟨s,hc⟩,Set.mem_iInter₂.mpr
        (fun i hi => (Finset.mem_filter.mp (hs hi)).2)⟩
    · intro hx
      obtain ⟨⟨s,hc⟩,hs⟩ := Set.mem_iUnion.mp hx
      have hsub : s ⊆ Finset.univ.filter (fun i : Fin P.width => x ∈ rawBaseHull (m := m) μ (P.cell i)) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iInter₂.mp hs i hi⟩
      exact hc ▸ Finset.card_le_card hsub
  rw [he]
  exact @MeasurableSet.iUnion Ω S m _ _ (fun s =>
    @MeasurableSet.iInter Ω (Fin P.width) m _ _ (fun i =>
      @MeasurableSet.iInter Ω (i ∈ s.1) m _ _ (fun _ => @measurableSet_toMeasurable Ω m μ _)))

/-- Countably many concrete finite output partitions suffice for every
integer level of hull rank. The domination is test-relative AE, not
one pointwise assertion simultaneously over all finite partitions. -/
theorem rawFiniteHullCount_countable_support [@IsFiniteMeasure Ω m μ] :
    ∃ J : Set (RawOutputFinitePartition n), J.Countable ∧
      ∀ P : RawOutputFinitePartition n, ∀ᵐ x ∂μ, ∀ k : ℕ,
        k ≤ rawFiniteHullCount (m := m) μ P x →
          ∃ Q : J, k ≤ rawFiniteHullCount (m := m) μ Q.1 x := by
  let E (k : ℕ) (P : RawOutputFinitePartition n) :=
    {x | k ≤ rawFiniteHullCount (m := m) μ P x}
  choose J hJ hcov using fun k : ℕ =>
    @finiteMeasure_countable_essential_cover Ω (RawOutputFinitePartition n) m μ inferInstance (E k)
      (fun P => measurable_rawFiniteHullCount_level (m := m) μ P k)
  let K := ⋃ k, J k
  refine ⟨K, Set.countable_iUnion hJ,fun P => ?_⟩
  apply ae_all_iff.mpr
  intro k
  have hle : E k P ≤ᵐ[μ] ⋃ Q : J k, E k Q.1 := ae_le_set.mpr (hcov k P)
  filter_upwards [hle] with x hx hk
  obtain ⟨Q,hQ⟩ := Set.mem_iUnion.mp (hx hk)
  exact ⟨⟨Q.1, Set.mem_iUnion.mpr ⟨k,Q.2⟩⟩, hQ⟩

#print axioms rawFiniteHullCount_countable_support
end RawRankTestData

section RawFiniteLocalContinuity
variable {Ω : Type*} {m r : MeasurableSpace Ω}

abbrev rawSigmaAlgebra (r : MeasurableSpace Ω) := @measurableConcreteSetAlgebra Ω r

abbrev rawSigmaValue (d : FinitePositiveEventCharge (rawSigmaAlgebra r))
    (U : Set Ω) (hU : RawMS r U) : ℝ≥0∞ := d.value ⟨U,hU⟩

variable (d : FinitePositiveEventCharge (rawSigmaAlgebra r))

theorem rawSigmaValue_union_le {U V : Set Ω} (hU : RawMS r U) (hV : RawMS r V) :
    rawSigmaValue d (U ∪ V) (hU.union hV) ≤ rawSigmaValue d U hU + rawSigmaValue d V hV := by
  have hd : Disjoint U (V \ U) := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  have he : U ∪ (V \ U) = U ∪ V := by ext x; simp only [mem_union, Set.mem_sdiff]; tauto
  have hv : (⟨U ∪ (V \ U), hU.union (hV.diff hU)⟩ : (rawSigmaAlgebra r).Event) =
      ⟨U ∪ V,hU.union hV⟩ := Subtype.ext he
  have hAdd := d.add_disjoint (⟨U,hU⟩ : (rawSigmaAlgebra r).Event) ⟨V \ U,hV.diff hU⟩ hd
  calc
    rawSigmaValue d (U ∪ V) (hU.union hV) =
        d.value ⟨U ∪ (V \ U), hU.union (hV.diff hU)⟩ := (congrArg d.value hv).symm
    _ = rawSigmaValue d U hU + rawSigmaValue d (V \ U) (hV.diff hU) := hAdd
    _ ≤ _ := by
      have hsub : rawSigmaValue d (V \ U) (hV.diff hU) ≤ rawSigmaValue d V hV :=
        d.mono (u := ⟨V \ U,hV.diff hU⟩) (v := ⟨V,hV⟩) sdiff_subset
      exact add_le_add le_rfl hsub

variable (μ : @Measure Ω m) (h : m ≤ r)
variable (hd : ∀ Z (hZ : RawMS m Z), rawSigmaValue d Z (h _ hZ) = μ Z)

include h hd

theorem rawSigmaValue_null {U : Set Ω} (hU : RawMS r U) (h0 : μ U = 0) :
    rawSigmaValue d U hU = 0 := by
  obtain ⟨Z,hUZ,hZ,h0Z⟩ := @exists_measurable_superset_of_null Ω m μ U h0
  exact le_antisymm ((d.mono (v := ⟨Z,h _ hZ⟩) hUZ).trans_eq ((hd Z hZ).trans h0Z)) bot_le

theorem rawSigmaValue_congr {U V : Set Ω} (hU : RawMS r U) (hV : RawMS r V)
    (he : U =ᵐ[μ] V) : rawSigmaValue d U hU = rawSigmaValue d V hV := by
  have oneSide (A B : Set Ω) (hA : RawMS r A) (hB : RawMS r B) (hAB : μ (A \ B) = 0) :
      rawSigmaValue d A hA ≤ rawSigmaValue d B hB := by
    have hs : A ⊆ B ∪ (A \ B) := by intro x hx; by_cases hb : x ∈ B <;> [exact Or.inl hb; exact Or.inr ⟨hx,hb⟩]
    have hz := rawSigmaValue_null d μ h hd (hA.diff hB) hAB
    exact (d.mono (v := ⟨B ∪ (A \ B),hB.union (hA.diff hB)⟩) hs).trans
      ((rawSigmaValue_union_le d hB (hA.diff hB)).trans_eq (by rw [hz,add_zero]))
  have he' : μ (U \ V) = 0 ∧ μ (V \ U) = 0 := ae_eq_set.mp he
  exact le_antisymm (oneSide U V hU hV he'.1) (oneSide V U hV hU he'.2)

/-- A single stopped cell has continuity on raw decreasing empty tails.
Its charge is not presumed countably additive: finite additivity,
base domination and the trace are enough. -/
theorem rawSigmaValue_stopped_cell_emptyTail [@IsFiniteMeasure Ω m μ]
    {D : Set Ω} (hD : RawMS r D) (U : ℕ → Set Ω) (hU : ∀ i, RawMS r (U i))
    (ht : ∀ i, RawCellTrace (m := m) μ D (U i))
    (hAnti : Antitone U) (h0 : (⋂ i, U i) = ∅) :
    (⨅ i, rawSigmaValue d (D ∩ U i) (hD.inter (hU i))) = 0 := by
  choose M hM he using ht
  let B (i : ℕ) := ⋂ j, ⋂ _ : j ≤ i, M j
  let BI := ⋂ i, B i
  have hB (i : ℕ) : RawMS m (B i) := @MeasurableSet.iInter Ω ℕ m _ _
    (fun j => @MeasurableSet.iInter Ω (j ≤ i) m _ _ (fun _ => hM j))
  have hBI : RawMS m BI := @MeasurableSet.iInter Ω ℕ m _ _ hB
  have hAntiB : Antitone B := by
    intro i j hij x hx
    exact Set.mem_iInter₂.mpr (fun k hki => Set.mem_iInter₂.mp hx k (hki.trans hij))
  have hE (i : ℕ) : D ∩ U i =ᵐ[μ] D ∩ B i := by
    have hAll : ∀ᵐ x ∂μ, ∀ k, (x ∈ D ∩ U k) = (x ∈ D ∩ M k) := ae_all_iff.mpr he
    filter_upwards [hAll] with x hx
    change (x ∈ D ∧ x ∈ U i) = (x ∈ D ∧ x ∈ B i)
    apply propext
    refine ⟨fun q => ⟨q.1,Set.mem_iInter₂.mpr (fun k hk => ?_)⟩,
      fun q => ⟨q.1,?_⟩⟩
    · exact ((Iff.of_eq (hx k)).mp ⟨q.1,hAnti hk q.2⟩).2
    · exact ((Iff.of_eq (hx i)).mpr ⟨q.1,Set.mem_iInter₂.mp q.2 i le_rfl⟩).2
  have hzero : μ (D ∩ BI) = 0 := by
    have ht := Filter.EventuallyEqSet.countable_iInter hE
    simp_rw [← inter_iInter] at ht
    rw [h0,inter_empty] at ht
    exact (measure_congr ht.symm).trans measure_empty
  have hDZ : rawSigmaValue d (D ∩ BI) (hD.inter (h _ hBI)) = 0 :=
    rawSigmaValue_null d μ h hd _ hzero
  have hu (i : ℕ) : rawSigmaValue d (D ∩ U i) (hD.inter (hU i)) ≤ μ (B i \ BI) := by
    rw [rawSigmaValue_congr d μ h hd _ (hD.inter (h _ (hB i))) (hE i)]
    have hs : D ∩ B i ⊆ D ∩ BI ∪ (B i \ BI) := by
      intro x hx
      by_cases hx' : x ∈ BI
      · exact Or.inl ⟨hx.1,hx'⟩
      · exact Or.inr ⟨hx.2,hx'⟩
    exact (d.mono (v := ⟨_,(hD.inter (h _ hBI)).union (h _ ((hB i).diff hBI))⟩) hs).trans
      ((rawSigmaValue_union_le d (hD.inter (h _ hBI)) (h _ ((hB i).diff hBI))).trans_eq
        (by rw [hDZ,zero_add,hd _ ((hB i).diff hBI)]))
  have hInt : (⋂ i, B i \ BI) = ∅ := by
    ext x
    exact ⟨fun hx => (Set.mem_iInter.mp hx 0).2 (Set.mem_iInter.mpr
      (fun i => (Set.mem_iInter.mp hx i).1)),fun hx => False.elim hx⟩
  have hA : Antitone (fun i => B i \ BI) :=
    fun _ _ h => Set.sdiff_subset_sdiff_left (hAntiB h)
  have hm := hA.measure_iInter (μ := μ) (fun i => ((hB i).diff hBI).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩
  rw [hInt,measure_empty] at hm
  exact le_antisymm (hm ▸ le_iInf (fun i => (iInf_le _ i).trans (hu i))) bot_le

#print axioms rawSigmaValue_stopped_cell_emptyTail
end RawFiniteLocalContinuity

section RawFiniteGlobalContinuity
open Topology TopologicalSpace
variable {Ω : Type*} {m n : MeasurableSpace Ω}
local instance chargeStoneBorel (r : MeasurableSpace Ω) : MeasurableSpace (RawStoneSpace (rawSigmaAlgebra r)) :=
  borel (RawStoneSpace (rawSigmaAlgebra r))
local instance (r : MeasurableSpace Ω) : BorelSpace (RawStoneSpace (rawSigmaAlgebra r)) := ⟨rfl⟩

theorem rawStoneHat_event_inter (A : ConcreteSetAlgebra Ω) (U V : A.Event) :
    rawStoneHat A ⟨U.1 ∩ V.1,A.inter_mem U.2 V.2⟩ = rawStoneHat A U ∩ rawStoneHat A V := by
  apply rawStone_clopen_eq_of_trace A (rawStoneHat_isClopen A _)
    ((rawStoneHat_isClopen A U).inter (rawStoneHat_isClopen A V))
  rw [preimage_inter, rawStoneHat_preimage, rawStoneHat_preimage, rawStoneHat_preimage]

/-- Given the actual stopped finite blocks, every original positive
charge extension is a countably additive measure on the raw join.
Upstairs a full set of block carriers is proved from the base budget,
not by replacing any raw countable join with a clopen join. -/
theorem rawFiniteBlocks_allCA (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    (b : RawFiniteBlocks m n)
    (hTrace : ∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U → RawCellTrace (m := m) μ (b.cell i) U)
    (d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)))
    (hMarg : ∀ Z (hZ : RawMS m Z),
      rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) :
    @RawChargeCountablyAdditive Ω (m ⊔ n) d := by
  classical
  let r := m ⊔ n
  let A := rawSigmaAlgebra r
  let ν : Measure (RawStoneSpace A) := (rawChargeRadon d).1
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((rawChargeRadon d).1 : Measure (RawStoneSpace A)))
  obtain ⟨w,hw,_⟩ := (@actualStone_raw_charge_countablyAdditive_iff Ω r ν inferInstance).mpr
    (fun U hU ha h0 => by
      let C (i : b.Index) := rawStoneHat A ⟨b.cell i, b.cell_measurable i⟩
      let W (j : ℕ) := rawStoneHat A ⟨b.base j,(le_sup_left : m ≤ r) _ (b.base_measurable j)⟩
      let V (k : ℕ) := rawStoneHat A ⟨U k,hU k⟩
      let T := ⋂ k, V k
      have hc (i : b.Index) : IsClopen (C i) := rawStoneHat_isClopen A _
      have hw (j : ℕ) : IsClopen (W j) := rawStoneHat_isClopen A _
      have hv (k : ℕ) : IsClopen (V k) := rawStoneHat_isClopen A _
      have hPart (j : ℕ) : (⋃ k, C ⟨j,k⟩) = W j := by
        let a (k : Fin (b.width j)) : A.Event := ⟨b.cell ⟨j,k⟩,b.cell_measurable _⟩
        change (⋃ k, rawStoneHat A (a k)) = _
        have he := rawStoneHat_biUnion A (Finset.univ : Finset (Fin (b.width j))) a
        rw [show (⟨⋃ k ∈ (Finset.univ : Finset (Fin (b.width j))), (a k).1,
            A.biUnion_mem Finset.univ a⟩ : A.Event) =
            ⟨b.base j,(le_sup_left : m ≤ r) _ (b.base_measurable j)⟩ from
          Subtype.ext (by simpa only [Finset.mem_univ, iUnion_true] using b.block_cover j)] at he
        simpa only [Finset.mem_univ,iUnion_true] using he.symm
      have hReduce : (⋃ i, C i) = ⋃ j, W j := by rw [iUnion_sigma]; simp_rw [hPart]
      have hSep : Pairwise fun i j => Disjoint (W i) (W j) := by
        intro i j hij
        rw [Set.disjoint_iff_inter_eq_empty, ← rawStoneHat_event_inter]
        have hM : RawMS r (b.base i ∩ b.base j) :=
          (le_sup_left : m ≤ r) _ ((b.base_measurable i).inter (b.base_measurable j))
        have he : (⟨b.base i ∩ b.base j, hM⟩ : A.Event) = ⟨∅,A.empty_mem⟩ :=
          Subtype.ext (Set.disjoint_iff_inter_eq_empty.mp (b.base_disjoint hij))
        rw [he,rawStoneHat_empty]
      have hWMass : ν (⋃ j, W j) = ν univ := by
        rw [measure_iUnion hSep (fun j => (hw j).isClosed.measurableSet)]
        have hW (j : ℕ) : ν (W j) = μ (b.base j) :=
          (rawChargeRadon_hat d _).trans (hMarg _ (b.base_measurable j))
        simp_rw [hW]
        have ht : μ (⋃ i, b.base i) = ∑' i, μ (b.base i) :=
          measure_iUnion (μ := μ) b.base_disjoint b.base_measurable
        rw [← ht, b.base_cover]
        exact ((rawChargeRadon_mass d).trans (hMarg univ (@MeasurableSet.univ Ω m))).symm
      have hCoverNull : ν (⋃ i, C i)ᶜ = 0 := by
        rw [hReduce,measure_compl (MeasurableSet.iUnion (fun j => (hw j).isClosed.measurableSet))
          (measure_ne_top _ _),hWMass,tsub_self]
      have hCellNull (i : b.Index) : ν (T ∩ C i) = 0 := by
        have hmono : Antitone (fun k => V k ∩ C i) := by
          intro k l hkl
          exact inter_subset_inter ((rawStoneHat_order_iff A _ _).mpr (ha hkl)) Set.Subset.rfl
        change ν ((⋂ k, V k) ∩ C i) = 0
        rw [iInter_inter, hmono.measure_iInter
          (fun k => ((hv k).isClosed.measurableSet.inter (hc i).isClosed.measurableSet).nullMeasurableSet)
          ⟨0,measure_ne_top _ _⟩]
        have he (k : ℕ) : ν (V k ∩ C i) =
            rawSigmaValue d (b.cell i ∩ U k) ((b.cell_measurable i).inter (hU k)) := by
          change ν (rawStoneHat A ⟨U k,hU k⟩ ∩ rawStoneHat A ⟨b.cell i,b.cell_measurable i⟩) = _
          rw [inter_comm, ← rawStoneHat_event_inter]
          exact rawChargeRadon_hat d _
        rw [iInf_congr he]
        exact rawSigmaValue_stopped_cell_emptyTail d μ (le_sup_left : m ≤ r) hMarg
          (b.cell_measurable i) U hU (fun k => hTrace i _ (hU k)) ha h0
      have hNull : ν (⋃ i, T ∩ C i) = 0 := measure_iUnion_null hCellNull
      have hs : T ⊆ (⋃ i, T ∩ C i) ∪ (⋃ i, C i)ᶜ := by
        intro x hx
        by_cases h : x ∈ ⋃ i, C i
        · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
          exact Or.inl (Set.mem_iUnion.mpr ⟨i,hx,hi⟩)
        · exact Or.inr h
      exact measure_mono_null hs (measure_union_null hNull hCoverNull))
  exact ⟨w, fun Z => (hw Z.1 Z.2).trans (rawChargeRadon_hat d Z)⟩

/-- The finished downstream converse: stop data stated only with N
hulls gives both native countable additivity and literal generation. -/
theorem rawFiniteBlocks_converse_of_stopped_splits (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    (b : RawFiniteBlocks m n)
    (hStop : ∀ (i : b.Index) (U : Set Ω), RawMS n U →
      μ (rawBaseHull (m := m) μ (b.cell i ∩ U) ∩ rawBaseHull (m := m) μ (b.cell i ∩ Uᶜ)) = 0) :
    (∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
      (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
      @RawChargeCountablyAdditive Ω (m ⊔ n) d) ∧
    MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪ Set.range b.cell) = m ⊔ n := by
  have hTrace (i : b.Index) (U : Set Ω) (hU : RawMS (m ⊔ n) U) :
      RawCellTrace (m := m) μ (b.cell i) U :=
    @rawCellTrace_actual_join Ω m n μ (b.cell i) (hStop i) U hU
  exact ⟨fun d hd => rawFiniteBlocks_allCA μ b hTrace d hd,
    @rawFiniteBlocks_actual_join_generation Ω m n μ b hTrace⟩

#print axioms rawFiniteBlocks_allCA
#print axioms rawFiniteBlocks_converse_of_stopped_splits
end RawFiniteGlobalContinuity

section RawFiniteStopArithmetic
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

theorem rawBaseHull_union_ae (A B : Set Ω) :
    rawBaseHull (m := m) μ (A ∪ B) =ᵐ[μ]
      rawBaseHull (m := m) μ A ∪ rawBaseHull (m := m) μ B := by
  rw [Set.union_eq_iUnion (s₁ := A) (s₂ := B), Set.union_eq_iUnion]
  have eq : (fun b : Bool => rawBaseHull (m := m) μ (cond b A B)) =
      fun b => cond b (rawBaseHull (m := m) μ A) (rawBaseHull (m := m) μ B) := by
    funext b
    cases b <;> rfl
  exact eq ▸ rawBaseHull_iUnion_ae (m := m) μ (fun b : Bool => cond b A B)

noncomputable def rawHullBit (U : Set Ω) (x : Ω) : ℕ := by
  classical
  exact if x ∈ rawBaseHull (m := m) μ U then 1 else 0

omit [IsFiniteMeasure μ] in
theorem rawFiniteHullCount_sum_bits {n : MeasurableSpace Ω}
    (P : RawOutputFinitePartition n) (x : Ω) :
    rawFiniteHullCount (m := m) μ P x = ∑ i, rawHullBit (m := m) μ (P.cell i) x := by
  classical
  simp [rawFiniteHullCount,rawHullBit]

/-- The exact finite stopping implication: after a split produces no
increase in active-cell count on B, no single cell can have two
active children there. This needs only finite sums, the base-cut hull
rule, and the AE (not pointwise simultaneous) union rule. -/
theorem rawHull_stopped_split_of_no_count_increase {I : Type*} [Fintype I]
    (D : I → Set Ω) (B U : Set Ω) (hB : RawMS m B)
    (hStop : ∀ᵐ x ∂μ, x ∈ B →
      (∑ i, (rawHullBit (m := m) μ (D i ∩ U) x + rawHullBit (m := m) μ (D i ∩ Uᶜ) x)) ≤
        ∑ i, rawHullBit (m := m) μ (D i) x) (i : I) :
    μ (rawBaseHull (m := m) μ ((B ∩ D i) ∩ U) ∩
      rawBaseHull (m := m) μ ((B ∩ D i) ∩ Uᶜ)) = 0 := by
  classical
  have hFlag (j : I) : rawBaseHull (m := m) μ (D j) =ᵐ[μ]
      rawBaseHull (m := m) μ (D j ∩ U) ∪ rawBaseHull (m := m) μ (D j ∩ Uᶜ) := by
    have hsplit : (D j ∩ U) ∪ (D j ∩ Uᶜ) = D j := by
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have he := rawBaseHull_union_ae μ (D j ∩ U) (D j ∩ Uᶜ)
    rw [hsplit] at he
    exact he
  have hFlags : ∀ᵐ x ∂μ, ∀ j, (x ∈ rawBaseHull (m := m) μ (D j)) =
      (x ∈ rawBaseHull (m := m) μ (D j ∩ U) ∪ rawBaseHull (m := m) μ (D j ∩ Uᶜ)) :=
    ae_all_iff.mpr hFlag
  have hcut (V : Set Ω) : rawBaseHull (m := m) μ ((B ∩ D i) ∩ V) =ᵐ[μ]
      B ∩ rawBaseHull (m := m) μ (D i ∩ V) := by
    rw [inter_assoc]
    exact rawBaseHull_baseCut_ae μ hB
  have hAE : ∀ᵐ x ∂μ, x ∉ rawBaseHull (m := m) μ ((B ∩ D i) ∩ U) ∩
      rawBaseHull (m := m) μ ((B ∩ D i) ∩ Uᶜ) := by
    filter_upwards [hStop,hFlags,hcut U,hcut Uᶜ] with x hs hf hl hr
    intro hcl
    obtain ⟨hxB,hxl⟩ := (Iff.of_eq hl).mp hcl.1
    have hxr := ((Iff.of_eq hr).mp hcl.2).2
    have hle (j : I) : rawHullBit (m := m) μ (D j) x ≤
        rawHullBit (m := m) μ (D j ∩ U) x + rawHullBit (m := m) μ (D j ∩ Uᶜ) x := by
      unfold rawHullBit
      by_cases hp : x ∈ rawBaseHull (m := m) μ (D j)
      · rcases (Iff.of_eq (hf j)).mp hp with h | h <;> simp [hp,h]
      · simp [hp]
    have hlt : rawHullBit (m := m) μ (D i) x <
        rawHullBit (m := m) μ (D i ∩ U) x + rawHullBit (m := m) μ (D i ∩ Uᶜ) x := by
      have hp := (Iff.of_eq (hf i)).mpr (Or.inl hxl)
      simp [rawHullBit, hp, hxl, hxr]
    exact (not_lt_of_ge (hs hxB)) (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩)
  have he := ae_iff.mp hAE
  classical
  rw [show {a | ¬ a ∉ rawBaseHull (m := m) μ ((B ∩ D i) ∩ U) ∩
      rawBaseHull (m := m) μ ((B ∩ D i) ∩ Uᶜ)} =
      rawBaseHull (m := m) μ ((B ∩ D i) ∩ U) ∩ rawBaseHull (m := m) μ ((B ∩ D i) ∩ Uᶜ) by
    ext x
    simp only [mem_ofPred_eq,not_not]] at he
  exact he

#print axioms rawHull_stopped_split_of_no_count_increase
end RawFiniteStopArithmetic

end InvariantsAndUniversality.MeasureGeometry

end
