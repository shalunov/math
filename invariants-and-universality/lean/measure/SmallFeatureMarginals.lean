
module
public import CutNetwork
import all CutNetwork
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import all MinimaxRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section SmallFeatures
variable {S X I : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (p : C(S,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]

def nonnegativeWeightedMarginal (h : C(S,ℝ)) (a : ActualNarrowRadonLaw S) : Measure X :=
  (a.law.withDensity (ENNReal.ofReal ∘ h)).map p

theorem weightedMarginal_le_of_unit (h : C(S,ℝ)) (h1 : ∀ s,h s≤1)
    (a : ActualNarrowRadonLaw S) (ha : a.law.map p=μ) :
    nonnegativeWeightedMarginal p h a≤μ := by
  rw [← ha,nonnegativeWeightedMarginal]
  refine Measure.map_mono ?_ p.continuous.measurable
  have he : a.law.withDensity (ENNReal.ofReal ∘ h)≤a.law.withDensity 1 :=
    withDensity_mono (Eventually.of_forall fun s => by
      change ENNReal.ofReal (h s)≤1
      simpa using ENNReal.ofReal_le_ofReal (h1 s))
  exact he.trans_eq withDensity_one

theorem weightedMarginal_mass_on_cut (h : C(S,ℝ)) (h0 : ∀ s,0≤h s)
    (a : ActualNarrowRadonLaw S) (E : Set X) (hE : MeasurableSet E) :
    (nonnegativeWeightedMarginal p h a).real E = ∫ x in p⁻¹'E,h x ∂a.law := by
  unfold nonnegativeWeightedMarginal Measure.real
  rw [Measure.map_apply p.continuous.measurable hE,withDensity_apply _ (p.continuous.measurable hE)]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    h.continuous.measurable.aestronglyMeasurable).symm

theorem test_with_weightedMarginal (h : C(S,ℝ)) (h0 : ∀ s,0≤h s)
    (a : ActualNarrowRadonLaw S) (g : C(X,ℝ)) :
    (∫ x, g x ∂(nonnegativeWeightedMarginal p h a)) = actualNarrowRead a (h*(g.comp p)) := by
  unfold nonnegativeWeightedMarginal actualNarrowRead
  rw [integral_map p.continuous.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp h.continuous.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change (ENNReal.ofReal (h x)).toReal*g (p x)=h x*g (p x)
    rw [ENNReal.toReal_ofReal (h0 x)])

theorem real_mass_distance_from_cap (ν : Measure X) (hν : ν≤μ) (E F : Set X)
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |ν.real E-ν.real F|≤μ.real (E∆F) := by
  have h1 (U V : Set X) (hV : MeasurableSet V) :
      ν.real U-ν.real V≤μ.real (U∆V) := by
    have hs : U ⊆ V∪(U∆V) := fun x hx => by
      by_cases h : x∈V
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx,h⟩)
    have he : ν U≤ν V+μ (U∆V) :=
      (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add_right (hν _) _))
    have hp : ν V≠∞ := ne_top_of_le_ne_top (measure_ne_top μ V) (hν V)
    have he' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,measure_ne_top μ _⟩) he
    rw [ENNReal.toReal_add hp (measure_ne_top μ _)] at he'
    change (ν U).toReal-(ν V).toReal≤(μ (U∆V)).toReal
    linarith
  exact abs_le.mpr ⟨by have h := h1 F E hE; rw [symmDiff_comm] at h; linarith,h1 E F hF⟩

def ReadoutApproximationSchedule (B : I→ActualMeasuredSubcut (univ : Set X)) :=
  ∀ i n, ∃ (u : C(X,ℝ)) (E : Set X), MeasurableSet E ∧ μ E<ENNReal.ofReal (1/(n+1:ℕ):ℝ) ∧
    (∀ x,0≤u x ∧ u x≤1) ∧ ∀ x∉E,u x=(B i).1.indicator (1:X→ℝ) x

theorem weighted_marginal_separated_by_small_base_reads {D : Set X} (hD : MeasurableSet D)
    (B : I→ActualMeasuredSubcut D)
    (hDense : ∀ E : ActualMeasuredSubcut D,∀ ε:ℝ,0<ε→∃ i, μ.real (E.1∆(B i).1)<ε)
    (g : I→ℕ→C(X,ℝ)) (E0 : I→ℕ→Set X)
    (hg : ∀ i n,(∀ x,0≤g i n x ∧ g i n x≤1) ∧
      ∀ x∉E0 i n,g i n x=(B i).1.indicator (1:X→ℝ) x)
    (hE0 : ∀ i n,MeasurableSet (E0 i n) ∧ μ (E0 i n)<ENNReal.ofReal (1/(n+1:ℕ):ℝ))
    (h : C(S,ℝ)) (hh : ∀ s,0≤h s ∧ h s≤1)
    (a b : ActualNarrowRadonLaw S) (ha : a.law.map p=μ) (hb : b.law.map p=μ)
    (hoff : a.law.restrict (p⁻¹'Dᶜ)=b.law.restrict (p⁻¹'Dᶜ))
    (hRead : ∀ i n, actualNarrowRead a (h*((g i n).comp p))=actualNarrowRead b (h*((g i n).comp p))) :
    nonnegativeWeightedMarginal p h a=nonnegativeWeightedMarginal p h b := by
  let α := nonnegativeWeightedMarginal p h a
  let β := nonnegativeWeightedMarginal p h b
  have hα := weightedMarginal_le_of_unit p μ h (fun x => (hh x).2) a ha
  have hβ := weightedMarginal_le_of_unit p μ h (fun x => (hh x).2) b hb
  have hf : ‖h‖≤1 := (h.norm_le (by norm_num : (0:ℝ)≤1)).mpr
    (fun x => by simpa [Real.norm_of_nonneg (hh x).1] using (hh x).2)
  have hab (i n) : |α.real (B i).1-β.real (B i).1|≤2*μ.real (E0 i n) := by
    have h₁ := narrow_weighted_cut_uniform p μ a ha.le (B i).1 (E0 i n) (B i).2.1 (hE0 i n).1
      (g i n) (hg i n).1 (hg i n).2 h
    have h₂ := narrow_weighted_cut_uniform p μ b hb.le (B i).1 (E0 i n) (B i).2.1 (hE0 i n).1
      (g i n) (hg i n).1 (hg i n).2 h
    rw [← weightedMarginal_mass_on_cut p h (fun s => (hh s).1) a (B i).1 (B i).2.1,hRead i n] at h₁
    rw [← weightedMarginal_mass_on_cut p h (fun s => (hh s).1) b (B i).1 (B i).2.1] at h₂
    have hμ0 : 0≤μ.real (E0 i n) := ENNReal.toReal_nonneg
    have hMul := mul_le_mul_of_nonneg_left hf hμ0
    rw [mul_one] at hMul
    have h₁' : |α.real (B i).1-actualNarrowRead b (h*((g i n).comp p))|≤μ.real (E0 i n)*‖h‖ := h₁
    have h₂' : |β.real (B i).1-actualNarrowRead b (h*((g i n).comp p))|≤μ.real (E0 i n)*‖h‖ := h₂
    rw [abs_le] at h₁' h₂' ⊢
    exact ⟨by linarith [h₁'.1,h₂'.2], by linarith [h₁'.2,h₂'.1]⟩
  have hCut (E : ActualMeasuredSubcut D) : α E.1=β E.1 := by
    have hEqR : |α.real E.1-β.real E.1|=0 := by
      by_contra h0
      let δ := |α.real E.1-β.real E.1|/8
      have hd : 0<δ := div_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) (by norm_num)
      obtain ⟨i,hi⟩ := hDense E δ hd
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
      have hn' : (1/(n+1:ℕ):ℝ)<δ := by exact_mod_cast hn
      have hSmall : μ.real (E0 i n)≤(1/(n+1:ℕ):ℝ) := by
        unfold Measure.real
        have hpos : 0≤(1/(n+1:ℕ):ℝ) := by positivity
        simpa only [ENNReal.toReal_ofReal hpos] using
          ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r:=(1/(n+1:ℕ):ℝ))) (hE0 i n).2.le
      have hA := real_mass_distance_from_cap μ α hα E.1 (B i).1 E.2.1 (B i).2.1
      have hB := real_mass_distance_from_cap μ β hβ E.1 (B i).1 E.2.1 (B i).2.1
      have hMid := hab i n
      rw [abs_le] at hA hB hMid
      have hPos : 0 < |α.real E.1-β.real E.1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have he : |α.real E.1-β.real E.1|≤4*δ := by
        rw [abs_le]
        exact ⟨by linarith [hA.1,hB.2,hMid.1], by linarith [hA.2,hB.1,hMid.2]⟩
      dsimp only [δ] at he
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (measure_ne_top μ E.1) (hα E.1))
      (ne_top_of_le_ne_top (measure_ne_top μ E.1) (hβ E.1))).mp (sub_eq_zero.mp (abs_eq_zero.mp hEqR))
  have hz : α.restrict Dᶜ=β.restrict Dᶜ := by
    unfold α β nonnegativeWeightedMarginal
    rw [Measure.restrict_map p.continuous.measurable hD.compl,
      Measure.restrict_map p.continuous.measurable hD.compl,
      MeasureTheory.restrict_withDensity (p.continuous.measurable hD.compl),
      MeasureTheory.restrict_withDensity (p.continuous.measurable hD.compl),hoff]
  ext1 E hE
  have hD' : α.restrict D=β.restrict D := by
    ext1 T hT
    simp only [Measure.restrict_apply hT]
    exact hCut ⟨T∩D,hT.inter hD,inter_subset_right⟩
  have hWhole : α=β := (Measure.restrict_add_restrict_compl hD).symm.trans
    ((congrArg₂ (·+·) hD' hz).trans (Measure.restrict_add_restrict_compl hD))
  exact congrArg (fun z : Measure X => z E) hWhole

#print axioms weighted_marginal_separated_by_small_base_reads
end SmallFeatures

end
end InvariantsAndUniversality.MeasureGeometry
