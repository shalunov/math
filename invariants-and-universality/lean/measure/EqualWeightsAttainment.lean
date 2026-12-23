module
public import BestApproximations
public import PackingFiniteAndAtomic
public import Mathlib.Analysis.SpecificLimits.Basic
import all BestApproximations
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 950000

def allocationWeight {n : ℕ} (a : Fin n→ℕ) (j : ℕ) : ℝ≥0∞ :=
  ∑ k, if a k=j then (n:ℝ≥0∞)⁻¹ else 0

def allocationScore {n : ℕ} (b : ℕ→ℝ≥0∞) (a : Fin n→ℕ) : ℝ≥0∞ :=
  ∑' j, min (b j) (allocationWeight a j)

theorem compact_mask_allocation_exists {n : ℕ} (hn : 0<n) (b : ℕ→ℝ≥0∞)
    (hb : (∑' j,b j)≤1) :
    ∃ a : Fin n→ℕ, ∀ w : Fin n→ℕ, allocationScore b w≤allocationScore b a := by
  classical
  let V := Fin n→ℕ→Bool
  let K : Set V := {a | ∀ k j l, j≠l → ¬(a k j=true ∧ a k l=true)}
  have hKC : IsClosed K := by
    have hEq : K = ⋂ k : Fin n, ⋂ j : ℕ, ⋂ l : ℕ, ⋂ (_ : j≠l),
        {a : V | ¬(a k j=true ∧ a k l=true)} := by
      ext a
      simp [K]
    rw [hEq]
    refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun l =>
      isClosed_iInter fun h => ?_
    have h1 : Continuous (fun a : V => a k j) := (continuous_apply j).comp (continuous_apply k)
    have h2 : Continuous (fun a : V => a k l) := (continuous_apply l).comp (continuous_apply k)
    exact (((isOpen_discrete ({true}:Set Bool)).preimage h1).inter ((isOpen_discrete ({true}:Set Bool)).preimage h2)).isClosed_compl
  have hKne : K.Nonempty := ⟨fun _ _ => false,by simp [K]⟩
  let g (a : V) (j : ℕ) : ℝ≥0∞ := ∑ k, if a k j then (n:ℝ≥0∞)⁻¹ else 0
  have hbFin (j : ℕ) : b j≠⊤ := ne_top_of_le_ne_top (by simp) ((ENNReal.le_tsum j).trans hb)
  have hI : (n:ℝ≥0∞)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.ne_of_gt hn)
  have hGfin (a : V) (j : ℕ) : g a j≠⊤ :=
    ENNReal.sum_ne_top.mpr (fun k _ => by by_cases h : a k j=true <;> simp [h,hI])
  let score (a : V) : ℝ := ∑' j, min (b j).toReal (g a j).toReal
  have hCont : Continuous score := by
    apply continuous_tsum
    · intro j
      apply continuous_const.min
      have hG : (fun a : V => (g a j).toReal) =
          fun a => ∑ k, if a k j then ((n:ℝ≥0∞)⁻¹).toReal else 0 := by
        funext a
        rw [show g a j=_ from rfl,ENNReal.toReal_sum (fun k _ => by by_cases h : a k j=true <;> simp [h,hI])]
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : a k j=true <;> simp [h]
      rw [hG]
      exact continuous_finsetSum _ fun k _ =>
        Continuous.comp (continuous_of_discreteTopology (f := fun u : Bool =>
          if u then ((n:ℝ≥0∞)⁻¹).toReal else 0)) ((continuous_apply j).comp (continuous_apply k))
    · exact ENNReal.summable_toReal (ne_top_of_le_ne_top (by simp) hb)
    · intro j a
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact min_le_left _ _
  obtain ⟨m,hm,hMax⟩ := hKC.isCompact.exists_isMaxOn hKne hCont.continuousOn
  let a (k : Fin n) : ℕ := if h : ∃ j,m k j=true then Classical.choose h else 0
  have hRecover (k : Fin n) (j : ℕ) (h : m k j=true) : a k=j := by
    have he : ∃ t,m k t=true := ⟨j,h⟩
    rw [show a k=Classical.choose he from dite_eq_left he]
    by_contra hne
    exact hm k _ _ hne ⟨Classical.choose_spec he,h⟩
  let mask (w : Fin n→ℕ) (k : Fin n) (j : ℕ) := decide (w k=j)
  have hMask (w : Fin n→ℕ) : mask w∈K := by
    intro k j l hjl h
    exact hjl ((of_decide_eq_true h.1).symm.trans (of_decide_eq_true h.2))
  have hgMatch (w : Fin n→ℕ) (j : ℕ) : g (mask w) j=allocationWeight w j := by
    simp [g,mask,allocationWeight]
  have hConv (w : Fin n→ℕ) : (allocationScore b w).toReal=score (mask w) := by
    unfold allocationScore score
    rw [ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top (hbFin j) (min_le_left _ _))]
    apply tsum_congr
    intro j
    rw [← hgMatch,ENNReal.toReal_min (hbFin j) (hGfin _ j)]
  refine ⟨a,?_⟩
  intro w
  apply (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (by simp) ((ENNReal.tsum_le_tsum fun j => min_le_left _ _).trans hb))
    (ne_top_of_le_ne_top (by simp) ((ENNReal.tsum_le_tsum fun j => min_le_left _ _).trans hb))).mp
  change (allocationScore b w).toReal≤(allocationScore b a).toReal
  rw [hConv,hConv]
  apply (hMax (hMask w)).trans
  unfold score
  apply Summable.tsum_le_tsum
  · intro j
    apply min_le_min le_rfl
    apply ENNReal.toReal_mono (hGfin _ _)
    rw [hgMatch]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : m k j=true
    · simp [h,hRecover k j h]
    · simp [h]
  · exact (ENNReal.summable_toReal (ne_top_of_le_ne_top (by simp) hb)).of_nonneg_of_le
      (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun _ => min_le_left _ _)
  · exact (ENNReal.summable_toReal (ne_top_of_le_ne_top (by simp) hb)).of_nonneg_of_le
      (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun _ => min_le_left _ _)

#print axioms compact_mask_allocation_exists
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 950000
variable {X : Type*} [MeasurableSpace X]

theorem allocationScore_measurable {n : ℕ} (a : Fin n→ℕ) {f : ℕ→X→ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) : Measurable (fun x => allocationScore (fun j => f j x) a) :=
  Measurable.tsum (fun j => (hf j).min measurable_const)

theorem measurable_chart_allocation_opt {n : ℕ} (hn : 0<n) {f : ℕ→X→ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hSum : ∀ x, (∑' j,f j x)≤1) :
    ∃ (a : X→Fin n→ℕ), Measurable a ∧ ∀ x (w : Fin n→ℕ),
      allocationScore (fun j => f j x) w ≤ allocationScore (fun j => f j x) (a x) := by
  classical
  obtain ⟨W,hW⟩ := countable_subset_sequence_cover (J:=(Set.univ : Set (Fin n→ℕ)))
    (Set.to_countable _) (fun _ => 0)
  let E (x : X) (k : ℕ) := ∀ j, allocationScore (fun t => f t x) (W j)≤allocationScore (fun t => f t x) (W k)
  have hE (k : ℕ) : MeasurableSet {x | E x k} := by
    have he : {x | E x k}=⋂ j, {x | allocationScore (fun t => f t x) (W j)≤
      allocationScore (fun t => f t x) (W k)} := by ext a; simp [E]
    rw [he]
    exact MeasurableSet.iInter (fun j => measurableSet_le
      (allocationScore_measurable (W j) hf) (allocationScore_measurable (W k) hf))
  obtain ⟨s,hs,hPick⟩ := measurable_first_nat hE
  refine ⟨W∘s,(measurable_of_countable W).comp hs,?_⟩
  intro x w
  obtain ⟨a,ha⟩ := compact_mask_allocation_exists hn (fun t => f t x) (hSum x)
  obtain ⟨k,hk⟩ := hW (mem_univ a)
  have he : E x k := by
    intro j
    exact (ha (W j)).trans_eq (congrArg (allocationScore (fun t => f t x)) hk.symm)
  obtain ⟨j,hj⟩ := hW (mem_univ w)
  exact (congrArg (allocationScore (fun t => f t x)) hj.symm).trans_le (hPick x ⟨k,he⟩ j)

#print axioms measurable_chart_allocation_opt
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1050000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

def chartEqualAverage (P : Y→Measure S) (p : S→X) {n : ℕ}
    (e : Fin n→TraceLiftIndex P p) : Measure S :=
  Measure.sum (fun k => ((n:ℝ≥0∞)⁻¹) • P (e k).1)

include hp hP in
theorem chartEqualAverage_map {n : ℕ} (hn : 0<n) (e : Fin n→TraceLiftIndex P p) :
    (chartEqualAverage P p e).map p=μ := by
  have hnZ : (n:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold chartEqualAverage
  rw [Measure.map_sum hp.aemeasurable]
  simp_rw [Measure.map_smul _ hp.aemeasurable,hP]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.mul_inv_cancel hnZ (by simp),one_mul]

include hp hP hFull in
theorem chart_allocation_realizes_overlap_lower
    (i : Y) (F : TraceFragmentDensityChart P p (P i)) {n : ℕ}
    (a : X→Fin n→ℕ) (ha : Measurable a) :
    ∃ e : Fin n→TraceLiftIndex P p,
      (∫⁻ x, allocationScore (fun j => F.mass j x) (a x) ∂μ) ≤ (P i⊓chartEqualAverage P p e) univ := by
  let e₀ := F.fragments.source
  let α (k : Fin n) (x : X) := a x k
  have hα (k : Fin n) : Measurable (α k) := (measurable_pi_apply k).comp ha
  choose e he using fun k => countableTracePasting_exact hp hP hFull e₀ (α k) (hα k)
  let g (j : ℕ) (x : X) := allocationWeight (a x) j
  let b (j : ℕ) (x : X) := min (F.mass j x) (g j x)
  have hg (j : ℕ) : Measurable (g j) :=
    Finset.measurable_sum _ (fun k _ => measurable_const.ite (hα k (measurableSet_singleton j)) measurable_const)
  have hb (j : ℕ) : Measurable (b j) := (F.measurable_mass j).min (hg j)
  let v := Measure.sum (fun j => (P (e₀ j).1).withDensity (b j∘p))
  have hV₁ : v≤P i := by
    apply Measure.le_iff.mpr
    intro C hC
    have h (j : ℕ) : (P (e₀ j).1).withDensity (b j∘p)≤(P i).restrict (F.fragments.carrier j) := by
      rw [← F.actual_mass j]
      exact withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
    calc
      v C = ∑' j,(P (e₀ j).1).withDensity (b j∘p) C := Measure.sum_apply _ hC
      _ ≤ ∑' j,((P i).restrict (F.fragments.carrier j)) C := ENNReal.tsum_le_tsum (fun j => h j C)
      _ = finiteBandPart (traceLift P p) (P i) C := by
        rw [← F.fragments.exact_projection,Measure.sum_apply _ hC]
      _ ≤ (P i) C := finiteBandPart_le _ _ _
  have hAvg : chartEqualAverage P p e=
      Measure.sum (fun j => (P (e₀ j).1).withDensity (g j∘p)) := by
    change chartEqualAverage P p e =
      Measure.sum (fun j => (P (e₀ j).1).withDensity
        ((fun x => ∑ k, if α k x=j then (n:ℝ≥0∞)⁻¹ else 0)∘p))
    rw [← weighted_head_recombination hp α hα (fun _ _ => (n:ℝ≥0∞)⁻¹)
      (fun _ => measurable_const) (fun j => P (e₀ j).1) (fun k => P (e k).1) he]
    simp only [chartEqualAverage,Function.comp_def,withDensity_const]
  have hV₂ : v≤chartEqualAverage P p e := by
    rw [hAvg]
    apply Measure.le_iff.mpr
    intro C hC
    change (Measure.sum (fun j => (P (e₀ j).1).withDensity (b j∘p))) C ≤ _
    rw [Measure.sum_apply _ hC,Measure.sum_apply _ hC]
    exact ENNReal.tsum_le_tsum (fun j => withDensity_mono (Eventually.of_forall
      (fun x => min_le_right _ _)) C)
  have hV : v univ=∫⁻ x, allocationScore (fun j => F.mass j x) (a x) ∂μ := by
    unfold allocationScore
    rw [lintegral_tsum (fun j => (hb j).aemeasurable)]
    change (Measure.sum (fun j => (P (e₀ j).1).withDensity (b j∘p))) univ=_
    rw [Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro j
    rw [← preimage_univ (f:=p),← Measure.map_apply hp MeasurableSet.univ,
      map_withDensity_pullback_exact hp _ (hb j),hP,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact ⟨e,hV ▸ (le_inf hV₁ hV₂) univ⟩

#print axioms chart_allocation_realizes_overlap_lower
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1250000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem allocation_densities_monotone {g h : X→ℝ≥0∞}
    (hg : Measurable g) (hle : μ.withDensity g≤μ.withDensity h) : g≤ᵐ[μ] h := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hg
  intro A hA _
  rw [← withDensity_apply _ hA, ← withDensity_apply _ hA]
  exact hle A

include hp hP in
theorem chart_allocation_controls_all_equalAverages
    (i : Y) (F : TraceFragmentDensityChart P p (P i)) {n : ℕ}
    (a : X→Fin n→ℕ) (_ha : Measurable a)
    (hOpt : ∀ x (w : Fin n→ℕ), allocationScore (fun j => F.mass j x) w≤allocationScore (fun j => F.mass j x) (a x))
    (e : Fin n→TraceLiftIndex P p) :
    (P i⊓chartEqualAverage P p e) univ ≤
      (∫⁻ x, allocationScore (fun j => F.mass j x) (a x) ∂μ) := by
  classical
  let C := F.fragments.carrier
  let v := chartEqualAverage P p e
  let τ := P i⊓v
  let σ (q : ℕ) := τ.restrict (C q)
  let b (q : ℕ) := (σ q).map p
  letI : IsFiniteMeasure τ := isFiniteMeasure_of_le _ (inf_le_left : τ≤P i)
  have hv : CountablyGeneratedAC (traceLift P p) v :=
    CountablyGeneratedAC.sum (fun k => (CountablyGeneratedAC.generator (traceLift P p) (e k)).smul _)
  have hAC : CountablyGeneratedAC (traceLift P p) τ := hv.mono inf_le_right
  have hBand : τ≤finiteBandPart (traceLift P p) (P i) :=
    finiteBandPart_greatest _ hAC inf_le_left
  have hU : finiteBandPart (traceLift P p) (P i)=(P i).restrict (⋃ q,C q) := by
    rw [← F.fragments.exact_projection,Measure.restrict_iUnion F.fragments.disjoint F.fragments.measurable_carrier]
  have hτ := Measure.restrict_eq_self_of_ae_mem
    (hBand.absolutelyContinuous.ae_le (hU ▸ ae_restrict_mem (μ := P i)
      (MeasurableSet.iUnion F.fragments.measurable_carrier)))
  have hσ : Measure.sum σ=τ := by
    rw [← Measure.restrict_iUnion F.fragments.disjoint F.fragments.measurable_carrier,hτ]
  have hbμ (q : ℕ) : b q≤μ := by
    rw [← hP i]
    exact Measure.map_mono (Measure.restrict_le_self.trans inf_le_left) hp
  let g (q : ℕ) := (b q).rnDeriv μ
  have hgM (q : ℕ) : Measurable (g q) := Measure.measurable_rnDeriv _ _
  have hgB (q : ℕ) : μ.withDensity (g q)=b q :=
    Measure.withDensity_rnDeriv_eq _ _ (hbμ q).absolutelyContinuous
  have hgLe (q : ℕ) : g q≤ᵐ[μ] F.mass q := by
    apply allocation_densities_monotone (hgM q)
    rw [hgB,← hP (F.fragments.source q).1,← map_withDensity_pullback_exact hp _ (F.measurable_mass q),
      F.actual_mass]
    exact Measure.map_mono (Measure.restrict_mono_measure (inf_le_left : τ≤P i) (C q)) hp
  choose U hUm hUe using
    fun (k : Fin n) q => (e k).2 (C q) (F.fragments.measurable_carrier q)
  have hUnique (k : Fin n) (q r : ℕ) (hqr : q≠r) :
      ∀ᵐ x ∂μ, ¬ (x∈U k q ∧ x∈U k r) := by
    rw [← hP (e k).1]
    apply (ae_map_iff hp.aemeasurable ((hUm k q).inter (hUm k r)).compl).mpr
    filter_upwards [hUe k q,hUe k r] with s hq hr
    intro hs
    exact (disjoint_left.mp (F.fragments.disjoint hqr))
      ((Iff.of_eq hq).mpr hs.1) ((Iff.of_eq hr).mpr hs.2)
  have hUnique' : ∀ᵐ x ∂μ, ∀ k q r, x∈U k q → x∈U k r → q=r := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro r
    by_cases eq : q=r
    · exact Eventually.of_forall (fun _ _ _ => eq)
    · exact (hUnique k q r eq).mono (fun _ hn hq hr => (hn ⟨hq,hr⟩).elim)
  let w (q : ℕ) (x : X) : ℝ≥0∞ := ∑ k : Fin n, (U k q).indicator (fun _ => (n:ℝ≥0∞)⁻¹) x
  have hVmap (q : ℕ) : (v.restrict (C q)).map p=μ.withDensity (w q) := by
    let t (k : Fin n) := (U k q).indicator (fun _ : X => (n:ℝ≥0∞)⁻¹)
    have ht (k : Fin n) : Measurable (t k) := measurable_const.indicator (hUm k q)
    have h1 (k : Fin n) : ((((n:ℝ≥0∞)⁻¹) • P (e k).1).restrict (C q)).map p
        = μ.withDensity (t k) := by
      rw [Measure.restrict_smul,Measure.map_smul _ hp.aemeasurable,
        Measure.restrict_congr_set (hUe k q),← Measure.restrict_map hp (hUm k q),hP]
      rw [show t k=_ from rfl,withDensity_indicator (hUm k q),withDensity_const]
    unfold v chartEqualAverage
    rw [Measure.restrict_sum _ (F.fragments.measurable_carrier q),Measure.map_sum hp.aemeasurable]
    rw [show (fun k : Fin n => ((((n:ℝ≥0∞)⁻¹) • P (e k).1).restrict (C q)).map p) =
      (fun k => μ.withDensity (t k)) from funext h1]
    rw [← withDensity_tsum ht]
    congr 1
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
  have hgW (q : ℕ) : g q≤ᵐ[μ] w q := by
    apply allocation_densities_monotone (hgM q)
    rw [hgB,← hVmap]
    exact Measure.map_mono (Measure.restrict_mono_measure (inf_le_right : τ≤v) (C q)) hp
  have hPoint : ∀ᵐ x ∂μ, (∑' q,g q x)≤allocationScore (fun j => F.mass j x) (a x) := by
    filter_upwards [ae_all_iff.mpr hgLe,ae_all_iff.mpr hgW,hUnique'] with x hl hw hu
    let s (k : Fin n) := if h : ∃ j,x∈U k j then Classical.choose h else 0
    have hRec (k : Fin n) (j : ℕ) (hx : x∈U k j) : s k=j := by
      have h : ∃ q,x∈U k q := ⟨j,hx⟩
      rw [show s k=Classical.choose h from dite_eq_left h]
      exact hu _ _ _ (Classical.choose_spec h) hx
    have hS (q : ℕ) : w q x≤allocationWeight s q := by
      unfold w allocationWeight
      apply Finset.sum_le_sum
      intro k _
      by_cases h : x∈U k q
      · simp [h,hRec k q h]
      · simp [h]
    apply le_trans _ (hOpt x s)
    exact ENNReal.tsum_le_tsum (fun j => le_min (hl j) ((hw j).trans (hS j)))
  have hMass : τ univ = ∫⁻ x, (∑' q, g q x) ∂μ := by
    rw [lintegral_tsum (fun q => (hgM q).aemeasurable),← hσ,Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro q
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,hgB,
      Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  rw [hMass]
  exact lintegral_mono_ae hPoint

include hp hP hFull in
theorem every_equalTraceBest_attains (e₀ : TraceLiftIndex P p) (i : Y) {n : ℕ} (hn : 0<n) :
    ∃ e : Fin n→TraceLiftIndex P p, ∀ w : Fin n→TraceLiftIndex P p,
      overlapDistance (P i) (chartEqualAverage P p e)≤overlapDistance (P i) (chartEqualAverage P p w) := by
  obtain ⟨F⟩ := traceFragmentDensityChart_exists hp hP i e₀
  obtain ⟨a,ha,hOpt⟩ := measurable_chart_allocation_opt hn F.measurable_mass F.sum_le_one
  obtain ⟨e,he⟩ := chart_allocation_realizes_overlap_lower hp hP hFull i F a ha
  refine ⟨e,fun w => ?_⟩
  rw [overlapDistance,overlapDistance]
  apply sub_le_sub_left
  have hle := (chart_allocation_controls_all_equalAverages hp hP i F a ha hOpt w).trans he
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (P i) univ)
    ((show P i⊓chartEqualAverage P p e≤P i from inf_le_left) univ)) hle

#print axioms chart_allocation_controls_all_equalAverages
#print axioms every_equalTraceBest_attains
end
end InvariantsAndUniversality.MeasureGeometry
