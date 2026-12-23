module
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import SharpRepairParametricBorelAccount
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
public import FiniteLift
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.FieldSimp
public import SharpRepairBound
import all SharpRepairBound
public import Mathlib.MeasureTheory.Integral.Prod
public section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace InvariantsUniversality.Transport.SharpRepair
theorem fixed_reference_ac_overlap_sup {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ν ≪ μ ↔ ν univ ≤ ⨆ n : ℕ, (ν ⊓ (n : ℝ≥0∞) • μ) univ := by
  constructor
  · intro h
    let f := ν.rnDeriv μ
    have hf : Measurable f := Measure.measurable_rnDeriv _ _
    have hν : μ.withDensity f = ν := Measure.withDensity_rnDeriv_eq _ _ h
    let g (n : ℕ) (z : X) := min (f z) (n : ℝ≥0∞)
    have hg (n : ℕ) : Measurable (g n) := hf.min measurable_const
    have hm : Monotone g := by
      intro n m hn z
      exact min_le_min_left _ (by exact_mod_cast hn)
    have hs (z : X) : (⨆ n, g n z) = f z := by
      by_cases ht : f z = ∞
      · simp [g,ht,ENNReal.iSup_natCast]
      · obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
        apply le_antisymm (iSup_le fun n => min_le_left _ _)
        exact (min_eq_left hn.le).ge.trans (le_iSup (fun n => g n z) n)
    calc
      ν univ = ∫⁻ z, f z ∂μ := by rw [← hν,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
      _ = ⨆ n, ∫⁻ z, g n z ∂μ := by rw [← lintegral_iSup hg hm]; simp_rw [hs]
      _ ≤ _ := by
        apply iSup_le
        intro n
        have he := physical_density_inf (ρ:=μ) hf (measurable_const (a:=(n:ℝ≥0∞)))
        rw [hν,withDensity_const] at he
        apply le_iSup_of_le n
        rw [← he,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hμ
    have hB (n : ℕ) : (ν ⊓ (n : ℝ≥0∞) • μ) univ ≤ ν Aᶜ := by
      let p := ν ⊓ (n : ℝ≥0∞) • μ
      have hp : p A = 0 := le_antisymm (by
        have hle := (inf_le_right : p ≤ (n:ℝ≥0∞) • μ) A
        rwa [Measure.smul_apply,hμ,smul_zero] at hle) bot_le
      rw [← measure_add_measure_compl hA,hp,zero_add]
      exact (inf_le_left : p ≤ ν) Aᶜ
    have hz : ν univ = ν Aᶜ := (h.trans (iSup_le hB)).antisymm (measure_mono (subset_univ _))
    have hn := measure_add_measure_compl (μ:=ν) hA
    rw [hz] at hn
    apply (ENNReal.add_left_inj (measure_ne_top ν Aᶜ)).1
    simpa using hn

end InvariantsUniversality.Transport.SharpRepair

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def crossBuffer (μ : Measure X) (ν : Measure Y) (p : Measure (X×Y)) :
    Measure (X×Y) :=
  (1+(1-p univ))⁻¹ • (p + (μ-p.fst).prod ν + μ.prod (ν-p.snd))

/-- The book's product cross-buffer refills any physical partial law,
retaining its exact marginal deficits, and does not introduce an
unbounded (1/r) density in the refill. -/
theorem crossBuffer_exact (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (p : Measure (X×Y)) [IsFiniteMeasure p]
    (hx : p.fst ≤ μ) (hy : p.snd ≤ ν) :
    let r := 1-p univ
    let a := μ-p.fst
    let b := ν-p.snd
    a univ = r ∧ b univ = r ∧
      a.prod ν ≤ μ.prod ν ∧ μ.prod b ≤ μ.prod ν ∧
      (a.prod ν) univ = r ∧ (μ.prod b) univ = r ∧
      (crossBuffer μ ν p).fst = μ ∧ (crossBuffer μ ν p).snd = ν ∧
      (∀ M : ℝ≥0∞, p ≤ M • μ.prod ν →
        crossBuffer μ ν p ≤ (M+2) • μ.prod ν) := by
  intro r a b
  have ha : a ≤ μ := Measure.sub_le
  have hb : b ≤ ν := Measure.sub_le
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le _ ha
  let _ : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  have hA : a univ = r := by
    change (μ-p.fst) univ = 1-p univ
    rw [Measure.sub_apply MeasurableSet.univ hx,measure_univ,Measure.fst_univ]
  have hB : b univ = r := by
    change (ν-p.snd) univ = 1-p univ
    rw [Measure.sub_apply MeasurableSet.univ hy,measure_univ,Measure.snd_univ]
  have hC : r ≤ 1 := tsub_le_self
  have hF : 1+r ≠ ∞ := ENNReal.add_ne_top.2 ⟨by simp,ne_top_of_le_ne_top (by simp) hC⟩
  have hN : 1+r ≠ 0 := by simp
  have hinv : (1+r)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have hX : p.fst+a = μ := add_comm _ _ |>.trans (Measure.sub_add_cancel_of_le hx)
  have hY : p.snd+b = ν := add_comm _ _ |>.trans (Measure.sub_add_cancel_of_le hy)
  have hPriX : (a.prod ν) univ = r := by
    rw [← univ_prod_univ,Measure.prod_prod,hA,measure_univ,mul_one]
  have hPriY : (μ.prod b) univ = r := by
    rw [← univ_prod_univ,Measure.prod_prod,hB,measure_univ,one_mul]
  have hProdX : a.prod ν ≤ μ.prod ν := Measure.prod_mono ha le_rfl
  have hProdY : μ.prod b ≤ μ.prod ν := Measure.prod_mono le_rfl hb
  refine ⟨hA,hB,hProdX,hProdY,hPriX,hPriY,?_,?_,?_⟩
  · change (((1+r)⁻¹ • (p+a.prod ν+μ.prod b))).map Prod.fst = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_add _ _ measurable_fst,
      Measure.map_add _ _ measurable_fst,Measure.map_fst_prod,Measure.map_fst_prod,
      measure_univ,one_smul,hB]
    change (1+r)⁻¹ • (p.fst+a+r • μ) = _
    have hμ : (1+r) • μ = μ+r • μ := by rw [add_smul,one_smul]
    rw [hX,← hμ,smul_smul,ENNReal.inv_mul_cancel hN hF,one_smul]
  · change (((1+r)⁻¹ • (p+a.prod ν+μ.prod b))).map Prod.snd = _
    rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_add _ _ measurable_snd,
      Measure.map_add _ _ measurable_snd,Measure.map_snd_prod,Measure.map_snd_prod,
      measure_univ (μ:=μ),one_smul,hA]
    change (1+r)⁻¹ • (p.snd+r • ν+b) = _
    have hν : (1+r) • ν = ν+r • ν := by rw [add_smul,one_smul]
    rw [add_right_comm,hY,← hν,smul_smul,ENNReal.inv_mul_cancel hN hF,one_smul]
  · intro M hM A
    change ((1+r)⁻¹ • (p+a.prod ν+μ.prod b)) A ≤ _
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ 1*(p+a.prod ν+μ.prod b) A := mul_le_mul' hinv le_rfl
      _ ≤ (M • μ.prod ν + μ.prod ν + μ.prod ν) A := by
        rw [one_mul]
        exact (add_le_add (add_le_add hM hProdX) hProdY) A
      _ = _ := by
        have ee : M • μ.prod ν + μ.prod ν + μ.prod ν = (M+2) • μ.prod ν := calc
          _ = M • μ.prod ν + ((1:ℝ≥0∞) • μ.prod ν + (1:ℝ≥0∞) • μ.prod ν) := by simp [add_assoc]
          _ = _ := by rw [← add_smul,← add_smul,one_add_one_eq_two]
        rw [ee]

theorem sublaw_cost_uniform_bound {Z : Type*} [MeasurableSpace Z]
    (ρ p : Measure Z) (hp : p ≤ ρ) (c : Z → ℝ≥0∞) (T : ℝ≥0∞) :
    (∫⁻ z, c z ∂p) ≤ T*p univ + (∫⁻ z, {z | T < c z}.indicator c z ∂ρ) := by
  calc
    _ ≤ (∫⁻ z, T+{u | T < c u}.indicator c z ∂p) := by
      apply lintegral_mono
      intro z
      change c z ≤ T + {u | T < c u}.indicator c z
      by_cases h : T < c z
      · rw [indicator_of_mem (show z ∈ {u | T < c u} from h)]
        exact le_add_self
      · rw [indicator_of_notMem (show z ∉ {u | T < c u} from h),add_zero]
        exact le_of_not_gt h
    _ = T*p univ + (∫⁻ z, {z | T < c z}.indicator c z ∂p) := by
      rw [lintegral_add_left measurable_const,lintegral_const]
    _ ≤ _ := add_le_add le_rfl (lintegral_mono' hp le_rfl)

#print axioms crossBuffer_exact
#print axioms sublaw_cost_uniform_bound


theorem cost_tail_tendsto_zero {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    (c : Z → ℝ≥0∞) (hc : Measurable c) (hfin : (∫⁻ z,c z ∂ρ) ≠ ∞)
    (hcFin : ∀ᵐ z ∂ρ, c z ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ z, {u | (n:ℝ≥0∞)<c u}.indicator c z ∂ρ)
      atTop (𝓝 0) := by
  rw [← show (∫⁻ _ : Z, 0 ∂ρ) = 0 from lintegral_zero]
  apply tendsto_lintegral_filter_of_dominated_convergence c
  · exact Eventually.of_forall (fun _ => hc.indicator (measurableSet_lt measurable_const hc))
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => indicator_le_self' (fun _ _ => bot_le) _))
  · exact hfin
  · filter_upwards [hcFin] with z hz
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hz
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with i hi
    have he : z ∉ {u | (i:ℝ≥0∞)<c u} := not_lt_of_ge (hn.le.trans (by exact_mod_cast hi))
    exact (indicator_of_notMem he _).symm

theorem sublaw_cost_uniform_small {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) (c : Z → ℝ≥0∞) (hc : Measurable c)
    (hfin : (∫⁻ z,c z ∂ρ) ≠ ∞) (hcFin : ∀ᵐ z ∂ρ, c z ≠ ∞)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hεf : ε ≠ ∞) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ p : Measure Z, p ≤ ρ → p univ ≤ δ → (∫⁻ z,c z ∂p) < ε := by
  obtain ⟨n,ht⟩ := eventually_atTop.1
    ((cost_tail_tendsto_zero ρ c hc hfin hcFin).eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
  let T : ℝ≥0∞ := n
  let δ : ℝ≥0∞ := (ε/2)/(T+1)
  have hT : T+1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,by simp⟩
  have hT0 : T+1 ≠ 0 := by simp
  have hδ : 0 < δ := by
    change 0 < (ε/2)/(T+1)
    rw [div_eq_mul_inv]
    exact ENNReal.mul_pos (ENNReal.half_pos hε.ne').ne' (by simp [hT])
  refine ⟨δ,hδ,fun p hp hδp => ?_⟩
  have hmul : (T+1)*δ = ε/2 := by
    change _ * ((ε/2)/(T+1)) = _
    rw [mul_comm,div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hT0 hT,mul_one]
  have hB : T*p univ ≤ ε/2 := (mul_le_mul' le_self_add hδp).trans_eq hmul
  have eh := ht n le_rfl
  calc
    _ ≤ T*p univ + (∫⁻ z, {z | T < c z}.indicator c z ∂ρ) :=
      sublaw_cost_uniform_bound ρ p hp c T
    _ ≤ ε/2 + (∫⁻ z, {z | T < c z}.indicator c z ∂ρ) := add_le_add hB le_rfl
    _ < ε/2 + ε/2 := ENNReal.add_lt_add_left
      (ne_top_of_le_ne_top hεf ENNReal.half_le_self) eh
    _ = _ := ENNReal.add_halves _

theorem crossBuffer_cost_bound (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (p : Measure (X×Y)) (c : X×Y → ℝ≥0∞) :
    (∫⁻ z, c z ∂crossBuffer μ ν p) ≤
      (∫⁻ z,c z ∂p) + (∫⁻ z,c z ∂(μ-p.fst).prod ν) + (∫⁻ z,c z ∂μ.prod (ν-p.snd)) := by
  rw [crossBuffer,lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,lintegral_add_measure]
  have hinv : (1+(1-p univ))⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  simpa only [one_mul] using mul_le_mul' hinv
    (le_rfl : (∫⁻ z, c z ∂p) + (∫⁻ z, c z ∂(μ-p.fst).prod ν) + (∫⁻ z, c z ∂μ.prod (ν-p.snd)) ≤ _)

#print axioms cost_tail_tendsto_zero
#print axioms sublaw_cost_uniform_small
#print axioms crossBuffer_cost_bound


theorem bounded_density_coupling_approximates_ac
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Measure (X×Y)) [IsFiniteMeasure p]
    (hx : p.fst = μ) (hy : p.snd = ν) (hp : p ≪ μ.prod ν)
    (c : X×Y → ℝ≥0∞) (hc : Measurable c) (hfin : (∫⁻ z,c z ∂μ.prod ν) ≠ ∞)
    (hcFin : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hεf : ε ≠ ∞) :
    ∃ q : Measure (X×Y), q.fst = μ ∧ q.snd = ν ∧
      (∃ M : ℝ≥0∞, M ≠ ∞ ∧ q ≤ M • μ.prod ν) ∧
      (∫⁻ z,c z ∂q) ≤ (∫⁻ z,c z ∂p)+ε := by
  let P := μ.prod ν
  have hprior : p univ = 1 := by
    rw [← Measure.fst_univ,hx,measure_univ]
  obtain ⟨δ,hδ,hCut⟩ := sublaw_cost_uniform_small P c hc hfin hcFin (ε/2)
    (ENNReal.half_pos hε.ne') (ne_top_of_le_ne_top hεf ENNReal.half_le_self)
  let s (n : ℕ) := p ⊓ (n:ℝ≥0∞) • P
  have hu : (⨆ n, s n univ) = 1 := le_antisymm
    (iSup_le fun n => (inf_le_left : s n ≤ p) univ |>.trans_eq hprior)
    (hprior ▸ (InvariantsUniversality.Transport.SharpRepair.fixed_reference_ac_overlap_sup P p).1 hp)
  have hm : Monotone (fun n => s n univ) := by
    intro n m h
    apply inf_le_inf_left p _ univ
    intro A
    simp only [Measure.smul_apply,smul_eq_mul]
    apply mul_le_mul' _ le_rfl
    exact_mod_cast h
  have hcSub := ENNReal.continuous_sub_left (show (1:ℝ≥0∞) ≠ ∞ by simp)
  have hlim := (hcSub.tendsto (1:ℝ≥0∞)).comp (hu ▸ tendsto_atTop_iSup hm)
  have hzero : Tendsto (fun n => 1-s n univ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,tsub_self] using hlim
  have hδe := hzero.eventually (gt_mem_nhds hδ)
  obtain ⟨n,hn⟩ := hδe.exists
  have hsn : s n ≤ p := inf_le_left
  have hsX : (s n).fst ≤ μ := (Measure.map_mono hsn measurable_fst).trans_eq hx
  have hsY : (s n).snd ≤ ν := (Measure.map_mono hsn measurable_snd).trans_eq hy
  let _ : IsFiniteMeasure (s n) := isFiniteMeasure_of_le p hsn
  obtain ⟨_,_,hPX,hPY,hmX,hmY,qX,qY,hBound⟩ := crossBuffer_exact μ ν (s n) hsX hsY
  let q := crossBuffer μ ν (s n)
  refine ⟨q,qX,qY,⟨(n:ℝ≥0∞)+2,ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,by simp⟩,
    hBound _ inf_le_right⟩,?_⟩
  have hCost1 := hCut _ hPX (hmX ▸ hn.le)
  have hCost2 := hCut _ hPY (hmY ▸ hn.le)
  exact (crossBuffer_cost_bound μ ν (s n) c).trans (by
    have hOld := lintegral_mono' hsn (f:=c) le_rfl
    calc
      _ ≤ (∫⁻ z,c z ∂p)+ε/2+ε/2 := add_le_add (add_le_add hOld hCost1.le) hCost2.le
      _ = _ := by rw [add_assoc,ENNReal.add_halves])

#print axioms bounded_density_coupling_approximates_ac

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

namespace InvariantsUniversality.Transport.EntropyEnvelope

/-- The standard (ulog u+1-u) form of relative entropy. On
probabilities its affine correction integrates to zero. -/
noncomputable def probabilityRelativeEntropy {Z : Type*} [MeasurableSpace Z]
    (p P : Measure Z) : ℝ≥0∞ :=
  if p ≪ P then
    ∫⁻ z, ENNReal.ofReal
      ((p.rnDeriv P z).toReal * Real.log (p.rnDeriv P z).toReal+1-(p.rnDeriv P z).toReal) ∂P
  else ∞

theorem entropy_log_term_nonneg (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ u * Real.log u + 1 - u := by
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  · have h₀ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at h₀
    linarith

theorem bounded_density_relative_entropy_finite {Z : Type*} [MeasurableSpace Z]
    (p P : Measure Z) [IsFiniteMeasure p] [IsFiniteMeasure P]
    (M : ℝ≥0∞) (hM : M ≠ ∞) (hP : p ≤ M • P) :
    probabilityRelativeEntropy p P ≠ ∞ := by
  have hp : p ≪ P :=
    (Measure.absolutelyContinuous_of_le hP).trans Measure.smul_absolutelyContinuous
  have hrD : ∀ᵐ z ∂P, p.rnDeriv P z ≤ M := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv' hp hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    simpa only [Measure.smul_apply,smul_eq_mul] using hP s
  unfold probabilityRelativeEntropy
  rw [ite_eq_left hp]
  apply ne_top_of_le_ne_top (b:=ENNReal.ofReal (M.toReal^2+1) * P univ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hrD] with z hz
  let u := (p.rnDeriv P z).toReal
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hm : u ≤ M.toReal := ENNReal.toReal_mono hM hz
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_self hu) hu
  have h2 : u*u ≤ M.toReal * M.toReal := mul_le_mul hm hm hu ENNReal.toReal_nonneg
  nlinarith

theorem relative_entropy_ne_top_implies_ac {Z : Type*} [MeasurableSpace Z]
    (p P : Measure Z) (h : probabilityRelativeEntropy p P ≠ ∞) : p ≪ P := by
  by_contra! hn
  exact h (by simp [probabilityRelativeEntropy,hn])

#print axioms entropy_log_term_nonneg
#print axioms bounded_density_relative_entropy_finite
#print axioms relative_entropy_ne_top_implies_ac

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev EntropyCouplings (μ : Measure X) (ν : Measure Y) :=
  {p : Measure (X×Y) // p.fst = μ ∧ p.snd = ν}

noncomputable def acTransportValue (μ : Measure X) (ν : Measure Y)
    (c : X×Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ p : {q : EntropyCouplings μ ν // q.val ≪ μ.prod ν}, ∫⁻ z,c z ∂p.val.val

noncomputable def entropicTransportValue (μ : Measure X) (ν : Measure Y)
    (c : X×Y → ℝ≥0∞) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ p : EntropyCouplings μ ν, (∫⁻ z,c z ∂p.val)+ε*probabilityRelativeEntropy p.val (μ.prod ν)

theorem acTransportValue_le_product (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : X×Y → ℝ≥0∞) :
    acTransportValue μ ν c ≤ ∫⁻ z,c z ∂μ.prod ν :=
  iInf_le (fun p : {q : EntropyCouplings μ ν // q.val ≪ μ.prod ν} => ∫⁻ z,c z ∂p.val.val)
    ⟨⟨μ.prod ν,Measure.fst_prod,Measure.snd_prod⟩,Measure.AbsolutelyContinuous.rfl⟩

theorem acTransportValue_le_regularized (μ : Measure X) (ν : Measure Y)
    (c : X×Y → ℝ≥0∞) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    acTransportValue μ ν c ≤ entropicTransportValue μ ν c ε := by
  apply le_iInf
  intro p
  by_cases hp : probabilityRelativeEntropy p.val (μ.prod ν) = ∞
  · rw [hp,ENNReal.mul_top he,add_top]
    exact le_top
  · have ha := relative_entropy_ne_top_implies_ac p.val (μ.prod ν) hp
    exact (iInf_le (fun q : {q : EntropyCouplings μ ν // q.val ≪ μ.prod ν} => ∫⁻ z,c z ∂q.val.val)
      ⟨p,ha⟩).trans le_self_add

theorem entropicTransportValue_cold_limit_actual
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X×Y → ℝ≥0∞) (hc : Measurable c) (hfin : (∫⁻ z,c z ∂μ.prod ν) ≠ ∞)
    (hcFin : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞) :
    Tendsto (entropicTransportValue μ ν c) (𝓝[>] (0:ℝ≥0∞)) (𝓝 (acTransportValue μ ν c)) := by
  apply tendsto_order.2
  constructor
  · intro a h
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ≥0∞))] with ε hε
    exact h.trans_le (acTransportValue_le_regularized μ ν c (ne_of_gt hε))
  · intro b hb
    obtain ⟨v,hv,hvb⟩ := exists_between hb
    have hVfin : v ≠ ∞ := ne_top_of_lt hvb
    obtain ⟨p,hp⟩ := iInf_lt_iff.mp hv
    let q := p.val.val
    have hqm : q univ = 1 := by
      rw [← Measure.fst_univ,p.val.property.1,measure_univ]
    let _ : IsFiniteMeasure q := ⟨hqm.trans_lt (by simp)⟩
    let a := ∫⁻ z,c z ∂q
    have ha : a < v := hp
    have hae : 0 < v-a := tsub_pos_of_lt ha
    have hae' : v-a ≠ ∞ := ne_top_of_le_ne_top hVfin tsub_le_self
    obtain ⟨r,hx,hy,⟨M,hM,hDen⟩,hC⟩ :=
      bounded_density_coupling_approximates_ac μ ν q p.val.property.1 p.val.property.2 p.property
        c hc hfin hcFin (v-a) hae hae'
    have hRm : r univ = 1 := by rw [← Measure.fst_univ,hx,measure_univ]
    let _ : IsFiniteMeasure r := ⟨hRm.trans_lt (by simp)⟩
    let t : EntropyCouplings μ ν := ⟨r,hx,hy⟩
    have hF := bounded_density_relative_entropy_finite r (μ.prod ν) M hM hDen
    have hCr : (∫⁻ z,c z ∂r) < b := by
      have hEq : a+(v-a)=v := add_comm _ _ |>.trans (tsub_add_cancel_of_le ha.le)
      exact (hC.trans_eq hEq).trans_lt hvb
    let g (ε : ℝ≥0∞) := (∫⁻ z,c z ∂r)+ε*probabilityRelativeEntropy r (μ.prod ν)
    have hG : Tendsto g (𝓝[>] (0:ℝ≥0∞)) (𝓝 (∫⁻ z,c z ∂r)) := by
      have hZ : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] (0:ℝ≥0∞)) (𝓝 0) :=
        nhdsWithin_le_nhds
      have hK := ENNReal.Tendsto.mul_const hZ (Or.inr hF)
      have hT := (tendsto_const_nhds (x:=∫⁻ z,c z ∂r)).add hK
      simpa only [g,zero_mul,add_zero] using hT
    filter_upwards [hG.eventually (gt_mem_nhds hCr)] with ε hε
    exact (iInf_le (fun p : EntropyCouplings μ ν =>
      (∫⁻ z,c z ∂p.val)+ε*probabilityRelativeEntropy p.val (μ.prod ν)) t).trans_lt hε

#print axioms acTransportValue_le_product
#print axioms acTransportValue_le_regularized
#print axioms entropicTransportValue_cold_limit_actual

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem acTransportValue_truncations
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X×Y → ℝ≥0∞) (hc : Measurable c) (hfin : (∫⁻ z,c z ∂μ.prod ν) ≠ ∞)
    (hcFin : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞) :
    acTransportValue μ ν c = ⨆ n : ℕ, acTransportValue μ ν (fun z => min (c z) n) := by
  let P := μ.prod ν
  let C (n : ℕ) (z : X×Y) := min (c z) n
  let L := ⨆ n, acTransportValue μ ν (C n)
  have hLC : L ≤ ∫⁻ z,c z ∂P := iSup_le fun n =>
    (acTransportValue_le_product μ ν (C n)).trans (lintegral_mono (fun _ => min_le_left _ _))
  have hLf : L ≠ ∞ := ne_top_of_le_ne_top hfin hLC
  change acTransportValue μ ν c = L
  apply le_antisymm
  rotate_left
  · apply iSup_le
    intro n
    unfold acTransportValue
    exact iInf_mono fun _ => lintegral_mono (fun _ => min_le_left _ _)
  by_contra! hBad
  obtain ⟨B,hLB,hBL⟩ := exists_between hBad
  have hBf : B ≠ ∞ := ne_top_of_lt hBL
  let ε := B-L
  have hε : 0 < ε := tsub_pos_of_lt hLB
  have hεf : ε ≠ ∞ := ne_top_of_le_ne_top hBf tsub_le_self
  let e := ε/2/2
  have he : 0 < e := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  have hef : e ≠ ∞ :=
    ne_top_of_le_ne_top hεf (ENNReal.half_le_self.trans ENNReal.half_le_self)
  obtain ⟨δ,hδ,hTail⟩ := sublaw_cost_uniform_small P c hc hfin hcFin e he hef
  let d := min δ 1
  have hd : 0 < d := lt_min hδ (by simp)
  have hdf : d ≠ ∞ := ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞) ≠ ∞) (min_le_right _ _)
  have hm : (L+ε/2)/d ≠ ∞ := ENNReal.div_ne_top
    (ENNReal.add_ne_top.2 ⟨hLf,ne_top_of_le_ne_top hεf ENNReal.half_le_self⟩) hd.ne'
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hm
  have hN : L+ε/2 < (n:ℝ≥0∞)*d :=
    (ENNReal.div_lt_iff (Or.inl hd.ne') (Or.inl hdf)).mp hn
  have hNear : acTransportValue μ ν (C n) < L+e :=
    (le_iSup (fun k => acTransportValue μ ν (C k)) n).trans_lt
      (ENNReal.lt_add_right hLf he.ne')
  obtain ⟨p,hp⟩ := iInf_lt_iff.mp hNear
  let q := p.val.val
  have qX : q.fst = μ := p.val.property.1
  have qY : q.snd = ν := p.val.property.2
  have qM : q univ = 1 := by rw [← Measure.fst_univ,qX,measure_univ]
  let _ : IsFiniteMeasure q := ⟨qM.trans_lt (by simp)⟩
  have hnfin : (∫⁻ z,C n z ∂P) ≠ ∞ := ne_top_of_le_ne_top hfin
    (lintegral_mono (fun _ => min_le_left _ _))
  have hnc (z : X×Y) : C n z ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _)
  obtain ⟨q',qX',qY',⟨M,hMf,hDen⟩,hC⟩ :=
    bounded_density_coupling_approximates_ac μ ν q qX qY p.property
      (C n) (hc.min measurable_const) hnfin (Eventually.of_forall hnc) e he hef
  have qM' : q' univ = 1 := by rw [← Measure.fst_univ,qX',measure_univ]
  let _ : IsFiniteMeasure q' := ⟨qM'.trans_lt (by simp)⟩
  have hcutCost : (∫⁻ z,C n z ∂q') ≤ L+ε/2 := hC.trans (by
    have hp' : (∫⁻ z,C n z ∂q) ≤ L+e := hp.le
    exact (add_le_add hp' le_rfl).trans_eq (by rw [add_assoc,ENNReal.add_halves]))
  let A : Set (X×Y) := {z | c z ≤ (n:ℝ≥0∞)}
  have hA : MeasurableSet A := measurableSet_le hc measurable_const
  let p₀ := q'.restrict A
  have pX : p₀.fst ≤ μ := (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq qX'
  have pY : p₀.snd ≤ ν := (Measure.map_mono Measure.restrict_le_self measurable_snd).trans_eq qY'
  have hpCost : (∫⁻ z,c z ∂p₀) ≤ ∫⁻ z,C n z ∂q' := by
    rw [← lintegral_indicator hA]
    apply lintegral_mono
    intro z
    by_cases hz : z∈A
    · rw [indicator_of_mem hz]
      exact (min_eq_left hz).ge
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hr : 1-p₀ univ = q' Aᶜ := by
    change 1-q'.restrict A univ = _
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) (qM'.symm.trans
      ((measure_add_measure_compl hA).symm.trans (add_comm _ _)))
  have hrCost : (n:ℝ≥0∞)*q' Aᶜ ≤ ∫⁻ z,C n z ∂q' := by
    rw [← lintegral_indicator_const hA.compl]
    apply lintegral_mono
    intro z
    by_cases hz : z∈Aᶜ
    · rw [indicator_of_mem hz]
      have hh : ¬ c z ≤ (n:ℝ≥0∞) := hz
      exact (min_eq_right (le_of_lt (lt_of_not_ge hh))).ge
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hDr : q' Aᶜ ≤ d := by
    by_contra! hz
    have hg : (n:ℝ≥0∞)*d ≤ (n:ℝ≥0∞)*q' Aᶜ := mul_le_mul' le_rfl hz.le
    exact hN.not_ge (hg.trans (hrCost.trans hcutCost))
  have hR : 1-p₀ univ ≤ δ := hr ▸ hDr.trans (min_le_left _ _)
  obtain ⟨_,_,hAX,hAY,hMX,hMY,hX,hY,hBound⟩ := crossBuffer_exact μ ν p₀ pX pY
  let R := crossBuffer μ ν p₀
  have hDen' : R ≤ (M+2) • P := hBound M (Measure.restrict_le_self.trans hDen)
  have hAC : R ≪ P := (Measure.absolutelyContinuous_of_le hDen').trans Measure.smul_absolutelyContinuous
  have hCostR : (∫⁻ z,c z ∂R) ≤ L+ε := by
    have h1 := hTail _ hAX (hMX ▸ hR)
    have h2 := hTail _ hAY (hMY ▸ hR)
    have h3 := crossBuffer_cost_bound μ ν p₀ c
    exact h3.trans ((add_le_add (add_le_add (hpCost.trans hcutCost) h1.le) h2.le).trans_eq (by
      rw [add_assoc (L+ε/2),ENNReal.add_halves,add_assoc,ENNReal.add_halves]))
  have hEq : L+ε = B := add_comm _ _ |>.trans (tsub_add_cancel_of_le hLB.le)
  exact hBL.not_ge ((iInf_le (fun p : {q : EntropyCouplings μ ν // q.val ≪ μ.prod ν} =>
    ∫⁻ z,c z ∂p.val.val) ⟨⟨R,hX,hY⟩,hAC⟩).trans (hCostR.trans_eq hEq))

#print axioms acTransportValue_truncations

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory BigOperators Classical

namespace InvariantsUniversality.Transport.EntropyEnvelope

noncomputable def finiteCellAverage {Z I : Type*} [MeasurableSpace Z]
    (P : Measure Z) (f : Z → I) (u : Z → ℝ) (i : I) : ℝ :=
  ∫ z, u z ∂ProbabilityTheory.cond P (f ⁻¹' {i})

theorem finiteCellAverage_bound {Z I : Type*} [MeasurableSpace Z] (P : Measure Z)
    (f : Z → I) (u : Z → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ W) (i : I) :
    0 ≤ finiteCellAverage P f u i ∧ finiteCellAverage P f u i ≤ W := by
  let Q := ProbabilityTheory.cond P (f ⁻¹' {i})
  have hQ : Q univ ≤ 1 := by
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ:=Q) with h|h <;> simp [h]
  constructor
  · exact integral_nonneg fun z => (hu z).1
  · change (∫ z,u z ∂Q) ≤ W
    calc
      _ ≤ ∫ z, W ∂Q := integral_mono_of_nonneg
        (Eventually.of_forall (fun z => (hu z).1)) (integrable_const W)
        (Eventually.of_forall (fun z => (hu z).2))
      _ = Q.real univ * W := by rw [integral_const,smul_eq_mul]
      _ ≤ 1 * W := mul_le_mul_of_nonneg_right (by
        rw [Measure.real_def,← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top hQ) hW
      _ = _ := one_mul _

theorem finiteCellAverage_fiber_integral {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I]
    [MeasurableSingletonClass I] (P : Measure Z) [IsFiniteMeasure P]
    (f : Z → I) (mf : Measurable f) (u : Z → ℝ) (i : I) :
    (∫ z in f ⁻¹' {i}, finiteCellAverage P f u (f z) ∂P) =
      ∫ z in f ⁻¹' {i},u z ∂P := by
  let B := f ⁻¹' {i}
  have mB : MeasurableSet B := mf (measurableSet_singleton i)
  let t := finiteCellAverage P f u i
  have he := setIntegral_congr_fun (μ:=P) mB (f:=fun z => finiteCellAverage P f u (f z))
    (g:=fun _ => t) (fun z hz => by
      change f z = i at hz
      change finiteCellAverage P f u (f z) = t
      rw [hz])
  rw [he,integral_const,Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
  change (P B).toReal*t = _
  by_cases h0 : P B = 0
  · rw [h0,ENNReal.toReal_zero,zero_mul,setIntegral_measure_zero _ h0]
  · have hpos : (P B).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0,measure_ne_top _ _⟩
    have I : t = (P B).toReal⁻¹ * (∫ z in B,u z ∂P) := by
      simp only [t,finiteCellAverage,ProbabilityTheory.cond,integral_smul_measure,
        ENNReal.toReal_inv,smul_eq_mul,B]
    change (P B).toReal*t = ∫ z in B,u z ∂P
    rw [I,← mul_assoc,mul_inv_cancel₀ hpos,one_mul]

theorem finiteCellAverage_eq_condExp {Z I : Type*} [mZ : MeasurableSpace Z] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (P : Measure Z) [IsFiniteMeasure P] (f : Z → I) (mf : Measurable f)
    (u : Z → ℝ) (mU : Measurable u) (W : ℝ) (hW : 0 ≤ W)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ W) :
    (fun z => finiteCellAverage P f u (f z)) =ᵐ[P] P[u | MeasurableSpace.comap f ‹_›] := by
  let g : Z → ℝ := fun z => finiteCellAverage P f u (f z)
  have mm : MeasurableSpace.comap f ‹MeasurableSpace I› ≤ mZ := mf.comap_le
  have mf' : @Measurable Z I (MeasurableSpace.comap f ‹MeasurableSpace I›) _ f := by
    intro B hB
    exact ⟨B,hB,rfl⟩
  have mG : Measurable[MeasurableSpace.comap f ‹MeasurableSpace I›] g := (measurable_of_countable (finiteCellAverage P f u)).comp mf'
  have hUi : Integrable u P := Integrable.of_bound mU.aestronglyMeasurable W
    (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hu z).1]; exact (hu z).2))
  have hGi : Integrable g P := Integrable.of_bound
    ((show @Measurable Z ℝ mZ _ g from mG.mono mm le_rfl).aestronglyMeasurable) W (Eventually.of_forall (fun z => by
      have h := finiteCellAverage_bound P f u W hW hu (f z)
      change ‖finiteCellAverage P f u (f z)‖ ≤ W
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2))
  apply ae_eq_condExp_of_forall_setIntegral_eq mm hUi (fun _ _ _ => hGi.integrableOn) _
    mG.aestronglyMeasurable
  intro s hs _
  obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let V := (Set.toFinite D).toFinset
  have hV : f ⁻¹' D = ⋃ i ∈ V, f ⁻¹' {i} := by
    ext z
    simp [V]
  have hp : Set.Pairwise (V : Set I) (fun i j => Disjoint (f ⁻¹' {i}) (f ⁻¹' {j})) := by
    intro i _ j _ hij
    apply Set.disjoint_left.2
    intro z hz hu
    exact hij ((show f z=i from hz).symm.trans (show f z=j from hu))
  rw [hV,integral_biUnion_finset V (fun _ _ => mf (measurableSet_singleton _)) hp
    (fun _ _ => hGi.integrableOn),integral_biUnion_finset V (fun _ _ => mf (measurableSet_singleton _))
    hp (fun _ _ => hUi.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => finiteCellAverage_fiber_integral P f mf u i

#print axioms finiteCellAverage_bound
#print axioms finiteCellAverage_fiber_integral
#print axioms finiteCellAverage_eq_condExp

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def prefixGrid (i : X → ℕ → Bool) (j : Y → ℕ → Bool) (n : ℕ)
    (z : X×Y) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun k => i z.1 k.val,fun k => j z.2 k.val)

theorem measurable_prefixGrid {i : X → ℕ → Bool} {j : Y → ℕ → Bool} (mi : Measurable i)
    (mj : Measurable j) (n : ℕ) : Measurable (prefixGrid i j n) :=
  (Measurable.of_eval (fun k : Fin n => (measurable_pi_apply k.val).comp
    (mi.comp measurable_fst))).prodMk
    (Measurable.of_eval (fun k : Fin n => (measurable_pi_apply k.val).comp (mj.comp measurable_snd)))

def prefixGridFiltration {i : X → ℕ → Bool} {j : Y → ℕ → Bool} (mi : Measurable i)
    (mj : Measurable j) : Filtration ℕ (inferInstance : MeasurableSpace (X×Y)) where
  seq n := MeasurableSpace.comap (prefixGrid i j n) inferInstance
  mono' := by
    intro m n h
    let f (z : (Fin n→Bool) × (Fin n→Bool)) : (Fin m→Bool) × (Fin m→Bool) :=
      (fun k => z.1 (Fin.castLE h k),fun k => z.2 (Fin.castLE h k))
    have hf : Measurable f := measurable_of_countable _
    have e : prefixGrid i j m = f ∘ prefixGrid i j n := rfl
    change MeasurableSpace.comap (prefixGrid i j m) inferInstance ≤
      MeasurableSpace.comap (prefixGrid i j n) inferInstance
    rw [e,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  le' n := (measurable_prefixGrid mi mj n).comap_le

theorem prefixGridFiltration_generates {i : X → ℕ → Bool} {j : Y → ℕ → Bool}
    (mi : Measurable i) (mj : Measurable j)
    (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j) :
    (⨆ n, prefixGridFiltration mi mj n) = (inferInstance : MeasurableSpace (X×Y)) := by
  let F := prefixGridFiltration mi mj
  apply le_antisymm (iSup_le F.le)
  refine (hi.prodMap hj).comap_eq.ge.trans ?_
  have mn (n : ℕ) : @Measurable (X×Y) ((Fin n→Bool)×(Fin n→Bool))
      (⨆ k, F k) _ (prefixGrid i j n) := Measurable.of_comap_le (le_iSup F n)
  have hm1 (k : ℕ) : @Measurable (X×Y) Bool (⨆ n,F n) _ (fun z => i z.1 k) :=
    ((measurable_pi_apply (⟨k,Nat.lt_succ_self k⟩ : Fin (k+1))).comp measurable_fst).comp (mn (k+1))
  have hm2 (k : ℕ) : @Measurable (X×Y) Bool (⨆ n,F n) _ (fun z => j z.2 k) :=
    ((measurable_pi_apply (⟨k,Nat.lt_succ_self k⟩ : Fin (k+1))).comp measurable_snd).comp (mn (k+1))
  let _ : MeasurableSpace (X×Y) := ⨆ n,F n
  have b1 : Measurable (fun z : X×Y => i z.1) := Measurable.of_eval hm1
  have b2 : Measurable (fun z : X×Y => j z.2) := Measurable.of_eval hm2
  exact (b1.prodMk b2).comap_le

theorem convergent_actual_product_finite_averages {i : X → ℕ → Bool} {j : Y → ℕ → Bool}
    (mi : Measurable i) (mj : Measurable j) (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (P : Measure (X×Y)) [IsFiniteMeasure P] (u : X×Y → ℝ) (mU : Measurable u)
    (W : ℝ) (hW : 0 ≤ W) (hu : ∀ z, 0 ≤ u z ∧ u z ≤ W) :
    ∀ᵐ z ∂P, Tendsto (fun n => finiteCellAverage P (prefixGrid i j n) u (prefixGrid i j n z))
      atTop (𝓝 (u z)) := by
  let F := prefixGridFiltration mi mj
  have hUi : Integrable u P := Integrable.of_bound mU.aestronglyMeasurable W
    (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hu z).1]; exact (hu z).2))
  have hm : StronglyMeasurable[⨆ n, F n] u :=
    (prefixGridFiltration_generates mi mj hi hj).symm ▸ mU.stronglyMeasurable
  have hC := hUi.tendsto_ae_condExp (ℱ:=F) hm
  have e (n : ℕ) : ∀ᵐ z ∂P,
      finiteCellAverage P (prefixGrid i j n) u (prefixGrid i j n z) = P[u | F n] z :=
    finiteCellAverage_eq_condExp P (prefixGrid i j n) (measurable_prefixGrid mi mj n) u mU W hW hu
  filter_upwards [hC,ae_all_iff.2 e] with z hz hEq
  rwa [show (fun n => finiteCellAverage P (prefixGrid i j n) u (prefixGrid i j n z)) =
    (fun n => P[u | F n] z) from funext hEq]

#print axioms prefixGridFiltration_generates
#print axioms convergent_actual_product_finite_averages

end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory BigOperators Classical

namespace InvariantsUniversality.Transport.EntropyEnvelope
open InvariantsUniversality.Transport.FiniteObservable

theorem conditional_rectangle_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set X) (B : Set Y) :
    (ProbabilityTheory.cond μ A).prod (ProbabilityTheory.cond ν B) =
      ProbabilityTheory.cond (μ.prod ν) (A ×ˢ B) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_restrict,
    Measure.prod_prod,ENNReal.mul_inv (Or.inr (measure_ne_top ν B))
      (Or.inl (measure_ne_top μ A))]

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J]

theorem measured_grid_array_exact (a : X → I) (b : Y → J)
    (ma : Measurable a) (mb : Measurable b)
    (q : Measure (X×Y)) :
    (∀ i, (∑ j, q (fiber a i ×ˢ fiber b j)) = q.fst (fiber a i)) ∧
    (∀ j, (∑ i, q (fiber a i ×ˢ fiber b j)) = q.snd (fiber b j)) := by
  constructor
  · intro i
    have hD : Pairwise (fun j k => Disjoint (fiber a i ×ˢ fiber b j) (fiber a i ×ˢ fiber b k)) := by
      intro j k hjk
      exact Set.disjoint_left.2 fun z hz hw => hjk ((show b z.2=j from hz.2).symm.trans
        (show b z.2=k from hw.2))
    have hM : q (⋃ j : J, fiber a i ×ˢ fiber b j) = ∑' j : J, q (fiber a i ×ˢ fiber b j) :=
      measure_iUnion hD (fun j => (measurableSet_fiber ma i).prod (measurableSet_fiber mb j))
    rw [tsum_fintype] at hM
    rw [← hM,Measure.fst_apply (measurableSet_fiber ma i)]
    congr 1
    ext z
    simp [fiber]
  · intro j
    have hD : Pairwise (fun i k => Disjoint (fiber a i ×ˢ fiber b j) (fiber a k ×ˢ fiber b j)) := by
      intro i k hik
      exact Set.disjoint_left.2 fun z hz hw => hik ((show a z.1=i from hz.1).symm.trans
        (show a z.1=k from hw.1))
    have hM : q (⋃ i : I, fiber a i ×ˢ fiber b j) = ∑' i : I, q (fiber a i ×ˢ fiber b j) :=
      measure_iUnion hD (fun i => (measurableSet_fiber ma i).prod (measurableSet_fiber mb j))
    rw [tsum_fintype] at hM
    rw [← hM,Measure.snd_apply (measurableSet_fiber mb j)]
    congr 1
    ext z
    simp [fiber]

theorem finiteGrid_integral_cell_formula (a : X → I) (b : Y → J) (ma : Measurable a) (mb : Measurable b)
    (q : Measure (X×Y)) [IsFiniteMeasure q] (g : I → J → ℝ) :
    (∫ z,g (a z.1) (b z.2) ∂q) =
      ∑ i, ∑ j, (q.real (fiber a i ×ˢ fiber b j))*g i j := by
  let e := Prod.map a b
  let u (t : I×J) := g t.1 t.2
  have hE : Measurable e := ma.prodMap mb
  have hi : Integrable u (q.map e) :=
    Integrable.of_bound (measurable_of_countable u).aestronglyMeasurable (∑ t, ‖u t‖)
      (Eventually.of_forall fun t => Finset.single_le_sum (fun t _ => norm_nonneg (u t)) (Finset.mem_univ t))
  have c1 : (∫ z,u z ∂q.map e) = ∫ z,u (e z) ∂q :=
    integral_map hE.aemeasurable hi.aestronglyMeasurable
  change (∫ z,u (e z) ∂q) = _
  rw [← c1,integral_fintype hi,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((q.map e) { (i,j) }).toReal * u (i,j) = _
  rw [Measure.map_apply hE (measurableSet_singleton _)]
  have he : e ⁻¹' {(i,j)} = fiber a i ×ˢ fiber b j := by
    ext z
    simp [e,fiber,Prod.ext_iff]
  rw [he]
  rfl

theorem finiteGrid_lift_cost_actual (a : X → I) (b : Y → J) (ma : Measurable a) (mb : Measurable b)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q : Measure (X×Y)) [IsFiniteMeasure q] (hqx : q.fst=μ) (hqy : q.snd=ν)
    (u : X×Y → ℝ) (mu : Measurable u) (W : ℝ) (hu : ∀ z, ‖u z‖ ≤ W) :
    ∃ r : Measure (X×Y), r.fst=μ ∧ r.snd=ν ∧ r ≪ μ.prod ν ∧
      (∫ z,u z ∂r) = ∫ z,finiteCellAverage (μ.prod ν) (Prod.map a b) u (a z.1,b z.2) ∂q := by
  let M (i : I) (j : J) := q (fiber a i ×ˢ fiber b j)
  let r := finiteLift a b μ ν M
  obtain ⟨hX,hY⟩ := measured_grid_array_exact a b ma mb q
  obtain ⟨rX,rY,_⟩ := finiteLift_exact ma mb μ ν M (fun i => (hX i).trans (congrArg
    (fun v : Measure X => v (fiber a i)) hqx)) (fun j => (hY j).trans (congrArg
    (fun v : Measure Y => v (fiber b j)) hqy))
  have e (i : I) (j : J) :
      (ProbabilityTheory.cond μ (fiber a i)).prod (ProbabilityTheory.cond ν (fiber b j)) =
        ProbabilityTheory.cond (μ.prod ν) ((Prod.map a b) ⁻¹' {(i,j)}) := by
    have h : (Prod.map a b) ⁻¹' {(i,j)} = fiber a i ×ˢ fiber b j := by
      ext v
      simp [fiber,Prod.ext_iff]
    rw [h]
    exact conditional_rectangle_measure μ ν _ _
  let Q (i : I) (j : J) :=
    M i j • ProbabilityTheory.cond (μ.prod ν) ((Prod.map a b) ⁻¹' {(i,j)})
  have eqR : r = ∑ i, ∑ j, Q i j := by simp only [r,finiteLift,Q,e]
  have ha (i : I) (j : J) : Q i j ≪ μ.prod ν := by
    exact ((Measure.absolutelyContinuous_of_le (Measure.restrict_le_self :
      (μ.prod ν).restrict ((Prod.map a b) ⁻¹' {(i,j)}) ≤ μ.prod ν)).smul_left _).smul_left _
  have hα : r ≪ μ.prod ν := by
    rw [eqR]
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hPS
    have hz (i : I) (j : J) := ha i j hPS
    simp [Measure.finsetSum_apply,hz]
  refine ⟨r,rX,rY,hα,?_⟩
  rw [finiteGrid_integral_cell_formula a b ma mb q
    (fun i j => finiteCellAverage (μ.prod ν) (Prod.map a b) u (i,j))]
  have hi (i : I) (j : J) : Integrable u (Q i j) := by
    let _ : IsFiniteMeasure (Q i j) := Measure.smul_finite _ (measure_ne_top q _)
    exact Integrable.of_bound mu.aestronglyMeasurable W (Eventually.of_forall hu)
  rw [eqR,integral_finsetSum_measure (fun i _ =>
    integrable_finsetSum_measure.2 (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Q i j = _ from rfl,integral_smul_measure,smul_eq_mul]
  rfl

#print axioms conditional_rectangle_measure
#print axioms measured_grid_array_exact
#print axioms finiteGrid_integral_cell_formula
#print axioms finiteGrid_lift_cost_actual

end InvariantsUniversality.Transport.EntropyEnvelope



open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory

open InvariantsUniversality.Transport.FiniteObservable InvariantsUniversality.Transport.Quotas
namespace InvariantsUniversality.Transport.MomentSchedule
section Recode

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]

private theorem map_compactQuotaLaw_measurable
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B}
    (p : CompactQuotaLaw μ ν) {f : A → X} {g : B → Y} (hf : Measurable f) (hg : Measurable g) :
    ∃ q : CompactQuotaLaw (μ.map f) (ν.map g), q.measure = p.measure.map (Prod.map f g) := by
  refine ⟨⟨p.val.map (Prod.map f g),?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change (p.measure.map (Prod.map f g)).map Prod.fst = (μ : Measure A).map f
    rw [Measure.map_map measurable_fst (hf.prodMap hg)]
    change p.measure.map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst, compactQuotaLaw_map_fst]
  · apply Subtype.ext
    change (p.measure.map (Prod.map f g)).map Prod.snd = (ν : Measure B).map g
    rw [Measure.map_map measurable_snd (hf.prodMap hg)]
    change p.measure.map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd, compactQuotaLaw_map_snd]

private theorem probabilityMeasure_map_leftInverse
    (p : ProbabilityMeasure A) {f : A → X} {r : X → A}
    (hf : Measurable f) (hr : Measurable r) (h : Function.LeftInverse r f) :
    (p.map f).map r = p := by
  apply Subtype.ext
  change ((p : Measure A).map f).map r = (p : Measure A)
  rw [Measure.map_map hr hf, h.id, Measure.map_id]

end Recode


section CompactPresentation

noncomputable local instance : MetricSpace (ℕ → Bool) :=
  TopologicalSpace.metrizableSpaceMetric _

private def sparseCantorCode (i : Option ℕ) : ℕ → Bool :=
  fun n => decide (i = some n)

private theorem sparseCantorCode_injective : Function.Injective sparseCantorCode := by
  intro a b h
  have H (n : ℕ) : a = some n ↔ b = some n := by
    have hn := congrFun h n
    change decide (a = some n) = decide (b = some n) at hn
    simpa using hn
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n =>
      have HH : (none : Option ℕ) = some n := (H n).mpr rfl
      simp at HH
  | some n => exact ((H n).mp rfl).symm

private theorem isClosed_range_sparseCantorCode : IsClosed (range sparseCantorCode) := by
  let T (i j : ℕ) : Set (ℕ → Bool) :=
    ((fun x : ℕ → Bool => x i) ⁻¹' {false}) ∪ ((fun x : ℕ → Bool => x j) ⁻¹' {false})
  have hT (i j : ℕ) : IsClosed (T i j) :=
    (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply j))
  have heq : range sparseCantorCode = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), T i j := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hh => ?_
      by_cases hi : a = some i
      · have hj : a ≠ some j := fun h => hh (Option.some.inj (hi.symm.trans h))
        exact Or.inr (by simp [sparseCantorCode,hj])
      · exact Or.inl (by simp [sparseCantorCode,hi])
    · intro hx
      by_cases hn : ∃ n, x n = true
      · obtain ⟨n,hn⟩ := hn
        refine ⟨some n,funext fun i => ?_⟩
        by_cases hi : n = i
        · subst i
          simp [sparseCantorCode,hn]
        · have hh := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx n) i) hi
          have hfalse : x i = false := by simpa [T,hn] using hh
          simp [sparseCantorCode,hi,hfalse]
      · refine ⟨none,funext fun i => ?_⟩
        have hfalse : x i = false := Bool.eq_false_of_not_eq_true (fun h => hn ⟨i,h⟩)
        simp [sparseCantorCode,hfalse]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hT i j

/-- Any standard Borel space, including finite and countably infinite spaces,
is Borel isomorphic to an actual closed subspace of Cantor space. -/
theorem exists_closed_cantor_measurable_presentation
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    ∃ K : Set (ℕ → Bool), IsClosed K ∧ Nonempty (A ≃ᵐ ↥K) := by
  by_cases hc : Countable A
  · cases finite_or_infinite A with
    | inl hfin =>
      obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
      let f : Fin n → ℕ → Bool := fun i => sparseCantorCode (some i.val)
      have hf : Function.Injective f := fun a b h =>
        Fin.ext (Option.some.inj (sparseCantorCode_injective h))
      exact ⟨range f,(finite_range f).isClosed,⟨PolishSpace.Equiv.measurableEquiv
        (e.trans (Equiv.ofInjective f hf))⟩⟩
    | inr hinf =>
      obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (A ≃ Option ℕ))
      let : StandardBorelSpace ↥(range sparseCantorCode) :=
        isClosed_range_sparseCantorCode.measurableSet.standardBorel
      exact ⟨range sparseCantorCode,isClosed_range_sparseCantorCode,
        ⟨PolishSpace.Equiv.measurableEquiv (e.trans
          (Equiv.ofInjective sparseCantorCode sparseCantorCode_injective))⟩⟩
  · exact ⟨univ,isClosed_univ,⟨(PolishSpace.measurableEquivNatBoolOfNotCountable hc).trans
       (MeasurableEquiv.Set.univ (ℕ → Bool)).symm⟩⟩
end CompactPresentation
end InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.MomentSchedule
namespace InvariantsUniversality.Transport.Capacity
section CompactLayer

variable {X Y R : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [Fintype R]

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
private theorem layerScore_weak_capacity (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : Set ((X × Y) × R)) (hE : ∀ j, MeasurableSet (priceLayer E j)) (p : CompactQuotaLaw μ ν) :
    (∑ j, p.measure.real (priceLayer E j)) ≤ marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E := by
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hc⟩ := (marginalCoverCapacity_attained (μ : Measure X) (ν : Measure Y) E).1
  rw [← hc]
  have hfI : Integrable f (μ : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable (Fintype.card R)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb z).1]; exact (hfb z).2)
  have hgI : Integrable g (ν : Measure Y) :=
    Integrable.of_bound hg.aestronglyMeasurable (Fintype.card R)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb z).1]; exact (hgb z).2)
  exact closedLevel_weak_dual _ _ _ (compactQuotaLaw_map_fst p) (compactQuotaLaw_map_snd p) _
    hE hfI hgI hfg


variable [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]

/-- Exact bounded-Borel finite-level marginal dual: primal supremum of
actual coupling values equals the attained bounded pointwise real cover. -/
theorem bounded_borel_finite_level_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : Set ((X × Y) × R)) (hE : MeasurableSet E) :
    IsLUB (range (fun p : CompactQuotaLaw μ ν => ∑ j, p.measure.real (priceLayer E j)))
      (marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E) ∧
    IsLeast (marginalCoverCosts (μ : Measure X) (ν : Measure Y) (Fintype.card R) (priceLayerScore E))
      (marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E) := by
  let C (F : Set ((X × Y) × R)) := marginalCoverCapacity (μ : Measure X) (ν : Measure Y) F
  have hA := analytic_capacity_inner_compact C (marginalCoverCapacity_mono _ _)
    (marginalCoverCapacity_iUnion _ _) (fun K hK hKc =>
      marginalCoverCapacity_iInter_compact μ ν K hK (fun n => (hKc n).isClosed)) hE.analyticSet
  refine ⟨⟨?_,?_⟩,marginalCoverCapacity_attained _ _ E⟩
  · rintro _ ⟨p,rfl⟩
    exact layerScore_weak_capacity μ ν E (fun _ => measurable_id.prodMk measurable_const hE) p
  · intro b hb
    apply hA.2
    rintro _ ⟨K,hK,hKc,rfl⟩
    obtain ⟨p,hp⟩ := marginalCoverCapacity_closed_attained μ ν K hKc.isClosed
    exact hp.trans_le ((Finset.sum_le_sum fun j _ => measureReal_mono (preimage_mono hK)).trans
      (hb (mem_range_self p)))

end CompactLayer


section RealMarginal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pointwise Borel integrable marginal majorants of a real cost. -/
@[expose] def realMarginalMajorantCosts (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {v | ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
    Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
    (∀ x y, c (x,y) ≤ f x + g y) ∧
    (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = v}

/-- Pointwise Borel integrable marginal minorants of a real cost. -/
@[expose] def realMarginalMinorantCosts (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {v | ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
    Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
    (∀ x y, f x + g y ≤ c (x,y)) ∧
    (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = v}

private theorem realMarginalMajorant_weak
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {c : X × Y → ℝ}
    (p : CompactQuotaLaw μ ν) (hc : Integrable c p.measure) {v : ℝ}
    (hv : v ∈ realMarginalMajorantCosts μ ν c) : (∫ z, c z ∂p.measure) ≤ v := by
  obtain ⟨f,g,_,_,hf,hg,hcov,rfl⟩ := hv
  have hx := compactQuotaLaw_map_fst p
  have hy := compactQuotaLaw_map_snd p
  have hF : Integrable f (p.measure.map Prod.fst) := hx ▸ hf
  have hG : Integrable g (p.measure.map Prod.snd) := hy ▸ hg
  have hFp := hF.comp_measurable measurable_fst
  have hGp := hG.comp_measurable measurable_snd
  calc
    _ ≤ ∫ z, f z.1 + g z.2 ∂p.measure := integral_mono hc (hFp.add hGp) fun z => hcov z.1 z.2
    _ = _ := by
      have hsum : (∫ z, f z.1 + g z.2 ∂p.measure) =
          (∫ z, f z.1 ∂p.measure) + (∫ z, g z.2 ∂p.measure) := by
        simpa only [Function.comp_apply] using integral_add hFp hGp
      rw [hsum]
      change (∫ z, f (Prod.fst z) ∂p.measure) + (∫ z, g (Prod.snd z) ∂p.measure) = _
      rw [← integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,hx,hy]

private theorem majorant_neg_eq_minorant_image (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) :
    realMarginalMinorantCosts μ ν c = (fun v : ℝ => -v) ''
      realMarginalMajorantCosts μ ν (fun z => -c z) := by
  ext v
  constructor
  · rintro ⟨f,g,hf,hg,hfI,hgI,hcov,rfl⟩
    refine ⟨_,⟨-f,-g,hf.neg,hg.neg,hfI.neg,hgI.neg,?_,rfl⟩,?_⟩
    · intro x y
      exact (neg_le_neg (hcov x y)).trans_eq (neg_add _ _)
    · simp only [Pi.neg_apply,integral_neg,← neg_add,neg_neg]
  · rintro ⟨_,⟨f,g,hf,hg,hfI,hgI,hcov,rfl⟩,rfl⟩
    refine ⟨-f,-g,hf.neg,hg.neg,hfI.neg,hgI.neg,?_,?_⟩
    · intro x y
      have H := neg_le_neg (hcov x y)
      simpa only [Pi.neg_apply,neg_add,neg_neg] using H
    · simp only [Pi.neg_apply,integral_neg,neg_add]

variable [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y]

noncomputable local instance {N : ℕ} : MetricSpace (Fin N) :=
  TopologicalSpace.metrizableSpaceMetric _

private theorem compact_bounded_borel_near_majorant
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (v : ℝ) (hv : ∀ p : CompactQuotaLaw μ ν, (∫ z, c z ∂p.measure) ≤ v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ realMarginalMajorantCosts μ ν c, r ≤ v + ε := by
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  let n : ℕ := k+1
  let t : ℝ := n
  have htp : 0 < t := by positivity
  have hsmall : t⁻¹ < ε := by simpa only [t,n,Nat.cast_add,Nat.cast_one,one_div] using hk
  let N : ℕ := ⌈2 * t * M⌉₊
  let E : Set ((X × Y) × Fin N) := {z | (((z.2.val+1 : ℕ) : ℝ)) ≤ t * (c z.1 + M)}
  have hE : MeasurableSet E := measurableSet_le
    ((measurable_of_countable (fun j : Fin N => (((j.val+1 : ℕ) : ℝ)))).comp measurable_snd)
    (measurable_const.mul ((hc.comp measurable_fst).add measurable_const))
  have hscore (z : X × Y) :
      priceLayerScore E z.1 z.2 ≤ t * (c z+M) ∧ t*(c z+M) ≤ priceLayerScore E z.1 z.2 + 1 := by
    let a := t * (c z + M)
    let m : ℕ := ⌊a⌋₊
    have ha : 0 ≤ a := mul_nonneg htp.le (by linarith [(abs_le.mp (hb z)).1])
    have hm : m ≤ N := Nat.cast_le.mp ((Nat.floor_le ha).trans
      ((mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hb z)).2] : c z + M ≤ 2*M) htp.le).trans
        (by simpa only [N,mul_comm (2:ℝ) t,mul_assoc] using Nat.le_ceil (2*t*M))))
    have hs (j : Fin N) : (z.1,z.2) ∈ priceLayer E j ↔ j.val < m := by
      change ((j.val+1 : ℕ) : ℝ) ≤ a ↔ j.val < ⌊a⌋₊
      rw [← Nat.le_floor_iff ha,Nat.succ_le_iff]
    have he : priceLayerScore E z.1 z.2 = (m : ℝ) := by
      simp only [priceLayerScore,hs]
      rw [Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hm]
    rw [he]
    exact ⟨Nat.floor_le ha,(Nat.lt_floor_add_one a).le⟩
  have hmE (j : Fin N) : MeasurableSet (priceLayer E j) := measurable_id.prodMk measurable_const hE
  obtain ⟨hpr,hdu⟩ := bounded_borel_finite_level_marginal_dual μ ν E hE
  let V := marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E
  have hV : V ≤ t*(v+M) := by
    apply hpr.2
    rintro _ ⟨p,rfl⟩
    let q : Fin N → X × Y → ℝ := fun j => (priceLayer E j).indicator (fun _ => 1)
    have hq (j : Fin N) : Integrable (q j) p.measure := (integrable_const 1).indicator (hmE j)
    have hcI : Integrable c p.measure :=
      Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun z =>
        by simpa only [Real.norm_eq_abs] using hb z)
    have hX := integral_mono (integrable_finsetSum _ (fun j _ => hq j))
      ((hcI.add (integrable_const M)).const_mul t) (fun z => (hscore z).1)
    have heq : (∫ z, ∑ j, q j z ∂p.measure) = ∑ j, p.measure.real (priceLayer E j) := by
      rw [integral_finsetSum _ (fun j _ => hq j)]
      exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hmE j)
    rw [heq,integral_const_mul] at hX
    simp only [Pi.add_apply] at hX
    rw [integral_add hcI (integrable_const M),integral_const,probReal_univ,one_smul] at hX
    have h := hv p
    have h' : (∫ z, c z ∂p.measure) + M ≤ v + M := by linarith
    exact hX.trans (mul_le_mul_of_nonneg_left h' htp.le)
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hcst⟩ := hdu.1
  have hfi : Integrable f (μ : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable (Fintype.card (Fin N))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb x).1]; exact (hfb x).2)
  have hgi : Integrable g (ν : Measure Y) :=
    Integrable.of_bound hg.aestronglyMeasurable (Fintype.card (Fin N))
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb y).1]; exact (hgb y).2)
  let F (x : X) := t⁻¹ * f x + (t⁻¹-M)
  let G (y : Y) := t⁻¹ * g y
  have hcov (x : X) (y : Y) : c (x,y) ≤ F x + G y := by
    have h1 : priceLayerScore E x y + 1 ≤ f x + g y + 1 := by linarith [hfg x y]
    have H := mul_le_mul_of_nonneg_left ((hscore (x,y)).2.trans h1) (inv_nonneg.mpr htp.le)
    rw [inv_mul_cancel_left₀ htp.ne',mul_add,mul_add,mul_one] at H
    dsimp only [F,G]
    linarith
  refine ⟨_,⟨F,G,(measurable_const.mul hf).add measurable_const,measurable_const.mul hg,
    (hfi.const_mul _).add (integrable_const _),hgi.const_mul _,hcov,rfl⟩,?_⟩
  dsimp only [F,G]
  rw [integral_add (hfi.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have H := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr htp.le)
  rw [inv_mul_cancel_left₀ htp.ne'] at H
  change (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = V at hcst
  rw [← hcst,mul_add] at H
  linarith

/-- Exact bounded-Borel upper marginal dual on compact probability couplings,
for all real bounded Borel costs, not just finite-labelled scores. -/
theorem compact_bounded_borel_marginal_majorant_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsLUB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsGLB (realMarginalMajorantCosts μ ν c) v := by
  let S : Set ℝ := range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure
  have hS : S.Nonempty := range_nonempty _
  have hB : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨p,rfl⟩
    have H : |∫ z, c z ∂p.measure| ≤ M := by
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := p.measure) (f := c)
          (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z))
    exact (abs_le.mp H).2
  have hV := isLUB_csSup hS hB
  refine ⟨sSup S,hV,?_,?_⟩
  · intro r hr
    apply hV.2
    rintro _ ⟨p,rfl⟩
    exact realMarginalMajorant_weak p
      (Integrable.of_bound hc.aestronglyMeasurable M
        (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)) hr
  · intro r hr
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q,hq,hqr⟩ := compact_bounded_borel_near_majorant μ ν c hc M hb _
      (fun p => hV.1 (mem_range_self p)) ε hε
    exact (hr hq).trans hqr

/-- Exact bounded-Borel marginal minorant dual for the unconstrained
minimization over the actual prescribed compact probability couplings. -/
theorem compact_bounded_borel_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsGLB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsLUB (realMarginalMinorantCosts μ ν c) v := by
  obtain ⟨v,hv,hd⟩ := compact_bounded_borel_marginal_majorant_dual μ ν (fun z => -c z)
    hc.neg M (fun z => by simpa only [abs_neg] using hb z)
  refine ⟨-v,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    have H := hv.1 (mem_range_self p)
    rw [integral_neg] at H
    linarith
  · intro b hb'
    have H : v ≤ -b := hv.2 (by
      rintro _ ⟨p,rfl⟩
      change (∫ z, -c z ∂p.measure) ≤ -b
      rw [integral_neg]
      exact neg_le_neg (hb' (mem_range_self p)))
    linarith
  · rw [majorant_neg_eq_minorant_image]
    rintro _ ⟨r,hr,rfl⟩
    exact neg_le_neg (hd.1 hr)
  · intro b hb'
    have H : -b ≤ v := hd.2 (fun r hr => by
      have hh := hb' ((majorant_neg_eq_minorant_image μ ν c).symm ▸ mem_image_of_mem (fun z : ℝ => -z) hr)
      linarith)
    linarith

end RealMarginal

section StandardBorelMarginals

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]

private theorem real_cost_range_eq_of_equivalences
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (e : A ≃ᵐ X) (f : B ≃ᵐ Y) (c : A × B → ℝ) (hc : Measurable c) :
    (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) =
      (range fun p : CompactQuotaLaw (μ.map e) (ν.map f) =>
        ∫ z, (c ∘ Prod.map e.symm f.symm) z ∂p.measure) := by
  let w := c ∘ Prod.map e.symm f.symm
  have hw : Measurable w := hc.comp (e.symm.measurable.prodMap f.symm.measurable)
  ext v
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := map_compactQuotaLaw_measurable p e.measurable f.measurable
    refine ⟨q,?_⟩
    change (∫ z, w z ∂q.measure) = _
    rw [hq,integral_map (e.measurable.prodMap f.measurable).aemeasurable hw.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change c (e.symm (e z.1),f.symm (f z.2)) = c z
      rw [e.symm_apply_apply,f.symm_apply_apply]
  · rintro ⟨q,rfl⟩
    obtain ⟨p,hp⟩ := map_compactQuotaLaw_measurable q e.symm.measurable f.symm.measurable
    let p' : CompactQuotaLaw μ ν :=
      ⟨p.val,p.property.1.trans (probabilityMeasure_map_leftInverse μ e.measurable
        e.symm.measurable e.left_inv),p.property.2.trans (probabilityMeasure_map_leftInverse ν f.measurable
        f.symm.measurable f.left_inv)⟩
    refine ⟨p',?_⟩
    change (∫ z, c z ∂p.measure) = _
    rw [hp,integral_map (e.symm.measurable.prodMap f.symm.measurable).aemeasurable hc.aestronglyMeasurable]
    rfl

private theorem realMinorantCosts_eq_of_equivalences
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (e : A ≃ᵐ X) (f : B ≃ᵐ Y) (c : A × B → ℝ) :
    realMarginalMinorantCosts μ ν c =
      realMarginalMinorantCosts (μ.map e) (ν.map f) (c ∘ Prod.map e.symm f.symm) := by
  ext v
  constructor
  · rintro ⟨u,w,hu,hw,huI,hwI,hcov,rfl⟩
    have hU : Integrable (u ∘ e.symm) (μ.map e : Measure X) := by
      change Integrable (u ∘ e.symm) ((μ : Measure A).map e)
      apply (integrable_map_equiv e (u ∘ e.symm)).mpr
      have H : (u ∘ e.symm) ∘ e = u := funext fun x => by simp
      rwa [H]
    have hW : Integrable (w ∘ f.symm) (ν.map f : Measure Y) := by
      change Integrable (w ∘ f.symm) ((ν : Measure B).map f)
      apply (integrable_map_equiv f (w ∘ f.symm)).mpr
      have H : (w ∘ f.symm) ∘ f = w := funext fun y => by simp
      rwa [H]
    refine ⟨u ∘ e.symm,w ∘ f.symm,hu.comp e.symm.measurable,hw.comp f.symm.measurable,hU,hW,
      (fun x y => hcov (e.symm x) (f.symm y)),?_⟩
    change (∫ x, (u ∘ e.symm) x ∂(μ : Measure A).map e) +
      (∫ y, (w ∘ f.symm) y ∂(ν : Measure B).map f) = _
    rw [integral_map_equiv e,integral_map_equiv f]
    simp only [Function.comp_apply,e.symm_apply_apply,f.symm_apply_apply]
  · rintro ⟨u,w,hu,hw,huI,hwI,hcov,rfl⟩
    have hU : Integrable (u ∘ e) (μ : Measure A) := (integrable_map_equiv e u).mp huI
    have hW : Integrable (w ∘ f) (ν : Measure B) := (integrable_map_equiv f w).mp hwI
    refine ⟨u ∘ e,w ∘ f,hu.comp e.measurable,hw.comp f.measurable,hU,hW,?_,?_⟩
    · intro x y
      have H := hcov (e x) (f y)
      change u (e x) + w (f y) ≤ c (e.symm (e x),f.symm (f y)) at H
      simpa only [Function.comp_apply,e.symm_apply_apply,f.symm_apply_apply] using H
    · exact congrArg₂ (·+·) (integral_map_equiv e u).symm (integral_map_equiv f w).symm

variable [StandardBorelSpace A] [StandardBorelSpace B]

noncomputable local instance : MetricSpace (ℕ → Bool) :=
  TopologicalSpace.metrizableSpaceMetric _

/-- Bounded-Borel two-marginal minimization duality on arbitrary standard
Borel spaces, with all physical point pairs in the minorant constraint. -/
theorem bounded_borel_marginal_dual
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) (c : A × B → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsGLB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsLUB (realMarginalMinorantCosts μ ν c) v := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_closed_cantor_measurable_presentation A
  obtain ⟨L,hL,⟨f⟩⟩ := exists_closed_cantor_measurable_presentation B
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL.isCompact
  rw [real_cost_range_eq_of_equivalences μ ν e f c hc,realMinorantCosts_eq_of_equivalences μ ν e f c]
  exact compact_bounded_borel_marginal_dual (μ.map e) (ν.map f) (c ∘ Prod.map e.symm f.symm)
    (hc.comp (e.symm.measurable.prodMap f.symm.measurable)) M (fun z => hb (Prod.map e.symm f.symm z))

end StandardBorelMarginals
end InvariantsUniversality.Transport.Capacity
#print axioms InvariantsUniversality.Transport.Capacity.bounded_borel_marginal_dual

open InvariantsUniversality.Transport.Capacity InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

theorem bounded_essential_transport_near_minorant
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (u : X×Y → ℝ)
    (mu : Measurable u) (W : ℝ) (hW : 0 ≤ W) (hu : ∀ z, 0 ≤ u z ∧ u z ≤ W)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
      Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
      (∀ᵐ z ∂(μ : Measure X).prod (ν : Measure Y), f z.1 + g z.2 ≤ u z) ∧
      (acTransportValue (μ : Measure X) (ν : Measure Y) (fun z => ENNReal.ofReal (u z))).toReal <
        (∫ x, f x ∂(μ : Measure X))+(∫ y, g y ∂(ν : Measure Y))+ε := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_closed_cantor_measurable_presentation X
  obtain ⟨L,hL,⟨f⟩⟩ := exists_closed_cantor_measurable_presentation Y
  let i : X → ℕ → Bool := Subtype.val ∘ e
  let j : Y → ℕ → Bool := Subtype.val ∘ f
  have miE : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe hK.measurableSet).comp e.measurableEmbedding
  have mjE : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe hL.measurableSet).comp f.measurableEmbedding
  let P := (μ : Measure X).prod (ν : Measure Y)
  let a (n : ℕ) (z : X×Y) := finiteCellAverage P (prefixGrid i j n) u (prefixGrid i j n z)
  have haM (n : ℕ) : Measurable (a n) := by
    change Measurable (finiteCellAverage P (prefixGrid i j n) u ∘ prefixGrid i j n)
    exact (measurable_of_countable _).comp (measurable_prefixGrid miE.measurable mjE.measurable n)
  have ha (n : ℕ) (z : X×Y) : 0 ≤ a n z ∧ a n z ≤ W :=
    finiteCellAverage_bound P (prefixGrid i j n) u W hW hu _
  let b (n : ℕ) (z : X×Y) := ENNReal.ofReal (a n z)
  have hbM (n : ℕ) : Measurable (b n) := (haM n).ennreal_ofReal
  let v (z : X×Y) : ℝ≥0∞ := limsup (fun n => b n z) atTop
  have vE (z : X×Y) : v z = ⨅ n : ℕ, ⨆ k : ℕ, b (k+n) z :=
    limsup_eq_iInf_iSup_of_nat'
  have mv : Measurable v := by
    rw [show v = (fun z => ⨅ n : ℕ, ⨆ k : ℕ, b (k+n) z) from funext vE]
    exact .iInf fun n => .iSup fun k => hbM (k+n)
  have vb (z : X×Y) : v z ≤ ENNReal.ofReal W := by
    rw [vE]
    exact (iInf_le _ 0).trans (iSup_le fun k => ENNReal.ofReal_le_ofReal (ha _ z).2)
  have vfin (z : X×Y) : v z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (vb z)
  have vu : ∀ᵐ z ∂P, v z = ENNReal.ofReal (u z) := by
    filter_upwards [convergent_actual_product_finite_averages miE.measurable mjE.measurable miE mjE P u mu W hW hu] with z hz
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).limsup_eq
  let l := acTransportValue (μ : Measure X) (ν : Measure Y) (fun z => ENNReal.ofReal (u z))
  have lfin : l ≠ ∞ := by
    apply ne_top_of_le_ne_top (b:=ENNReal.ofReal W)
    · exact ENNReal.ofReal_ne_top
    · calc
        l ≤ ∫⁻ z, ENNReal.ofReal (u z) ∂P := acTransportValue_le_product _ _ _
        _ ≤ ∫⁻ _ : X×Y, ENNReal.ofReal W ∂P := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hu z).2
        _ = _ := by simp [P]
  have hv (q : CompactQuotaLaw μ ν) : l.toReal ≤ ∫ z, (v z).toReal ∂q.measure := by
    let r := q.measure
    have hX : r.fst = (μ : Measure X) := compactQuotaLaw_map_fst q
    have hY : r.snd = (ν : Measure Y) := compactQuotaLaw_map_snd q
    have hMass : IsProbabilityMeasure r := q.1.2
    have haLower (n : ℕ) : l ≤ ∫⁻ z,b n z ∂r := by
      let ax (x : X) (k : Fin n) := i x k.val
      let ay (y : Y) (k : Fin n) := j y k.val
      have max' : Measurable ax := Measurable.of_eval fun k => (measurable_pi_apply k.val).comp miE.measurable
      have may' : Measurable ay := Measurable.of_eval fun k => (measurable_pi_apply k.val).comp mjE.measurable
      obtain ⟨r',hrX,hrY,hrac,hInt⟩ := finiteGrid_lift_cost_actual ax ay max' may'
        (μ : Measure X) (ν : Measure Y) r hX hY u mu W
        (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hu z).1]; exact (hu z).2)
      let q' : {p : EntropyCouplings (μ : Measure X) (ν : Measure Y) // p.val ≪ P} :=
        ⟨⟨r',hrX,hrY⟩,hrac⟩
      have ih : l ≤ ∫⁻ z,ENNReal.ofReal (u z) ∂r' :=
        iInf_le (fun p : {p : EntropyCouplings (μ : Measure X) (ν : Measure Y) // p.val ≪ P} =>
          ∫⁻ z, ENNReal.ofReal (u z) ∂p.val.val) q'
      have hm' : IsProbabilityMeasure (r'.map Prod.fst) := by
        change IsProbabilityMeasure r'.fst
        rw [hrX]
        infer_instance
      have hr' : IsProbabilityMeasure r' := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
      have ui : Integrable u r' := Integrable.of_bound mu.aestronglyMeasurable W
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hu z).1]; exact (hu z).2)
      have ai : Integrable (a n) r := Integrable.of_bound (haM n).aestronglyMeasurable W
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (ha n z).1]; exact (ha n z).2)
      have h1 : ENNReal.ofReal (∫ z,u z ∂r') = ∫⁻ z,ENNReal.ofReal (u z) ∂r' :=
        ofReal_integral_eq_lintegral_ofReal ui (Eventually.of_forall fun z => (hu z).1)
      have h2 : ENNReal.ofReal (∫ z,a n z ∂r) = ∫⁻ z,b n z ∂r :=
        ofReal_integral_eq_lintegral_ofReal ai (Eventually.of_forall fun z => (ha n z).1)
      exact ih.trans_eq (by rw [← h1,← h2]; exact congrArg ENNReal.ofReal hInt)
    have hrev := limsup_lintegral_le (μ:=r) (fun _ => ENNReal.ofReal W) hbM
      (fun n => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (ha n z).2)
      (by simp)
    have hinf : l ≤ ∫⁻ z, v z ∂r := by
      apply le_trans ?_ hrev
      rw [limsup_eq_iInf_iSup_of_nat']
      exact le_iInf fun n => (haLower (0+n)).trans (le_iSup (fun k => ∫⁻ z,b (k+n) z ∂r) 0)
    have hInt : (∫ z,(v z).toReal ∂r) = (∫⁻ z,v z ∂r).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => ENNReal.toReal_nonneg)
        mv.ennreal_toReal.aestronglyMeasurable]
      simp_rw [ENNReal.ofReal_toReal (vfin _)]
    rw [hInt]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (b:=ENNReal.ofReal W) ENNReal.ofReal_ne_top (calc
      (∫⁻ z,v z ∂r) ≤ ∫⁻ _ : X×Y,ENNReal.ofReal W ∂r := lintegral_mono vb
      _ = ENNReal.ofReal W := by simp)) hinf
  obtain ⟨V,hV,hD⟩ := bounded_borel_marginal_dual μ ν (fun z => (v z).toReal)
    mv.ennreal_toReal W (fun z => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_ofReal hW]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (vb z))
  have hlV : l.toReal ≤ V := by
    apply hV.2
    intro r hr
    obtain ⟨q,hq⟩ := hr
    exact (hv q).trans_eq hq
  have hNV : ¬ (l.toReal - ε) ∈ upperBounds (realMarginalMinorantCosts μ ν (fun z => (v z).toReal)) :=
    fun h => (not_le_of_gt (by linarith : l.toReal-ε < V)) (hD.2 h)
  have hExist : ∃ R ∈ realMarginalMinorantCosts μ ν (fun z => (v z).toReal), l.toReal-ε < R := by
    by_contra! hno
    exact hNV (fun r hr => hno r hr)
  obtain ⟨R,hR,hRL⟩ := hExist
  obtain ⟨fx,gy,hmf,hmg,hfi,hgi,hfg,hI⟩ := hR
  refine ⟨fx,gy,hmf,hmg,hfi,hgi,?_,by linarith⟩
  filter_upwards [vu] with z hz
  have h := hfg z.1 z.2
  change fx z.1 + gy z.2 ≤ (v (z.1,z.2)).toReal at h
  rwa [show v (z.1,z.2) = ENNReal.ofReal (u z) from hz,ENNReal.toReal_ofReal (hu z).1] at h

#print axioms bounded_essential_transport_near_minorant
end InvariantsUniversality.Transport.EntropyEnvelope
namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem entropy_marginal_sum_integral
    {μ : Measure X} {ν : Measure Y} (q : EntropyCouplings μ ν)
    {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun z : X×Y => f z.1+g z.2) q.val ∧
    (∫ z : X×Y, (f z.1+g z.2) ∂q.val) = (∫ x,f x ∂μ)+(∫ y,g y ∂ν) := by
  have hX : q.val.map Prod.fst = μ := q.2.1
  have hY : q.val.map Prod.snd = ν := q.2.2
  have hfi : Integrable f (q.val.map Prod.fst) := by rwa [hX]
  have hgi : Integrable g (q.val.map Prod.snd) := by rwa [hY]
  have i1 := hfi.comp_measurable measurable_fst
  have i2 := hgi.comp_measurable measurable_snd
  refine ⟨i1.add i2,?_⟩
  change (∫ z, (f ∘ Prod.fst) z+(g ∘ Prod.snd) z ∂q.val) = _
  rw [integral_add i1 i2]
  change (∫ z, f (Prod.fst z) ∂q.val)+(∫ z,g (Prod.snd z) ∂q.val) = _
  rw [← integral_map measurable_fst.aemeasurable hfi.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hgi.aestronglyMeasurable,hX,hY]

theorem marginal_minorant_le_nonnegative_cost
    {μ : Measure X} {ν : Measure Y} (q : EntropyCouplings μ ν)
    {c : X×Y → ℝ≥0∞} {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (hcov : ∀ᵐ z ∂q.val, ENNReal.ofReal (f z.1+g z.2) ≤ c z) :
    ENNReal.ofReal ((∫ x,f x ∂μ)+(∫ y,g y ∂ν)) ≤ ∫⁻ z,c z ∂q.val := by
  obtain ⟨hF,hI⟩ := entropy_marginal_sum_integral q hf hg
  let u (z : X×Y) := max 0 (f z.1+g z.2)
  have iu : Integrable u q.val := by
    apply hF.mono ((continuous_const.max continuous_id).comp_aestronglyMeasurable hF.aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change |max 0 (f z.1+g z.2)| ≤ |f z.1+g z.2|
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
  rw [← hI]
  calc
    _ ≤ ENNReal.ofReal (∫ z,u z ∂q.val) :=
      ENNReal.ofReal_le_ofReal (integral_mono hF iu fun _ => le_max_right _ _)
    _ = ∫⁻ z,ENNReal.ofReal (u z) ∂q.val :=
      ofReal_integral_eq_lintegral_ofReal iu (Eventually.of_forall fun _ => le_max_left _ _)
    _ ≤ _ := lintegral_mono_ae (hcov.mono fun z hz => by
      by_cases hp : 0 ≤ f z.1+g z.2
      · exact (show ENNReal.ofReal (max 0 (f z.1+g z.2)) ≤ c z by rwa [max_eq_right hp])
      · simp [u,max_eq_left (le_of_not_ge hp)])

theorem unbounded_essential_transport_near_minorant [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X×Y → ℝ) (mc : Measurable c)
    (hc : ∀ z, 0 ≤ c z) (ci : Integrable c ((μ : Measure X).prod (ν : Measure Y)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
      Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
      (∀ᵐ z ∂(μ : Measure X).prod (ν : Measure Y), f z.1+g z.2 ≤ c z) ∧
      (acTransportValue (μ : Measure X) (ν : Measure Y) (fun z => ENNReal.ofReal (c z))).toReal <
        (∫ x,f x ∂(μ : Measure X))+(∫ y,g y ∂(ν : Measure Y))+ε := by
  let M := (μ : Measure X)
  let N := (ν : Measure Y)
  let CE (z : X×Y) := ENNReal.ofReal (c z)
  let l := acTransportValue M N CE
  have hPc : ∫⁻ z, CE z ∂M.prod N ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ci (Eventually.of_forall hc)]
    exact ENNReal.ofReal_ne_top
  have hb := acTransportValue_truncations M N CE mc.ennreal_ofReal hPc (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  have hTop : l ≠ ∞ := ne_top_of_le_ne_top hPc (acTransportValue_le_product M N CE)
  let ln (n : ℕ) := acTransportValue M N (fun z => min (CE z) (n : ℝ≥0∞))
  have hln : Monotone ln := by
    intro n m hnm
    exact iInf_mono fun _ => lintegral_mono fun _ => min_le_min_left _ (Nat.cast_le.mpr hnm)
  have ht : Tendsto ln atTop (𝓝 l) := by
    change Tendsto ln atTop (𝓝 (acTransportValue M N CE))
    rw [hb]
    exact tendsto_atTop_iSup hln
  have htR := (ENNReal.continuousAt_toReal hTop).tendsto.comp ht
  have hh : ∀ᶠ n in atTop, l.toReal-ε/2 < (ln n).toReal :=
    htR (Ioi_mem_nhds (show l.toReal-ε/2 < l.toReal by linarith))
  obtain ⟨n,hN⟩ := hh.exists
  let cN (z : X×Y) := min (c z) (n : ℝ)
  have hEq : (fun z => ENNReal.ofReal (cN z)) = fun z => min (CE z) (n : ℝ≥0∞) := by
    funext z
    simp [cN,CE,ENNReal.ofReal_min]
  obtain ⟨f,g,hf,hg,hfI,hgI,hCov,hval⟩ := bounded_essential_transport_near_minorant μ ν cN
    (mc.min measurable_const) n (Nat.cast_nonneg _) (fun z => ⟨le_min (hc z) (Nat.cast_nonneg _),min_le_right _ _⟩)
    (ε/2) (by linarith)
  rw [hEq] at hval
  refine ⟨f,g,hf,hg,hfI,hgI,hCov.mono fun z hz => hz.trans (min_le_left _ _),?_⟩
  change l.toReal < _
  change l.toReal-ε/2 < (ln n).toReal at hN
  change (ln n).toReal < _ at hval
  linarith

private theorem row_integral_dominates_minorant
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SFinite μ]
    {c : X×Y → ℝ} (ci : Integrable c (μ.prod ν)) {f : X → ℝ} {g : Y → ℝ}
    (hg : Integrable g ν) (hn : 0 ≤ ∫ y,g y ∂ν)
    (hcov : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2 ≤ c z) :
    ∀ᵐ x ∂μ, f x ≤ ∫ y,c (x,y) ∂ν := by
  filter_upwards [ci.prod_right_ae,Measure.ae_ae_of_ae_prod hcov] with x hx hxc
  have hM := integral_mono_ae ((integrable_const (f x)).add hg) hx hxc
  change (∫ y,f x+g y ∂ν) ≤ _ at hM
  rw [integral_add (integrable_const (f x)) hg,integral_const] at hM
  simp only [probReal_univ,one_smul] at hM
  linarith

private theorem nonnegative_integral_balanced_minorants
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X×Y → ℝ} (mc : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (ci : Integrable c (μ.prod ν)) {f : X → ℝ} {g : Y → ℝ}
    (mf : Measurable f) (mg : Measurable g) (fi : Integrable f μ) (gi : Integrable g ν)
    (hcov : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2 ≤ c z) :
    ∃ (f' : X → ℝ) (g' : Y → ℝ), Measurable f' ∧ Measurable g' ∧ Integrable f' μ ∧ Integrable g' ν ∧
      (∀ᵐ z ∂μ.prod ν, f' z.1+g' z.2 ≤ c z) ∧
      (∫ x,f x ∂μ)+(∫ y,g y ∂ν) ≤ (∫ x,f' x ∂μ)+(∫ y,g' y ∂ν) ∧
      (∀ᵐ x ∂μ, f' x ≤ ∫ y,c (x,y) ∂ν) ∧
      (∀ᵐ y ∂ν, g' y ≤ ∫ x,c (x,y) ∂μ) := by
  let a := ∫ x,f x ∂μ
  let b := ∫ y,g y ∂ν
  by_cases h : 0 ≤ a+b
  · let t := (b-a)/2
    let u (x : X) := f x+t
    let v (y : Y) := g y-t
    have mU : Measurable u := mf.add measurable_const
    have mV : Measurable v := mg.sub measurable_const
    have iU : Integrable u μ := fi.add (integrable_const _)
    have iV : Integrable v ν := gi.sub (integrable_const _)
    have uI : (∫ x,u x ∂μ) = a+t := by simp [u,a,integral_add fi (integrable_const _)]
    have vI : (∫ y,v y ∂ν) = b-t := by simp [v,b,integral_sub gi (integrable_const _)]
    have hU : 0 ≤ ∫ x,u x ∂μ := by rw [uI]; dsimp [t]; linarith
    have hV : 0 ≤ ∫ y,v y ∂ν := by rw [vI]; dsimp [t]; linarith
    have hCov : ∀ᵐ z ∂μ.prod ν, u z.1+v z.2 ≤ c z :=
      hcov.mono fun z hz => by dsimp [u,v]; linarith
    have hSwap : ∀ᵐ z ∂ν.prod μ, v z.1+u z.2 ≤ c z.swap := by
      have hs : MeasurableSet {z : Y×X | v z.1+u z.2 ≤ c z.swap} :=
        measurableSet_le ((mV.comp measurable_fst).add (mU.comp measurable_snd)) (mc.comp measurable_swap)
      rw [← Measure.prod_swap (μ:=μ) (ν:=ν),ae_map_iff measurable_swap.aemeasurable hs]
      exact hCov.mono fun z hz => by simpa [add_comm] using hz
    refine ⟨u,v,mU,mV,iU,iV,hCov,?_, row_integral_dominates_minorant μ ν ci iV hV hCov,?_⟩
    · rw [uI,vI]; change a+b ≤ (a+t)+(b-t); linarith
    · exact row_integral_dominates_minorant ν μ ci.swap iU hU hSwap
  · refine ⟨fun _ => 0,fun _ => 0,measurable_const,measurable_const,integrable_const _,integrable_const _,
      Eventually.of_forall fun z => by simpa using hc z,?_,
      Eventually.of_forall fun x => integral_nonneg fun y => hc (x,y),
      Eventually.of_forall fun y => integral_nonneg fun x => hc (x,y)⟩
    simpa using (le_of_not_ge h : a+b ≤ 0)

#print axioms entropy_marginal_sum_integral
#print axioms unbounded_essential_transport_near_minorant
#print axioms nonnegative_integral_balanced_minorants
end InvariantsUniversality.Transport.EntropyEnvelope


open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.EntropyEnvelope

abbrev CoverPair (X Y : Type*) := (X → ℝ≥0∞) × (Y → ℝ≥0∞)

def crossedJoin {X Y : Type*} (p q : CoverPair X Y) : CoverPair X Y :=
  (fun x => max (p.1 x) (q.1 x),fun y => min (p.2 y) (q.2 y))

def crossedMeet {X Y : Type*} (p q : CoverPair X Y) : CoverPair X Y :=
  (fun x => min (p.1 x) (q.1 x),fun y => max (p.2 y) (q.2 y))

def crossedRel {X Y : Type*} (p q : CoverPair X Y) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

private theorem crossedJoin_mono {X Y : Type*} {p q : CoverPair X Y}
    (h : crossedRel p q) (r : CoverPair X Y) : crossedRel (crossedJoin p r) (crossedJoin q r) :=
  ⟨fun x => max_le_max (h.1 x) le_rfl,fun y => min_le_min (h.2 y) le_rfl⟩

private theorem crossedJoin_ge {X Y : Type*} (p q : CoverPair X Y) :
    crossedRel p (crossedJoin p q) := ⟨fun _ => le_max_left _ _,fun _ => min_le_left _ _⟩

private theorem crossedJoin_ge_right {X Y : Type*} (p q : CoverPair X Y) :
    crossedRel q (crossedJoin p q) := ⟨fun _ => le_max_right _ _,fun _ => min_le_right _ _⟩

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def essentialCover (μ : Measure X) (ν : Measure Y) (w : X×Y → ℝ≥0∞) (p : CoverPair X Y) : Prop :=
  Measurable p.1 ∧ Measurable p.2 ∧ ∀ᵐ z ∂μ.prod ν, w z ≤ p.1 z.1 + p.2 z.2

noncomputable def crossedCoverCost (μ : Measure X) (ν : Measure Y) (p : CoverPair X Y) : ℝ≥0∞ :=
  (∫⁻ x, p.1 x ∂μ)+(∫⁻ y, p.2 y ∂ν)

private theorem crossedJoin_cover {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {w : X×Y → ℝ≥0∞} {p q : CoverPair X Y} (hp : essentialCover μ ν w p)
    (hq : essentialCover μ ν w q) : essentialCover μ ν w (crossedJoin p q) := by
  refine ⟨hp.1.max hq.1,hp.2.1.min hq.2.1,?_⟩
  filter_upwards [hp.2.2,hq.2.2] with z h1 h2
  rcases le_total (p.2 z.2) (q.2 z.2) with h | h
  · exact h1.trans (by dsimp [crossedJoin]; rw [min_eq_left h]; gcongr; exact le_max_left _ _)
  · exact h2.trans (by dsimp [crossedJoin]; rw [min_eq_right h]; gcongr; exact le_max_right _ _)

private theorem crossedMeet_cover {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {w : X×Y → ℝ≥0∞} {p q : CoverPair X Y} (hp : essentialCover μ ν w p)
    (hq : essentialCover μ ν w q) : essentialCover μ ν w (crossedMeet p q) := by
  refine ⟨hp.1.min hq.1,hp.2.1.max hq.2.1,?_⟩
  filter_upwards [hp.2.2,hq.2.2] with z h1 h2
  rcases le_total (p.1 z.1) (q.1 z.1) with h | h
  · exact h1.trans (by dsimp [crossedMeet]; rw [min_eq_left h]; gcongr; exact le_max_left _ _)
  · exact h2.trans (by dsimp [crossedMeet]; rw [min_eq_right h]; gcongr; exact le_max_right _ _)

private theorem crossedJoinMeet_cost {μ : Measure X} {ν : Measure Y}
    {p q : CoverPair X Y} (mp : Measurable p.1) (np : Measurable p.2)
    (mq : Measurable q.1) (nq : Measurable q.2) :
    crossedCoverCost μ ν (crossedJoin p q) + crossedCoverCost μ ν (crossedMeet p q) =
      crossedCoverCost μ ν p + crossedCoverCost μ ν q := by
  let x := fun k : CoverPair X Y => ∫⁻ z, k.1 z ∂μ
  let y := fun k : CoverPair X Y => ∫⁻ z, k.2 z ∂ν
  have hx : x (crossedJoin p q) + x (crossedMeet p q) = x p + x q := by
    dsimp [x,crossedJoin,crossedMeet]
    rw [← lintegral_add_left (mp.max mq), ← lintegral_add_left mp]
    apply lintegral_congr
    intro z
    rcases le_total (p.1 z) (q.1 z) with h | h
    · rw [max_eq_right h,min_eq_left h,add_comm]
    · rw [max_eq_left h,min_eq_right h]
  have hy : y (crossedJoin p q) + y (crossedMeet p q) = y p + y q := by
    dsimp [y,crossedJoin,crossedMeet]
    rw [← lintegral_add_left (np.min nq), ← lintegral_add_left np]
    apply lintegral_congr
    intro z
    rcases le_total (p.2 z) (q.2 z) with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  change (x _ + y _) + (x _ + y _) = (x p + y p)+(x q + y q)
  rw [add_add_add_comm,hx,hy,add_add_add_comm]

private def finiteTailJoin (p : ℕ → CoverPair X Y) (n : ℕ) : ℕ → CoverPair X Y
  | 0 => p n
  | k+1 => crossedJoin (finiteTailJoin p n k) (p (n+k+1))

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem finiteTailJoin_shifted (p : ℕ → CoverPair X Y) (n k : ℕ) :
    crossedRel (finiteTailJoin p (n+1) k) (finiteTailJoin p n (k+1)) := by
  induction k with
  | zero => exact crossedJoin_ge_right (p n) (p (n+1))
  | succ k ih =>
    simp only [finiteTailJoin]
    rw [show n+1+k+1 = n+(k+1)+1 by omega]
    exact crossedJoin_mono ih _

private theorem integral_cover_pair_limit
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {w : X×Y → ℝ≥0∞}
    (p : ℕ → CoverPair X Y) (q : CoverPair X Y)
    (hP : ∀ n, essentialCover μ ν w (p n)) (mq : Measurable q.1) (nq : Measurable q.2)
    (hX : ∀ x, Tendsto (fun n => (p n).1 x) atTop (𝓝 (q.1 x)))
    (hY : ∀ y, Tendsto (fun n => (p n).2 y) atTop (𝓝 (q.2 y))) :
    essentialCover μ ν w q := by
  refine ⟨mq,nq,?_⟩
  filter_upwards [ae_all_iff.2 (fun n => (hP n).2.2)] with z hz
  exact ge_of_tendsto' ((hX z.1).add (hY z.2)) hz

set_option maxHeartbeats 1000000 in
theorem essential_cover_attains_from_summable_crossed_prices
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (w : X×Y → ℝ≥0∞)
    (b : ℝ≥0∞) (hb : b ≠ ∞)
    (hmin : ∀ p : CoverPair X Y, essentialCover μ ν w p → b ≤ crossedCoverCost μ ν p)
    (p : ℕ → CoverPair X Y) (hp : ∀ n, essentialCover μ ν w (p n))
    (e : ℕ → ℝ≥0∞) (he0 : e 0 ≠ ∞) (he : Antitone e) (heLim : Tendsto e atTop (𝓝 0))
    (hnear : ∀ n, crossedCoverCost μ ν (p n) + e (n+1) ≤ b + e n) :
    ∃ q : CoverPair X Y, essentialCover μ ν w q ∧ crossedCoverCost μ ν q = b := by
  let J := finiteTailJoin p
  let c := crossedCoverCost μ ν
  have hE (n : ℕ) : b+e n ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hb,ne_top_of_le_ne_top he0 (he (Nat.zero_le n))⟩
  have hJ (n k : ℕ) : essentialCover μ ν w (J n k) := by
    induction k with
    | zero => exact hp n
    | succ k ih => exact crossedJoin_cover ih (hp (n+k+1))
  have hM (n k : ℕ) : crossedRel (J n k) (J n (k+1)) := crossedJoin_ge _ _
  have hM1 (n : ℕ) : Monotone (fun k => (J n k).1) :=
    monotone_nat_of_le_succ (fun k => (hM n k).1)
  have hM2 (n : ℕ) : Antitone (fun k => (J n k).2) :=
    antitone_nat_of_succ_le (fun k => (hM n k).2)
  have hB (n k : ℕ) : c (J n k) + e (n+k+1) ≤ b + e n := by
    induction k with
    | zero => exact hnear n
    | succ k ih =>
      let P := J n k
      let Q := p (n+k+1)
      let N := crossedJoin P Q
      let B := crossedMeet P Q
      have hN : c N + c B = c P + c Q :=
        crossedJoinMeet_cost (hJ n k).1 (hJ n k).2.1 (hp (n+k+1)).1 (hp (n+k+1)).2.1
      have bB : b ≤ c B := hmin B (crossedMeet_cover (hJ n k) (hp (n+k+1)))
      apply ENNReal.le_of_add_le_add_right hb
      calc
        (c N + e (n+(k+1)+1)) + b ≤ (c N + c B) + e (n+(k+1)+1) := by
          ac_change c N + (e (n+(k+1)+1) + b) ≤ c N + (e (n+(k+1)+1) + c B)
          exact add_le_add_right (add_le_add_right bB _) _
        _ = c P + (c Q + e (n+k+1+1)) := by rw [hN, add_assoc, ← Nat.add_assoc]
        _ ≤ c P + (b + e (n+k+1)) := add_le_add_right (hnear (n+k+1)) _
        _ = (c P + e (n+k+1)) + b := by ac_rfl
        _ ≤ (b + e n) + b := add_le_add_left ih _
  have hBl (n k : ℕ) : c (J n k) ≤ b + e n := le_self_add.trans (hB n k)
  let R (n : ℕ) : CoverPair X Y := (fun x => ⨆ k, (J n k).1 x,fun y => ⨅ k, (J n k).2 y)
  have hR (n : ℕ) : essentialCover μ ν w (R n) :=
    integral_cover_pair_limit (J n) (R n) (hJ n)
      (.iSup fun k => (hJ n k).1) (.iInf fun k => (hJ n k).2.1)
      (fun x => tendsto_atTop_iSup fun i j hij => hM1 n hij x)
      (fun y => tendsto_atTop_iInf fun i j hij => hM2 n hij y)
  have hRl (n : ℕ) : c (R n) ≤ b+e n := by
    have fin : (∫⁻ y, (J n 0).2 y ∂ν) ≠ ∞ :=
      ne_top_of_le_ne_top (hE n) (le_add_self.trans (hBl n 0))
    change (∫⁻ x, ⨆ k, (J n k).1 x ∂μ) + (∫⁻ y, ⨅ k, (J n k).2 y ∂ν) ≤ _
    rw [lintegral_iSup (fun k => (hJ n k).1) (hM1 n),lintegral_iInf (fun k => (hJ n k).2.1) (hM2 n) fin]
    exact le_of_tendsto ((
      tendsto_atTop_iSup (fun i j hij => lintegral_mono (hM1 n hij))).add
      (tendsto_atTop_iInf (fun i j hij => lintegral_mono (hM2 n hij))))
      (Eventually.of_forall (hBl n))
  have hRS (n : ℕ) : crossedRel (R (n+1)) (R n) := by
    constructor
    · intro x
      exact iSup_le fun k => ((finiteTailJoin_shifted p n k).1 x).trans (le_iSup (fun j => (J n j).1 x) (k+1))
    · intro y
      exact le_iInf fun k => (iInf_le (fun j => (J n j).2 y) (k+1)).trans ((finiteTailJoin_shifted p n k).2 y)
  have hR1 : Antitone (fun n => (R n).1) := antitone_nat_of_succ_le (fun n => (hRS n).1)
  have hR2 : Monotone (fun n => (R n).2) := monotone_nat_of_le_succ (fun n => (hRS n).2)
  let q : CoverPair X Y := (fun x => ⨅ n, (R n).1 x,fun y => ⨆ n, (R n).2 y)
  have hq : essentialCover μ ν w q :=
    integral_cover_pair_limit R q hR
      (.iInf fun n => (hR n).1) (.iSup fun n => (hR n).2.1)
      (fun x => tendsto_atTop_iInf fun i j hij => hR1 hij x)
      (fun y => tendsto_atTop_iSup fun i j hij => hR2 hij y)
  refine ⟨q,hq,le_antisymm ?_ (hmin q hq)⟩
  have fin : (∫⁻ x, (R 0).1 x ∂μ) ≠ ∞ := ne_top_of_le_ne_top (hE 0) (le_self_add.trans (hRl 0))
  change (∫⁻ x, ⨅ n, (R n).1 x ∂μ) + (∫⁻ y, ⨆ n, (R n).2 y ∂ν) ≤ _
  rw [lintegral_iInf (fun n => (hR n).1) hR1 fin,lintegral_iSup (fun n => (hR n).2.1) hR2]
  have hi : Tendsto (fun n => c (R n)) atTop
      (𝓝 ((⨅ n, ∫⁻ x, (R n).1 x ∂μ)+(⨆ n, ∫⁻ y, (R n).2 y ∂ν))) :=
    (tendsto_atTop_iInf (fun i j hij => lintegral_mono (hR1 hij))).add
      (tendsto_atTop_iSup (fun i j hij => lintegral_mono (hR2 hij)))
  simpa only [add_zero] using le_of_tendsto_of_tendsto' hi (tendsto_const_nhds.add heLim) hRl

#print axioms essential_cover_attains_from_summable_crossed_prices
end InvariantsUniversality.Transport.EntropyEnvelope

namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem essential_minorant_price_le_ac_cost
    (μ : Measure X) (ν : Measure Y) (c : X×Y → ℝ) {f : X → ℝ} {g : Y → ℝ}
    (fi : Integrable f μ) (gi : Integrable g ν)
    (hCov : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2 ≤ c z)
    (hFin : acTransportValue μ ν (fun z => ENNReal.ofReal (c z)) ≠ ∞) :
    (∫ x,f x ∂μ)+(∫ y,g y ∂ν) ≤
      (acTransportValue μ ν (fun z => ENNReal.ofReal (c z))).toReal := by
  by_cases hs : 0 ≤ (∫ x,f x ∂μ)+(∫ y,g y ∂ν)
  · have h : ENNReal.ofReal ((∫ x,f x ∂μ)+(∫ y,g y ∂ν)) ≤
        acTransportValue μ ν (fun z => ENNReal.ofReal (c z)) := by
      apply le_iInf
      intro p
      exact marginal_minorant_le_nonnegative_cost p.val fi gi
        (p.property.ae_le (hCov.mono fun z hz => ENNReal.ofReal_le_ofReal hz))
    simpa [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono hFin h
  · exact (le_of_not_ge hs).trans ENNReal.toReal_nonneg

private theorem near_complement_cover
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : X → ℝ) (B : Y → ℝ) (c : X×Y → ℝ) {f : X → ℝ} {g : Y → ℝ}
    (mA : Measurable A) (mB : Measurable B) (mF : Measurable f) (mG : Measurable g)
    (iA : Integrable A μ) (iB : Integrable B ν) (iF : Integrable f μ) (iG : Integrable g ν)
    (hF : ∀ᵐ x ∂μ, f x ≤ A x) (hG : ∀ᵐ y ∂ν, g y ≤ B y)
    (hCov : ∀ᵐ z ∂μ.prod ν, f z.1+g z.2 ≤ c z) :
    let p : CoverPair X Y := (fun x => ENNReal.ofReal (A x-f x),fun y => ENNReal.ofReal (B y-g y))
    essentialCover μ ν (fun z => ENNReal.ofReal (A z.1+B z.2-c z)) p ∧
      crossedCoverCost μ ν p =
        ENNReal.ofReal (((∫ x,A x ∂μ)+(∫ y,B y ∂ν))-((∫ x,f x ∂μ)+(∫ y,g y ∂ν))) := by
  dsimp
  have hFm := (mA.sub mF).ennreal_ofReal
  have hGm := (mB.sub mG).ennreal_ofReal
  refine ⟨⟨hFm,hGm,?_⟩,?_⟩
  · filter_upwards [hCov,Measure.quasiMeasurePreserving_fst.ae hF,
      Measure.quasiMeasurePreserving_snd.ae hG] with z hz hX hY
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · change (∫⁻ x, ENNReal.ofReal ((A-f) x) ∂μ)+(∫⁻ y,ENNReal.ofReal ((B-g) y) ∂ν) = _
    have nX : ∀ᵐ x ∂μ, 0 ≤ (A-f) x := hF.mono fun x hx => sub_nonneg.mpr hx
    have nY : ∀ᵐ y ∂ν, 0 ≤ (B-g) y := hG.mono fun y hy => sub_nonneg.mpr hy
    rw [← ofReal_integral_eq_lintegral_ofReal (iA.sub iF) nX,
      ← ofReal_integral_eq_lintegral_ofReal (iB.sub iG) nY,
      ← ENNReal.ofReal_add (integral_nonneg_of_ae nX) (integral_nonneg_of_ae nY)]
    change ENNReal.ofReal ((∫ x,A x-f x ∂μ)+(∫ y,B y-g y ∂ν)) = _
    rw [integral_sub iA iF,integral_sub iB iG]
    congr 1
    ring

private theorem finite_complement_reverse
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : X → ℝ) (B : Y → ℝ) (c : X×Y → ℝ)
    (mA : Measurable A) (mB : Measurable B) (iA : Integrable A μ) (iB : Integrable B ν)
    (p : CoverPair X Y)
    (hp : essentialCover μ ν (fun z => ENNReal.ofReal (A z.1+B z.2-c z)) p)
    (hpN : crossedCoverCost μ ν p ≠ ∞) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧ Integrable f μ ∧ Integrable g ν ∧
      (∀ᵐ z ∂μ.prod ν, f z.1+g z.2 ≤ c z) ∧
      (∫ x,f x ∂μ)+(∫ y,g y ∂ν) =
        ((∫ x,A x ∂μ)+(∫ y,B y ∂ν))-(crossedCoverCost μ ν p).toReal := by
  let f (x : X) := A x-(p.1 x).toReal
  let g (y : Y) := B y-(p.2 y).toReal
  obtain ⟨hFX,hGY⟩ := ENNReal.add_ne_top.mp hpN
  have hFt := ae_lt_top hp.1 hFX
  have hGt := ae_lt_top hp.2.1 hGY
  have fi := integrable_toReal_of_lintegral_ne_top hp.1.aemeasurable hFX
  have gi := integrable_toReal_of_lintegral_ne_top hp.2.1.aemeasurable hGY
  refine ⟨f,g,mA.sub hp.1.ennreal_toReal,mB.sub hp.2.1.ennreal_toReal,iA.sub fi,iB.sub gi,?_,?_⟩
  · filter_upwards [hp.2.2,Measure.quasiMeasurePreserving_fst.ae hFt,
      Measure.quasiMeasurePreserving_snd.ae hGt] with z hz hx hy
    change ENNReal.ofReal (A z.1+B z.2-c z) ≤ p.1 z.1+p.2 z.2 at hz
    dsimp [f,g]
    by_cases hh : 0 ≤ A z.1+B z.2-c z
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.ne,hy.ne⟩) hz
      rw [ENNReal.toReal_ofReal hh,ENNReal.toReal_add hx.ne hy.ne] at h
      linarith
    · linarith [not_le.mp hh,ENNReal.toReal_nonneg (a:=p.1 z.1),ENNReal.toReal_nonneg (a:=p.2 z.2)]
  · unfold f g crossedCoverCost
    rw [integral_sub iA fi,integral_sub iB gi,integral_toReal hp.1.aemeasurable hFt,
      integral_toReal hp.2.1.aemeasurable hGt,ENNReal.toReal_add hFX hGY]
    ring

set_option maxHeartbeats 1000000 in
theorem essential_integrable_transport_minorants_attained [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X×Y → ℝ) (mc : Measurable c)
    (hc : ∀ z, 0 ≤ c z) (ci : Integrable c ((μ : Measure X).prod (ν : Measure Y))) :
    ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧ Integrable f (μ : Measure X) ∧
      Integrable g (ν : Measure Y) ∧
      (∀ᵐ z ∂(μ : Measure X).prod (ν : Measure Y), f z.1+g z.2 ≤ c z) ∧
      (∫ x,f x ∂(μ : Measure X))+(∫ y,g y ∂(ν : Measure Y)) =
        (acTransportValue (μ : Measure X) (ν : Measure Y) (fun z => ENNReal.ofReal (c z))).toReal := by
  let M := (μ : Measure X)
  let N := (ν : Measure Y)
  let L := acTransportValue M N (fun z => ENNReal.ofReal (c z))
  let Xc (x : X) := ∫ y,c (x,y) ∂N
  let Yc (y : Y) := ∫ x,c (x,y) ∂M
  have Xi : Integrable Xc M := ci.integral_prod_left
  have Yi : Integrable Yc N := ci.integral_prod_right
  have Xm : Measurable Xc := mc.stronglyMeasurable.integral_prod_right'.measurable
  have Ym : Measurable Yc := (mc.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hp : (∫⁻ z,ENNReal.ofReal (c z) ∂M.prod N) = ENNReal.ofReal (∫ z,c z ∂M.prod N) :=
    (ofReal_integral_eq_lintegral_ofReal ci (Eventually.of_forall hc)).symm
  have hLf : L ≠ ∞ := ne_top_of_le_ne_top (hp.symm ▸ ENNReal.ofReal_ne_top)
    (acTransportValue_le_product M N _)
  let s := (∫ x,Xc x ∂M)+(∫ y,Yc y ∂N)
  have hs : 0 ≤ s - L.toReal := by
    have hL := acTransportValue_le_product M N (fun z => ENNReal.ofReal (c z))
    rw [hp] at hL
    have hp0 : 0 ≤ ∫ z,c z ∂M.prod N := integral_nonneg hc
    have hLR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    rw [ENNReal.toReal_ofReal hp0] at hLR
    have hX : (∫ x,Xc x ∂M) = ∫ z,c z ∂M.prod N := (integral_prod _ ci).symm
    have hY : (∫ y,Yc y ∂N) = ∫ z,c z ∂M.prod N := (integral_prod_symm _ ci).symm
    dsimp only [s]
    linarith
  let b := ENNReal.ofReal (s - L.toReal)
  let w (z : X×Y) := ENNReal.ofReal (Xc z.1+Yc z.2-c z)
  have hm (p : CoverPair X Y) (hp : essentialCover M N w p) : b ≤ crossedCoverCost M N p := by
    by_cases hfin : crossedCoverCost M N p = ∞
    · rw [hfin]; exact le_top
    · obtain ⟨f,g,_,_,fi,gi,hcov,hV⟩ := finite_complement_reverse M N Xc Yc c Xm Ym Xi Yi p hp hfin
      have hv := essential_minorant_price_le_ac_cost M N c fi gi hcov hLf
      rw [hV] at hv
      change s-(crossedCoverCost M N p).toReal ≤ L.toReal at hv
      exact ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mp
        (by rw [ENNReal.toReal_ofReal hs]; linarith))
  let E (n : ℕ) := 1 / ((n : ℝ)+1)
  let e (n : ℕ) := ENNReal.ofReal (E n)
  have epos (n : ℕ) : 0 < E n := by dsimp [E]; positivity
  have hE : StrictAnti E := by
    intro n m h
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
  have hEl : Tendsto e atTop (𝓝 0) := by
    have q : Tendsto E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [e,Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp q
  have hNear (n : ℕ) : ∃ p : CoverPair X Y, essentialCover M N w p ∧
      crossedCoverCost M N p + e (n+1) ≤ b + e n := by
    let r := E n - E (n+1)
    have hr : 0 < r := sub_pos.mpr (hE (Nat.lt_succ_self n))
    obtain ⟨f,g,mf,mg,fi,gi,hC,hL⟩ := unbounded_essential_transport_near_minorant μ ν c mc hc ci r hr
    obtain ⟨f',g',mF,mG,iF,iG,hCov,hBud,hX,hY⟩ :=
      nonnegative_integral_balanced_minorants M N mc hc ci mf mg fi gi hC
    let p : CoverPair X Y := (fun x => ENNReal.ofReal (Xc x-f' x),fun y => ENNReal.ofReal (Yc y-g' y))
    have hZ := near_complement_cover M N Xc Yc c Xm Ym mF mG Xi Yi iF iG hX hY hCov
    change essentialCover M N w p ∧ crossedCoverCost M N p =
      ENNReal.ofReal (s-((∫ x,f' x ∂M)+(∫ y,g' y ∂N))) at hZ
    refine ⟨p,hZ.1,?_⟩
    rw [hZ.2]
    have hnn : 0 ≤ s-((∫ x,f' x ∂M)+(∫ y,g' y ∂N)) := by
      dsimp only [s]
      linarith [integral_mono_ae iF Xi hX,integral_mono_ae iG Yi hY]
    change ENNReal.ofReal _ + ENNReal.ofReal (E (n+1)) ≤ ENNReal.ofReal (s-L.toReal)+ENNReal.ofReal (E n)
    rw [← ENNReal.ofReal_add hnn (epos _).le,← ENNReal.ofReal_add hs (epos _).le]
    apply ENNReal.ofReal_le_ofReal
    change L.toReal < (∫ x,f x ∂M)+(∫ y,g y ∂N)+r at hL
    dsimp only [r] at hL
    linarith
  choose p hP using hNear
  obtain ⟨q,hq,hC⟩ := essential_cover_attains_from_summable_crossed_prices M N w b ENNReal.ofReal_ne_top
    hm p (fun n => (hP n).1) e ENNReal.ofReal_ne_top
    (fun n m h => ENNReal.ofReal_le_ofReal (hE.antitone h)) hEl (fun n => (hP n).2)
  obtain ⟨f,g,hF,hG,fi,gi,hCov,hCost⟩ := finite_complement_reverse M N Xc Yc c Xm Ym Xi Yi q hq
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_eq hC))
  refine ⟨f,g,hF,hG,fi,gi,hCov,?_⟩
  rw [hCost,hC,ENNReal.toReal_ofReal hs]
  change s-(s-L.toReal) = L.toReal
  ring

#print axioms essential_integrable_transport_minorants_attained
end InvariantsUniversality.Transport.EntropyEnvelope
namespace InvariantsUniversality.Transport.EntropyEnvelope

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The physical Kantorovich infimum of a finite nonnegative Borel cost
does not require integrability under every admissible law. -/
noncomputable def physicalTransportValue (μ : Measure X) (ν : Measure Y) (d : X×Y → ℝ) : ℝ≥0∞ :=
  ⨅ p : EntropyCouplings μ ν, ∫⁻ z, ENNReal.ofReal (d z) ∂p.val

theorem any_cost_representative_transport_le_ac
    (μ : Measure X) (ν : Measure Y) (c d : X×Y → ℝ) (hEq : d =ᵐ[μ.prod ν] c) :
    physicalTransportValue μ ν d ≤ acTransportValue μ ν (fun z => ENNReal.ofReal (c z)) := by
  apply le_iInf
  intro p
  have hr : d =ᵐ[p.val.val] c := p.property.ae_le hEq
  exact (iInf_le (fun q : EntropyCouplings μ ν => ∫⁻ z, ENNReal.ofReal (d z) ∂q.val) p.val).trans_eq
    (lintegral_congr_ae (hr.mono fun z hz => congrArg ENNReal.ofReal hz))

/-- Theorem 13.5.2, geo:t:entropy-envelope, with both upper-envelope
maxima, attained essential prices and their literal upward representative. -/
theorem printed_13_5_2_upper_envelope_over_cost_representatives
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X×Y → ℝ) (mc : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (ci : Integrable c ((μ : Measure X).prod (ν : Measure Y))) :
    let M := (μ : Measure X)
    let N := (ν : Measure Y)
    let P := M.prod N
    let L := acTransportValue M N (fun z => ENNReal.ofReal (c z))
    let valid (d : X×Y → ℝ) := Measurable d ∧ (∀ z, 0 ≤ d z) ∧ d =ᵐ[P] c
    L ≠ ∞ ∧
    Tendsto (fun ε : ℝ => entropicTransportValue M N (fun z => ENNReal.ofReal (c z))
      (ENNReal.ofReal ε)) (𝓝[>] (0:ℝ)) (𝓝 L) ∧
    IsGreatest {v | ∃ d : X×Y → ℝ, valid d ∧ v = physicalTransportValue M N d} L ∧
    IsGreatest {v | ∃ d : X×Y → ℝ, valid d ∧ (∀ z, c z ≤ d z) ∧
      v = physicalTransportValue M N d} L ∧
    ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧ Integrable f M ∧ Integrable g N ∧
      (∀ᵐ z ∂P, f z.1+g z.2 ≤ c z) ∧
      (∫ x,f x ∂M)+(∫ y,g y ∂N) = L.toReal ∧
      IsGreatest {v | ∃ (u : X → ℝ) (w : Y → ℝ), Integrable u M ∧ Integrable w N ∧
        (∀ᵐ z ∂P, u z.1+w z.2 ≤ c z) ∧
        v = (∫ x,u x ∂M)+(∫ y,w y ∂N)} L.toReal ∧
      let d (z : X×Y) := max (c z) (f z.1+g z.2)
      valid d ∧ (∀ z, c z ≤ d z) ∧ physicalTransportValue M N d = L := by
  dsimp only
  let M := (μ : Measure X)
  let N := (ν : Measure Y)
  let P := M.prod N
  let CE (z : X×Y) := ENNReal.ofReal (c z)
  let L := acTransportValue M N CE
  let valid (d : X×Y → ℝ) := Measurable d ∧ (∀ z, 0 ≤ d z) ∧ d =ᵐ[P] c
  have hce : ∀ᵐ z ∂P, CE z ≠ ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  have hI : (∫⁻ z,CE z ∂P) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ci (Eventually.of_forall hc)]
    exact ENNReal.ofReal_ne_top
  have hL : L ≠ ∞ := ne_top_of_le_ne_top hI (acTransportValue_le_product M N CE)
  have hT := entropicTransportValue_cold_limit_actual M N CE mc.ennreal_ofReal hI hce
  have hoff : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0∞)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
      exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨f,g,mf,mg,fi,gi,hcov,hCost⟩ := essential_integrable_transport_minorants_attained μ ν c mc hc ci
  let d (z : X×Y) := max (c z) (f z.1+g z.2)
  have hValid : valid d :=
    ⟨mc.max ((mf.comp measurable_fst).add (mg.comp measurable_snd)),
      (fun z => (hc z).trans (le_max_left _ _)),hcov.mono fun z hz => max_eq_left hz⟩
  have hD : physicalTransportValue M N d = L := by
    apply le_antisymm (any_cost_representative_transport_le_ac M N c d hValid.2.2)
    apply le_iInf
    intro p
    have h := marginal_minorant_le_nonnegative_cost p fi gi
      (c:=fun z => ENNReal.ofReal (d z))
      (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rwa [hCost,ENNReal.ofReal_toReal hL] at h
  have hHigh : ∀ z, c z ≤ d z := fun _ => le_max_left _ _
  have hUpper (v : ℝ≥0∞) (r : X×Y → ℝ) (hr : valid r) (heq : v = physicalTransportValue M N r) : v ≤ L :=
    heq.le.trans (any_cost_representative_transport_le_ac M N c r hr.2.2)
  refine ⟨hL,hT.comp hoff,⟨⟨d,hValid,hD.symm⟩,?_⟩,
    ⟨⟨d,hValid,hHigh,hD.symm⟩,?_⟩,f,g,mf,mg,fi,gi,hcov,hCost,?_,hValid,hHigh,hD⟩
  · intro v hv
    obtain ⟨r,hr,hv⟩ := hv
    exact hUpper v r hr hv
  · intro v hv
    obtain ⟨r,hr,_,hv⟩ := hv
    exact hUpper v r hr hv
  · refine ⟨⟨f,g,fi,gi,hcov,hCost.symm⟩,?_⟩
    intro v hv
    obtain ⟨u,w,ui,wi,hw,hv⟩ := hv
    exact hv.le.trans (essential_minorant_price_le_ac_cost M N c ui wi hw hL)

#print axioms printed_13_5_2_upper_envelope_over_cost_representatives
end InvariantsUniversality.Transport.EntropyEnvelope
