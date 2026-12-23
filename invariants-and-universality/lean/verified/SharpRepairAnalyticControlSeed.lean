module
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
public import SharpRepairPhysicalAccount
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import SharpRepairBandPreservingStep
import all SharpRepairBandPreservingStep
import all SharpRepairPhysicalAccount
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

public section
open MeasureTheory Set MeasurableSpace TopologicalSpace
open scoped ENNReal Topology symmDiff
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem exists_rectangle_measure_test_bank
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

theorem measureReal_eval_distance_le (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (hν : ν ≤ M • μ) (s t : Set X)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |ν.real s - ν.real t| ≤ M.toReal * μ.real (s ∆ t) := by
  have htopp : μ (s ∆ t) ≠ ⊤ := measure_ne_top _ _
  have hd : ν.real (s ∆ t) ≤ M.toReal * μ.real (s ∆ t) := by
      change (ν (s ∆ t)).toReal ≤ M.toReal * (μ (s ∆ t)).toReal
      rw [← ENNReal.toReal_mul]
      apply ENNReal.toReal_mono (ENNReal.mul_ne_top hM htopp)
      simpa only [Measure.smul_apply,smul_eq_mul] using hν (s ∆ t)
  apply (abs_sub_le_iff.2 ⟨?_,?_⟩)
  · exact (MeasuredSets.real_sub_real_le_dist (s:=⟨s,hs⟩) (t:=⟨t,ht⟩)).trans hd
  · have e := MeasuredSets.real_sub_real_le_dist (μ:=ν) (s:=⟨t,ht⟩) (t:=⟨s,hs⟩)
    change ν.real t - ν.real s ≤ ν.real (t ∆ s) at e
    rw [symmDiff_comm t s] at e
    exact e.trans hd

/-- A countable list of actual witnesses matches every finite bank of
observed real-valued tests to arbitrary precision. The input class need
not be a standard Borel space or have any topology at all. -/
theorem exists_finite_test_witness_bank {Ω I : Type*} [Countable I] (x₀ : Ω) (read : Ω → I → ℝ) :
    ∃ bank : ℕ → Ω, ∀ x : Ω, ∀ J : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∀ i ∈ J, |read (bank n) i - read x i| < ε := by
  classical
  obtain ⟨D,hD,hSub,hDense⟩ := TopologicalSpace.exists_countable_dense_subset (Set.range read)
  let D' := insert (read x₀) D
  have hD' : D'.Countable := hD.insert _
  have hSub' : D' ⊆ Set.range read := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact Set.mem_range_self x₀
    · exact hSub hr
  have hn : D'.Nonempty := ⟨read x₀,Set.mem_insert _ _⟩
  obtain ⟨q,hq⟩ := Set.Countable.exists_surjective hn hD'
  let bank (n : ℕ) := Classical.choose (hSub' (q n).2)
  have hbank (n : ℕ) : read (bank n) = (q n).1 := Classical.choose_spec (hSub' (q n).2)
  refine ⟨bank,fun x J ε hε => ?_⟩
  let U : Set (I → ℝ) := ⋂ i ∈ J, {r | |r i - read x i| < ε}
  have hU : IsOpen U := isOpen_biInter_finset (fun i _ =>
    isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const)
  have hxU : read x ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro i _
    change |read x i - read x i| < ε
    simpa only [sub_self,abs_zero] using hε
  obtain ⟨r,hr,hrD⟩ := mem_closure_iff.mp (hDense (Set.mem_range_self x)) U hU hxU
  obtain ⟨n,hn⟩ := hq ⟨r,Set.mem_insert_of_mem _ hrD⟩
  refine ⟨n,fun i hi => ?_⟩
  rw [hbank,hn]
  exact Set.mem_iInter₂.mp hr i hi


abbrev ControlledPlan (R : Set (X × Y)) (μ : Measure X) (ν : Measure Y) (M : ℝ≥0∞) :=
  {p : Measure (X × Y) // p univ ≤ 1 ∧ p.fst ≤ M • μ ∧ p.snd ≤ M • ν ∧ ∀ᵐ z ∂p, z ∈ R}

theorem exists_controlled_witness_bank
    [CountablyGenerated X] [CountablyGenerated Y] (R : Set (X × Y))
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ∃ W : ℕ → ControlledPlan R μ ν M, ∀ p : ControlledPlan R μ ν M,
    ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    ∀ ε : ℝ, 0 < ε → ∃ n,
     |(W n).1.real univ - p.1.real univ| < ε ∧
     |(W n).1.fst.real A - p.1.fst.real A| < ε ∧
     |(W n).1.snd.real B - p.1.snd.real B| < ε := by
  classical
  obtain ⟨F,hFm,hF⟩ := exists_rectangle_measure_test_bank μ
  obtain ⟨G,hGm,hG⟩ := exists_rectangle_measure_test_bank ν
  let v : ControlledPlan R μ ν M → Option (ℕ ⊕ ℕ) → ℝ := fun p o =>
    match o with
    | none => p.1.real univ
    | some (.inl j) => p.1.fst.real (F j)
    | some (.inr j) => p.1.snd.real (G j)
  let p₀ : ControlledPlan R μ ν M := ⟨0,by simp; exact ⟨bot_le,bot_le⟩⟩
  obtain ⟨W,hW⟩ := exists_finite_test_witness_bank p₀ v
  refine ⟨W,?_⟩
  intro p A B hA hB ε hε
  have hDen : 0 < M.toReal + 1 := by positivity
  let τ := ε / 4 / (M.toReal + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨i,hi⟩ := hF A hA (ENNReal.ofReal τ) (ENNReal.ofReal_pos.mpr hτ)
  obtain ⟨j,hj⟩ := hG B hB (ENNReal.ofReal τ) (ENNReal.ofReal_pos.mpr hτ)
  have hBound (r : ℝ) (hr : 0 ≤ r) (h : r < τ) : M.toReal * r < ε / 4 := by
    calc
      _ ≤ (M.toReal + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr
      _ < (M.toReal + 1) * τ := mul_lt_mul_of_pos_left h hDen
      _ = ε / 4 := by
        dsimp [τ]
        field_simp
  have hi' : M.toReal * μ.real (F i ∆ A) < ε / 4 := hBound _ ENNReal.toReal_nonneg
    (by simpa only [Measure.real_def, ENNReal.toReal_ofReal hτ.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hi)
  have hj' : M.toReal * ν.real (G j ∆ B) < ε / 4 := hBound _ ENNReal.toReal_nonneg
    (by simpa only [Measure.real_def, ENNReal.toReal_ofReal hτ.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hj)
  let I : Finset (Option (ℕ ⊕ ℕ)) := {none,some (.inl i),some (.inr j)}
  obtain ⟨n,hn⟩ := hW p I (ε/4) (by positivity)
  let _ : IsFiniteMeasure p.1 := ⟨p.2.1.trans_lt (by simp)⟩
  let _ : IsFiniteMeasure (W n).1 := ⟨(W n).2.1.trans_lt (by simp)⟩
  have h1 : |(W n).1.real univ-p.1.real univ| < ε/4 := hn none (by simp [I])
  have hx : |(W n).1.fst.real (F i)-p.1.fst.real (F i)| < ε/4 := hn (some (.inl i)) (by simp [I])
  have hy : |(W n).1.snd.real (G j)-p.1.snd.real (G j)| < ε/4 := hn (some (.inr j)) (by simp [I])
  have hxa := (measureReal_eval_distance_le μ (W n).1.fst M hM
    (W n).2.2.1 (F i) A (hFm i) hA).trans_lt hi'
  have hxb := (measureReal_eval_distance_le μ p.1.fst M hM p.2.2.1 (F i) A (hFm i) hA).trans_lt hi'
  have hya := (measureReal_eval_distance_le ν (W n).1.snd M hM
    (W n).2.2.2.1 (G j) B (hGm j) hB).trans_lt hj'
  have hyb := (measureReal_eval_distance_le ν p.1.snd M hM p.2.2.2.1 (G j) B (hGm j) hB).trans_lt hj'
  refine ⟨n,h1.trans (show ε/4 < ε by linarith),?_,?_⟩
  · rw [abs_sub_lt_iff] at hxa hxb hx ⊢
    exact ⟨by linarith [hxa.2,hxb.1,hx.1],by linarith [hxa.1,hxb.2,hx.2]⟩
  · rw [abs_sub_lt_iff] at hya hyb hy ⊢
    exact ⟨by linarith [hya.2,hyb.1,hy.1],by linarith [hya.1,hyb.2,hy.2]⟩


private theorem map_restrict_density_cap {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    (ρ : Measure Z) [IsFiniteMeasure ρ] (μ : Measure V) [IsFiniteMeasure μ]
    (f : Z → V) (hf : Measurable f) (hAC : ρ.map f ≪ μ) (n : ℕ)
    (C : Set Z) (_hC : MeasurableSet C)
    (hcap : ∀ z ∈ C, (ρ.map f).rnDeriv μ (f z) ≤ (n : ℝ≥0∞)) :
    (ρ.restrict C).map f ≤ (n : ℝ≥0∞) • μ := by
  let U := {x : V | (ρ.map f).rnDeriv μ x ≤ (n : ℝ≥0∞)}
  have hU : MeasurableSet U := measurableSet_le ((ρ.map f).measurable_rnDeriv μ) measurable_const
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.map_apply hf hA,Measure.restrict_apply (hf hA),Measure.smul_apply,smul_eq_mul]
  calc
    ρ (f ⁻¹' A ∩ C) ≤ ρ (f ⁻¹' (A ∩ U)) := measure_mono
      (fun z hz => ⟨hz.1,hcap z hz.2⟩)
    _ = (ρ.map f) (A ∩ U) := (Measure.map_apply hf (hA.inter hU)).symm
    _ = ∫⁻ x in A ∩ U, (ρ.map f).rnDeriv μ x ∂μ :=
      (Measure.setLIntegral_rnDeriv' hAC (hA.inter hU)).symm
    _ ≤ ∫⁻ _ in A ∩ U, (n : ℝ≥0∞) ∂μ :=
      setLIntegral_mono' (hA.inter hU) (fun _ hx => hx.2)
    _ = (n : ℝ≥0∞) * μ (A ∩ U) := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := by gcongr; exact inter_subset_left

theorem positive_controlled_rectangle_fragment
    (R : Set (X × Y)) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ρ : Measure (X × Y)) (hMass : ρ univ ≤ 1)
    (hAC₁ : ρ.fst ≪ μ) (hAC₂ : ρ.snd ≪ ν) (hR : ∀ᵐ z ∂ρ, z ∈ R)
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPos : 0 < ρ (A ×ˢ B)) :
    ∃ (n : ℕ) (p : ControlledPlan R μ ν (n : ℝ≥0∞)),
      (0 < p.1 univ) ∧ p.1 (A ×ˢ B) = p.1 univ ∧ p.1 ≤ ρ := by
  let _ : IsFiniteMeasure ρ := ⟨hMass.trans_lt (by simp)⟩
  let η := ρ.restrict (A ×ˢ B)
  have hηAB : η (A ×ˢ B) = η univ := by
    rw [Measure.restrict_apply (hA.prod hB),Measure.restrict_apply_univ,inter_self]
  have hηPos : 0 < η univ := by rwa [Measure.restrict_apply_univ]
  have hη₁ := (Measure.absolutelyContinuous_of_le (Measure.fst_mono (show η ≤ ρ from Measure.restrict_le_self))).trans hAC₁
  have hη₂ := (Measure.absolutelyContinuous_of_le (Measure.snd_mono (show η ≤ ρ from Measure.restrict_le_self))).trans hAC₂
  let C (n : ℕ) : Set (X × Y) :=
    {z | η.fst.rnDeriv μ z.1 ≤ (n : ℝ≥0∞) ∧ η.snd.rnDeriv ν z.2 ≤ (n : ℝ≥0∞)}
  have hC (n : ℕ) : MeasurableSet (C n) := by
    exact (measurableSet_le ((η.fst.measurable_rnDeriv μ).comp measurable_fst) measurable_const).inter
      (measurableSet_le ((η.snd.measurable_rnDeriv ν).comp measurable_snd) measurable_const)
  have hFin₁ : ∀ᵐ z ∂η, η.fst.rnDeriv μ z.1 < ⊤ :=
    (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_lt (η.fst.measurable_rnDeriv μ) measurable_const)).mp (hη₁.ae_le (Measure.rnDeriv_lt_top η.fst μ))
  have hFin₂ : ∀ᵐ z ∂η, η.snd.rnDeriv ν z.2 < ⊤ :=
    (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_lt (η.snd.measurable_rnDeriv ν) measurable_const)).mp (hη₂.ae_le (Measure.rnDeriv_lt_top η.snd ν))
  have hAlmost : ∀ᵐ z ∂η, z ∈ ⋃ n, C n := by
    filter_upwards [hFin₁,hFin₂] with z hz₁ hz₂
    obtain ⟨n₁,hn₁⟩ := ENNReal.exists_nat_gt hz₁.ne
    obtain ⟨n₂,hn₂⟩ := ENNReal.exists_nat_gt hz₂.ne
    refine mem_iUnion.2 ⟨max n₁ n₂,?_⟩
    exact ⟨hn₁.le.trans (by gcongr; exact le_max_left _ _),
      hn₂.le.trans (by gcongr; exact le_max_right _ _)⟩
  obtain ⟨n,hn⟩ : ∃ n, 0 < η (C n) := by
    by_contra! H
    have ht : η (⋃ n, C n) = 0 := measure_iUnion_null_iff.2
      (fun n => le_antisymm (H n) zero_le)
    have hc : η (⋃ n, C n)ᶜ = 0 := ae_iff.1 hAlmost
    have hUnion : ((⋃ n, C n) ∪ (⋃ n, C n)ᶜ) = univ := union_compl_self _
    have hh := measure_union_le (μ:=η) (⋃ n, C n) (⋃ n, C n)ᶜ
    rw [hUnion,ht,hc,add_zero] at hh
    exact (not_lt_of_ge hh) hηPos
  let q := η.restrict (C n)
  have hLE : q ≤ ρ := Measure.restrict_le_self.trans Measure.restrict_le_self
  have hQ₁ : q.fst ≤ (n : ℝ≥0∞) • μ :=
    map_restrict_density_cap η μ Prod.fst measurable_fst hη₁ n (C n) (hC n)
      (fun _ hz => hz.1)
  have hQ₂ : q.snd ≤ (n : ℝ≥0∞) • ν :=
    map_restrict_density_cap η ν Prod.snd measurable_snd hη₂ n (C n) (hC n)
      (fun _ hz => hz.2)
  have hQAB : q (A ×ˢ B) = q univ := by
    have hFall : ∀ᵐ z ∂q, z ∈ A ×ˢ B :=
      (Measure.absolutelyContinuous_of_le (show q ≤ η from Measure.restrict_le_self)).ae_le
        (ae_restrict_mem (hA.prod hB))
    apply measure_eq_measure_of_null_sdiff (subset_univ _)
    rw [show (univ \ (A ×ˢ B)) = {z | z ∉ A ×ˢ B} by ext z; simp]
    exact ae_iff.1 hFall
  refine ⟨n,⟨q,(hLE univ).trans hMass,hQ₁,hQ₂,ae_mono hLE hR⟩,?_,hQAB,hLE⟩
  rwa [Measure.restrict_apply_univ]

private theorem measure_rectangle_positive {ρ : Measure (X × Y)} {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : (ρ univ) < ρ.fst A + ρ.snd B) : 0 < ρ (A ×ˢ B) := by
  by_contra! hh
  have ht : ρ (A ×ˢ B) = 0 := le_antisymm hh zero_le
  have hEq : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext z; rfl
  have hs : ρ (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) = 0 := hEq.symm ▸ ht
  have hd : AEDisjoint ρ (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' B) := hs
  have hUnion := measure_union₀ (measurable_snd hB).nullMeasurableSet hd
  rw [Measure.fst_apply hA,Measure.snd_apply hB,← hUnion] at h
  exact (not_lt_of_ge (measure_mono (subset_univ _))) h

/-- Marginally dense countable controls see every non-null rectangle.
It suffices to approximate three specified marginal evaluations of
each rectangle restriction of the given actual two-coordinate law. -/
theorem physical_control_rectangle_null (W : ℕ → Measure (X × Y))
    (T : Measure (X × Y)) (hAC : ∀ n, W n ≪ T) (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ n,
      let c := (ρ.restrict (A ×ˢ B)).real univ
      (W n).real univ < c + ε ∧ c - ε < (W n).fst.real A ∧ c - ε < (W n).snd.real B)
    (hZero : T (A ×ˢ B) = 0)
    (hWF : ∀ n, IsFiniteMeasure (W n)) :
    ρ (A ×ˢ B) = 0 := by
  by_contra hh
  let c := (ρ.restrict (A ×ˢ B)).real univ
  have hc : 0 < c := by
    unfold c
    rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.toReal_pos hh (measure_ne_top ρ _)
  obtain ⟨n,hu,ha,hb⟩ := hApprox (c/4) (by positivity)
  let _ := hWF n
  have hx : (W n).real univ < (W n).fst.real A + (W n).snd.real B := by
    change (W n).real univ < c + c/4 at hu
    change c - c/4 < (W n).fst.real A at ha
    change c - c/4 < (W n).snd.real B at hb
    linarith
  have he : W n univ < (W n).fst A + (W n).snd B := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top (W n) _) (by
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)).mp
    simpa only [Measure.real_def,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using hx
  exact (ne_of_gt (measure_rectangle_positive hA hB he)) (hAC n hZero)

#print axioms physical_control_rectangle_null

noncomputable def finiteWitnessReference (W : ℕ → Measure (X × Y)) : Measure (X × Y) :=
  Measure.sum fun n => ((1/2 : ℝ≥0∞)^(n+1)) • W n

theorem finiteWitnessReference_ac (W : ℕ → Measure (X × Y)) (n : ℕ) :
    W n ≪ finiteWitnessReference W := by
  intro s h
  have he : ((1/2 : ℝ≥0∞)^(n+1)) • W n ≤ finiteWitnessReference W :=
    Measure.le_sum (fun j => ((1/2 : ℝ≥0∞)^(j+1)) • W j) n
  have hz := he s
  rw [h,Measure.smul_apply,smul_eq_mul] at hz
  have hz' := (mul_eq_zero.mp (le_antisymm hz zero_le))
  exact hz'.resolve_left (pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨by simp,by simp⟩))

theorem finiteWitnessReference_mass (W : ℕ → Measure (X × Y)) (H : ∀ n, W n univ ≤ 1) :
    finiteWitnessReference W univ ≤ 1 := by
  unfold finiteWitnessReference
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑' n : ℕ, (1/2 : ℝ≥0∞)^(n+1) := ENNReal.tsum_le_tsum (fun n => by
      calc
        _ ≤ (1/2 : ℝ≥0∞)^(n+1)*1 := by gcongr; exact H n
        _ = _ := mul_one _)
    _ = 1 := by
      simp_rw [pow_succ]
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
      norm_num
      exact ENNReal.mul_inv_cancel (by simp) (by simp)

#print axioms finiteWitnessReference_ac
#print axioms finiteWitnessReference_mass

/-- A carrier detects every measurable rectangle charged by any finite
law with the indicated marginal measure classes. The control is itself
carried by the original relation, without a Borel restriction on it. -/
theorem exists_joint_rectangle_control
    [CountablyGenerated X] [CountablyGenerated Y] (R : Set (X × Y))
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π₀ : Measure (X × Y)) [IsFiniteMeasure π₀] (hπ₀ : ∀ᵐ z ∂π₀, z ∈ R) :
    ∃ T : Measure (X × Y), IsFiniteMeasure T ∧ π₀ ≤ T ∧
      (∀ᵐ z ∂T, z ∈ R) ∧
      ∀ (ρ : Measure (X × Y)) [IsFiniteMeasure ρ], ρ.fst ≪ μ → ρ.snd ≪ ν →
        (∀ᵐ z ∂ρ, z ∈ R) → ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        T (A ×ˢ B) = 0 → ρ (A ×ˢ B) = 0 := by
  classical
  have hBank (n : ℕ) := exists_controlled_witness_bank R μ ν (n : ℝ≥0∞) (by simp)
  choose S hS using hBank
  let W (j : ℕ) := (S (Nat.unpair j).1 (Nat.unpair j).2).1
  let T := π₀ + finiteWitnessReference W
  have hBound (j : ℕ) : W j univ ≤ 1 := (S (Nat.unpair j).1 (Nat.unpair j).2).2.1
  have hWAC (j : ℕ) : W j ≪ T :=
    (finiteWitnessReference_ac W j).trans (Measure.absolutelyContinuous_of_le
      (show finiteWitnessReference W ≤ T by intro E; simp [T]))
  have hπ₀LE : π₀ ≤ T := by intro E; simp [T]
  have hTfin : IsFiniteMeasure T := by
    refine ⟨?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
      (finiteWitnessReference_mass W hBound).trans_lt (by simp)⟩
  refine ⟨T,hTfin,hπ₀LE,?_ ,?_⟩
  · rw [MeasureTheory.ae_add_measure_iff]
    refine ⟨hπ₀,Measure.ae_sum_iff.mpr (fun z => ?_)⟩
    exact Measure.ae_smul_measure (S (Nat.unpair z).1 (Nat.unpair z).2).2.2.2.2 _
  intro ρ hρFin hρ₁ hρ₂ hρR A B hA hB hz
  let m := (ρ univ + 1)⁻¹
  let ρ' : Measure (X × Y) := m • ρ
  have hmPos : m ≠ 0 := by
    dsimp [m]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,by simp⟩)
  have hmMass : ρ' univ ≤ 1 := by
    change (m • ρ) univ ≤ 1
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ m * (ρ univ + 1) := by gcongr; exact le_add_right le_rfl
      _ = 1 := ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,by simp⟩)
  have hNorm (a : Set X × Set Y) : ρ' (a.1 ×ˢ a.2) = m * ρ (a.1 ×ˢ a.2) := rfl
  have hρ'₁ : ρ'.fst ≪ μ := by
    change (m • ρ).map Prod.fst ≪ μ
    rw [Measure.map_smul m measurable_fst.aemeasurable]
    intro D h
    have hF : ρ.map Prod.fst D = 0 := hρ₁ h
    rw [Measure.smul_apply,smul_eq_mul,hF,mul_zero]
  have hρ'₂ : ρ'.snd ≪ ν := by
    change (m • ρ).map Prod.snd ≪ ν
    rw [Measure.map_smul m measurable_snd.aemeasurable]
    intro D h
    have hF : ρ.map Prod.snd D = 0 := hρ₂ h
    rw [Measure.smul_apply,smul_eq_mul,hF,mul_zero]
  by_contra hH
  have hPos : 0 < ρ' (A ×ˢ B) := by
    rw [hNorm (A,B)]
    exact pos_iff_ne_zero.2 (mul_ne_zero hmPos hH)
  obtain ⟨n,p,hp,hFull,_⟩ := positive_controlled_rectangle_fragment R μ ν ρ' hmMass
    hρ'₁ hρ'₂ (Measure.ae_smul_measure hρR m) A B hA hB hPos
  let _ : IsFiniteMeasure p.1 := ⟨p.2.1.trans_lt (by simp)⟩
  have hFullA : p.1.fst A = p.1 univ := by
    rw [Measure.fst_apply hA]
    apply le_antisymm (measure_mono (subset_univ _))
    rw [← hFull]
    exact measure_mono (fun _ hpAB => hpAB.1)
  have hFullB : p.1.snd B = p.1 univ := by
    rw [Measure.snd_apply hB]
    apply le_antisymm (measure_mono (subset_univ _))
    rw [← hFull]
    exact measure_mono (fun _ hpAB => hpAB.2)
  have hContr : p.1 (A ×ˢ B) = 0 := by
    apply physical_control_rectangle_null W T hWAC p.1 A B hA hB ?_ hz
      (fun j => ⟨(hBound j).trans_lt (by simp)⟩)
    intro ε hε
    obtain ⟨j,hm,ha,hb⟩ := hS n p A B hA hB ε hε
    have hEq : (p.1.restrict (A ×ˢ B)).real univ = p.1.real univ := by
      simp only [Measure.real_def,Measure.restrict_apply_univ,hFull]
    have hEqA : p.1.fst.real A = p.1.real univ := congrArg ENNReal.toReal hFullA
    have hEqB : p.1.snd.real B = p.1.real univ := congrArg ENNReal.toReal hFullB
    refine ⟨Nat.pair n j,?_⟩
    have hMap : W (Nat.pair n j) = (S n j).1 :=
      congrArg (fun q : ℕ × ℕ => (S q.1 q.2).1) (Nat.unpair_pair n j)
    rw [hMap,hEq]
    rw [hEqA] at ha
    rw [hEqB] at hb
    rw [abs_sub_lt_iff] at hm ha hb
    exact ⟨by linarith [hm.1],by linarith [ha.2],by linarith [hb.2]⟩
  exact (ne_of_gt hp) (hFull ▸ hContr)

#print axioms exists_joint_rectangle_control
#print axioms positive_controlled_rectangle_fragment
#print axioms exists_controlled_witness_bank
#print axioms exists_rectangle_measure_test_bank
#print axioms measureReal_eval_distance_le
end InvariantsUniversality.Transport.SharpRepair

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {Z : Type*} [MeasurableSpace Z]

private noncomputable def rescaleKernel (c : ℝ≥0∞) (K : Kernel Z Z) : Kernel Z Z where
  toFun z := c • K z
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact measurable_const.mul (K.measurable_coe hA)

private theorem rescaleKernel_apply (c : ℝ≥0∞) (K : Kernel Z Z) (z : Z) :
    rescaleKernel c K z = c • K z := rfl

private noncomputable def powerWeight (n : ℕ) : ℝ≥0∞ := (1/2)^(n+1)

private theorem powerWeight_ne_zero (n : ℕ) : powerWeight n ≠ 0 :=
  pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨by simp,by simp⟩)

private theorem sum_powerWeight : ∑' n : ℕ, powerWeight n = 1 := by
  simp_rw [powerWeight,pow_succ]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
  norm_num
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

noncomputable def geometricTransition (K : Kernel Z Z) : Kernel Z Z :=
  Kernel.sum (fun n : ℕ => rescaleKernel (powerWeight n) (K^n))

private theorem geometricTransition_eval (K : Kernel Z Z) (z : Z) {A : Set Z}
    (hA : MeasurableSet A) :
    geometricTransition K z A = ∑' n : ℕ, powerWeight n * (K^n) z A := by
  rw [geometricTransition,Kernel.sum_apply,Measure.sum_apply _ hA]
  simp only [rescaleKernel_apply,Measure.smul_apply,smul_eq_mul]

private theorem geometricTransition_null_iff (K : Kernel Z Z) (z : Z) {A : Set Z}
    (hA : MeasurableSet A) :
    geometricTransition K z A = 0 ↔ ∀ n : ℕ, (K^n) z A = 0 := by
  rw [geometricTransition_eval K z hA,ENNReal.tsum_eq_zero]
  exact forall_congr' (fun n => by simp [powerWeight_ne_zero n])

theorem original_power_ac_geometric (K : Kernel Z Z) (n : ℕ) (z : Z) :
    (K^n) z ≪ geometricTransition K z := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  exact (geometricTransition_null_iff K z hA).mp h0 n

private theorem Kernel_pow_probability (K : Kernel Z Z) [IsMarkovKernel K] (n : ℕ) (z : Z) :
    (K^n) z univ = 1 := by
  induction n with
  | zero => change Kernel.id z univ = 1; simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral K n z MeasurableSet.univ]
    simp [ih]

theorem geometricTransition_markov (K : Kernel Z Z) [IsMarkovKernel K] :
    IsMarkovKernel (geometricTransition K) where
  isProbabilityMeasure z := ⟨by
    rw [geometricTransition_eval K z MeasurableSet.univ]
    simp only [Kernel_pow_probability,mul_one,sum_powerWeight]⟩

private theorem stationary_original_power (K : Kernel Z Z) (r : Measure Z)
    (hStat : K ∘ₘ r = r) (n : ℕ) :
    (K^n) ∘ₘ r = r := by
  induction n with
  | zero => change Kernel.id ∘ₘ r = r; simp
  | succ n ih =>
    rw [Kernel.pow_add,pow_one,← Measure.comp_assoc,hStat,ih]

theorem stationary_geometricTransition (K : Kernel Z Z) (r : Measure Z)
    (hStat : K ∘ₘ r = r) : geometricTransition K ∘ₘ r = r := by
  apply Measure.ext
  intro A hA
  rw [Measure.bind_apply hA (geometricTransition K).aemeasurable]
  simp_rw [geometricTransition_eval K _ hA]
  rw [lintegral_tsum]
  · have he (n : ℕ) : ∫⁻ z, powerWeight n * (K^n) z A ∂r = powerWeight n * r A := by
      rw [lintegral_const_mul'' _ ((K^n).measurable_coe hA).aemeasurable,
        ← Measure.bind_apply hA ((K^n).aemeasurable),stationary_original_power K r hStat]
    simp_rw [he,ENNReal.tsum_mul_right,sum_powerWeight,one_mul]
  · exact fun n => (measurable_const.mul ((K^n).measurable_coe hA)).aemeasurable

/-- A geometric mixture of all powers is pointwise closed under
arbitrary finite lags in measure class. -/
theorem geometricTransition_comp_ac (K : Kernel Z Z) (z : Z) :
    (geometricTransition K ∘ₖ geometricTransition K) z ≪ geometricTransition K z := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  let L := geometricTransition K
  have hP := (geometricTransition_null_iff K z hA).mp h0
  have hInner : ∀ n : ℕ, ∫⁻ y, L y A ∂((K^n) z) = 0 := by
    intro n
    change ∫⁻ y, geometricTransition K y A ∂((K^n) z) = 0
    simp_rw [geometricTransition_eval K _ hA]
    rw [lintegral_tsum]
    · have he (m : ℕ) : ∫⁻ y, powerWeight m * (K^m) y A ∂((K^n) z) = 0 := by
        rw [lintegral_const_mul'' _ ((K^m).measurable_coe hA).aemeasurable,
          ← Kernel.pow_add_apply_eq_lintegral K n m z hA,hP (n+m),mul_zero]
      simp_rw [he,tsum_zero]
    · exact fun m => (measurable_const.mul ((K^m).measurable_coe hA)).aemeasurable
  change (L ∘ₖ L) z A = 0
  rw [Kernel.comp_apply' _ _ _ hA]
  change ∫⁻ y, L y A ∂Kernel.sum (fun n : ℕ => rescaleKernel (powerWeight n) (K^n)) z = 0
  rw [Kernel.sum_apply,lintegral_sum_measure]
  simp_rw [rescaleKernel_apply,lintegral_smul_measure,smul_eq_mul,hInner,mul_zero,tsum_zero]

theorem geometricTransition_power_ac (K : Kernel Z Z) (n : ℕ) (z : Z) :
    (geometricTransition K ^ n) z ≪ geometricTransition K z := by
  let L := geometricTransition K
  induction n generalizing z with
  | zero => simpa only [pow_zero] using original_power_ac_geometric K 0 z
  | succ n ih =>
    apply Measure.AbsolutelyContinuous.mk
    intro A hA h0
    have he := geometricTransition_comp_ac K z h0
    rw [Kernel.comp_apply' _ _ _ hA] at he
    have hAe := (lintegral_eq_zero_iff ((L.measurable_coe hA))).mp he
    have hAe' : ∀ᵐ y ∂(L^n) z, L y A = 0 := (ih z).ae_le hAe
    rw [Kernel.pow_succ_apply_eq_lintegral L n z hA]
    exact (lintegral_eq_zero_iff (L.measurable_coe hA)).mpr hAe'


private noncomputable def applyKernel (K : Kernel Z Z) (f : Z → ℝ≥0∞) (z : Z) :=
  ∫⁻ w, f w ∂K z

private theorem applyKernel_measurable (K : Kernel Z Z) {f : Z → ℝ≥0∞}
    (hf : Measurable f) : Measurable (applyKernel K f) := hf.lintegral_kernel

private noncomputable def pairKernelTest (r : Measure Z) (K : Kernel Z Z) (f g : Z → ℝ≥0∞) :=
  ∫⁻ z, f z * applyKernel K g z ∂r

private theorem pairKernelTest_pair_integral (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsFiniteKernel K] {f g : Z → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    pairKernelTest r K f g = ∫⁻ w : Z × Z, f w.1 * g w.2 ∂(r ⊗ₘ K) := by
  rw [Measure.lintegral_compProd (show Measurable (fun w : Z × Z => f w.1 * g w.2) from
    (hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  unfold pairKernelTest applyKernel
  apply lintegral_congr
  intro z
  exact (lintegral_const_mul'' _ hg.aemeasurable).symm

private theorem pairKernelTest_symmetric_seed (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsFiniteKernel K]
    (hSym : (r ⊗ₘ K).map Prod.swap = r ⊗ₘ K)
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    pairKernelTest r K f g = pairKernelTest r K g f := by
  rw [pairKernelTest_pair_integral r K hf hg,pairKernelTest_pair_integral r K hg hf]
  conv_lhs => rw [← hSym]
  rw [lintegral_map (show Measurable (fun w : Z × Z => f w.1 * g w.2) from
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_swap]
  simp only [Prod.fst_swap,Prod.snd_swap,mul_comm]

private theorem pairKernelTest_identity (r : Measure Z) (f g : Z → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    pairKernelTest r Kernel.id f g = pairKernelTest r Kernel.id g f := by
  unfold pairKernelTest applyKernel
  simp only [Kernel.id_apply,lintegral_dirac' _ hf,lintegral_dirac' _ hg,mul_comm]

private theorem applyKernel_pow_succ (K : Kernel Z Z) (n : ℕ)
    (f : Z → ℝ≥0∞) (hf : Measurable f) :
    applyKernel (K^(n+1)) f = applyKernel K (applyKernel (K^n) f) := by
  funext z
  rw [pow_succ]
  exact Kernel.lintegral_comp _ _ _ hf

private theorem applyKernel_pow_succ' (K : Kernel Z Z) (n : ℕ)
    (f : Z → ℝ≥0∞) (hf : Measurable f) :
    applyKernel (K^(n+1)) f = applyKernel (K^n) (applyKernel K f) := by
  funext z
  rw [pow_succ']
  exact Kernel.lintegral_comp _ _ _ hf

private theorem pairKernelTest_symmetric_power (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsFiniteKernel K] (hSym : (r ⊗ₘ K).map Prod.swap = r ⊗ₘ K)
    (n : ℕ) (f g : Z → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    pairKernelTest r (K^n) f g = pairKernelTest r (K^n) g f := by
  induction n generalizing f g with
  | zero => exact pairKernelTest_identity r f g hf hg
  | succ n ih =>
    calc
      _ = pairKernelTest r K f (applyKernel (K^n) g) := by
        unfold pairKernelTest
        rw [applyKernel_pow_succ K n g hg]
      _ = pairKernelTest r K (applyKernel (K^n) g) f :=
        pairKernelTest_symmetric_seed r K hSym hf (applyKernel_measurable _ hg)
      _ = pairKernelTest r (K^n) (applyKernel K f) g := by
        unfold pairKernelTest
        apply lintegral_congr
        intro z
        exact mul_comm _ _
      _ = pairKernelTest r (K^n) g (applyKernel K f) := ih _ _ (applyKernel_measurable _ hf) hg
      _ = _ := by
        unfold pairKernelTest
        rw [applyKernel_pow_succ' K n f hf]

private theorem pairKernelTest_rectangle (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsFiniteKernel K] {A B : Set Z}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairKernelTest r K (A.indicator 1) (B.indicator 1) = (r ⊗ₘ K) (A ×ˢ B) := by
  have hAm : Measurable (A.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator hA
  have hBm : Measurable (B.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator hB
  rw [pairKernelTest_pair_integral r K hAm hBm]
  simp_rw [← Set.indicator_prod_one]
  exact lintegral_indicator_one (hA.prod hB)

theorem stationary_power_reverse_symmetry (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsMarkovKernel K] (hSym : (r ⊗ₘ K).map Prod.swap = r ⊗ₘ K) (n : ℕ) :
    (r ⊗ₘ (K^n)).map Prod.swap = r ⊗ₘ (K^n) := by
  let _ : IsMarkovKernel (K^n) := ⟨fun z => ⟨Kernel_pow_probability K n z⟩⟩
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB),preimage_swap_prod,
    ← pairKernelTest_rectangle r (K^n) hB hA,← pairKernelTest_rectangle r (K^n) hA hB]
  exact pairKernelTest_symmetric_power r K hSym n _ _
    (measurable_const.indicator hB) (measurable_const.indicator hA)

theorem stationary_geometric_reverse_symmetry (r : Measure Z) [IsFiniteMeasure r]
    (K : Kernel Z Z) [IsMarkovKernel K] (hSym : (r ⊗ₘ K).map Prod.swap = r ⊗ₘ K) :
    (r ⊗ₘ geometricTransition K).map Prod.swap = r ⊗ₘ geometricTransition K := by
  let _ := geometricTransition_markov K
  let _ (n : ℕ) : IsMarkovKernel (K^n) := ⟨fun z => ⟨Kernel_pow_probability K n z⟩⟩
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB),preimage_swap_prod,
    Measure.compProd_apply_prod hB hA,Measure.compProd_apply_prod hA hB]
  simp_rw [geometricTransition_eval K _ hA,geometricTransition_eval K _ hB]
  rw [lintegral_tsum,lintegral_tsum]
  · apply tsum_congr
    intro n
    have he := congrArg (fun (p : Measure (Z × Z)) => p (A ×ˢ B)) (stationary_power_reverse_symmetry r K hSym n)
    change (r ⊗ₘ (K^n)).map Prod.swap (A ×ˢ B) = (r ⊗ₘ (K^n)) (A ×ˢ B) at he
    rw [Measure.map_apply measurable_swap (hA.prod hB),preimage_swap_prod,
      Measure.compProd_apply_prod hB hA,Measure.compProd_apply_prod hA hB] at he
    rw [lintegral_const_mul'' _ ((K^n).measurable_coe hA).aemeasurable,
      lintegral_const_mul'' _ ((K^n).measurable_coe hB).aemeasurable,he]
  · exact fun n => (measurable_const.mul ((K^n).measurable_coe hB)).aemeasurable
  · exact fun n => (measurable_const.mul ((K^n).measurable_coe hA)).aemeasurable


private def geodesicDiag (z : Z) := (z,z)

private theorem measurable_geodesicDiag : Measurable (geodesicDiag (Z:=Z)) :=
  measurable_id.prodMk measurable_id

noncomputable def symmetricControlSeed (T : Measure (Z × Z)) (B : Measure Z) : Measure (Z × Z) :=
  T + (T.map Prod.swap) + (B.map geodesicDiag)

theorem symmetricControlSeed_edges (T : Measure (Z × Z)) (B : Measure Z) :
    T ≤ symmetricControlSeed T B := by
  intro A
  simp only [symmetricControlSeed,Measure.add_apply]
  exact le_add_right (le_add_right le_rfl)

theorem symmetricControlSeed_vertices (T : Measure (Z × Z)) (B : Measure Z) :
    B ≤ (symmetricControlSeed T B).fst := by
  have h : B.map geodesicDiag ≤ symmetricControlSeed T B := by
    intro A
    simp [symmetricControlSeed]
  have he : (B.map geodesicDiag).fst = B := by
    change (B.map geodesicDiag).map Prod.fst = B
    rw [Measure.map_map measurable_fst measurable_geodesicDiag]
    exact Measure.map_id
  have h' := Measure.fst_mono h
  simpa only [he] using h'

theorem symmetricControlSeed_symm (T : Measure (Z × Z)) (B : Measure Z) :
    (symmetricControlSeed T B).map Prod.swap = symmetricControlSeed T B := by
  simp_rw [symmetricControlSeed,Measure.map_add _ _ measurable_swap,
    Measure.map_map measurable_swap measurable_swap,
    Measure.map_map measurable_swap measurable_geodesicDiag]
  change T.map Prod.swap + T.map id + B.map geodesicDiag =
    T + T.map Prod.swap + B.map geodesicDiag
  rw [Measure.map_id,add_comm (T.map Prod.swap) T]

theorem symmetricControlSeed_finite (T : Measure (Z × Z)) (B : Measure Z)
    [IsFiniteMeasure T] [IsFiniteMeasure B] : IsFiniteMeasure (symmetricControlSeed T B) := by
  unfold symmetricControlSeed
  infer_instance

/-- Fixed finite reversible pair control containing the initial edge
law in measure class and all retained vertex budgets. Every finite
lag of the selected transition is pairwise controlled, in either
orientation. -/
theorem exists_reversible_geometric_control [StandardBorelSpace Z] [Nonempty Z]
    (T : Measure (Z × Z)) (B : Measure Z) [IsFiniteMeasure T] [IsFiniteMeasure B] :
    ∃ (r : Measure Z) (_ : IsFiniteMeasure r) (L : Kernel Z Z) (_ : IsMarkovKernel L),
      let C := r ⊗ₘ L
      B ≤ r ∧ T ≪ C ∧ C.fst = r ∧ C.snd = r ∧ C.map Prod.swap = C ∧
      ∀ n z, (L^n) z ≪ L z := by
  let F := symmetricControlSeed T B
  let _ : IsFiniteMeasure F := symmetricControlSeed_finite T B
  let r := F.fst
  let K := F.condKernel
  let L := geometricTransition K
  let _ : IsMarkovKernel L := geometricTransition_markov K
  have hF : r ⊗ₘ K = F := F.disintegrate K
  have hSym : (r ⊗ₘ K).map Prod.swap = r ⊗ₘ K := by rw [hF]; exact symmetricControlSeed_symm T B
  have hR : F.snd = F.fst := by
    apply Measure.ext
    intro s hs
    have hFS : F.map Prod.swap = F := symmetricControlSeed_symm T B
    conv_rhs => rw [← hFS]
    rw [Measure.fst_apply hs,Measure.map_apply measurable_swap (measurable_fst hs),Measure.snd_apply hs]
    rfl
  have hStat : K ∘ₘ r = r := by
    rw [← Measure.snd_compProd,hF]
    exact hR
  have hT : T ≪ r ⊗ₘ L := by
    apply (Measure.absolutelyContinuous_of_le (symmetricControlSeed_edges T B)).trans
    change F ≪ r ⊗ₘ L
    rw [← hF]
    apply Measure.AbsolutelyContinuous.compProd_right
    exact ae_of_all _ (fun z => by simpa only [pow_one] using original_power_ac_geometric K 1 z)
  refine ⟨r,inferInstance,L,geometricTransition_markov K,symmetricControlSeed_vertices T B,
    hT,Measure.fst_compProd r L,?_,stationary_geometric_reverse_symmetry r K hSym,
    geometricTransition_power_ac K⟩
  rw [Measure.snd_compProd,stationary_geometricTransition K r hStat]

#print axioms exists_reversible_geometric_control
#print axioms stationary_power_reverse_symmetry
#print axioms stationary_geometric_reverse_symmetry
#print axioms geometricTransition_markov
#print axioms stationary_geometricTransition
#print axioms geometricTransition_power_ac

section SingleControlSeed
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [TopologicalSpace Y]
    [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y]

private theorem exists_compact_borel_drain (F : Measure (X × Y)) [IsFiniteMeasure F]
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    ∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ D) ∧ F (D \ ⋃ n, K n) = 0 := by
  have h (n : ℕ) : ∃ K, K ⊆ D ∧ IsCompact K ∧ F (D \ K) < ((n+1 : ℕ) : ℝ≥0∞)⁻¹ :=
    hD.exists_isCompact_sdiff_lt (μ:=F) (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.mpr (by simp))
  choose K hK hKc hN using h
  refine ⟨K,fun n => ⟨hKc n,hK n⟩,?_⟩
  by_contra hn
  have hP := pos_iff_ne_zero.2 hn
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hP.ne'
  have ht := measure_mono (μ:=F) (show D \ ⋃ k, K k ⊆ D \ K n from
    fun z hz => ⟨hz.1,fun hz' => hz.2 (Set.mem_iUnion.mpr ⟨n,hz'⟩)⟩)
  have hle : ((↑(n+1) : ℝ≥0∞))⁻¹ ≤ ((↑n : ℝ≥0∞))⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
  exact (not_lt_of_ge ht) ((hN n).trans (hle.trans_lt hn))

set_option maxHeartbeats 2000000 in
theorem exists_single_analytic_control_seed (S : Set (X × Y)) (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π₀ : Measure (X × Y)) [IsFiniteMeasure π₀] (hπ₀ : ∀ᵐ z ∂π₀, z ∈ S) :
    ∃ (r : Measure (TaggedNode X Y)) (_ : IsFiniteMeasure r)
      (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) (_ : IsMarkovKernel L)
      (D : Set (X × Y)),
      let F := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
      let C := F.restrict D
      (∀ z, (L ∘ₖ L) z ≪ L z) ∧ (∀ z, Kernel.id z ≪ L z) ∧
      (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L ∧ L ∘ₘ r = r ∧
      MeasurableSet D ∧ D ⊆ S ∧ F (S \ D) = 0 ∧ IsFiniteMeasure C ∧ π₀ ≪ C ∧
      (∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧ C (⋃ n, K n)ᶜ = 0) ∧
      (∀ (p : Measure (X × Y)) [IsFiniteMeasure p], p.fst ≪ μ → p.snd ≪ ν →
        (∀ᵐ z ∂p, z ∈ S) → ∀ (U : Set X) (V : Set Y), MeasurableSet U → MeasurableSet V →
        C (U ×ˢ V) = 0 → p (U ×ˢ V) = 0) := by
  classical
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  let _ : Nonempty (TaggedNode X Y) := ⟨(false,x₀,y₀)⟩
  obtain ⟨T,hTF,hπ₀T,hTS,hTa⟩ := exists_joint_rectangle_control S μ ν π₀ hπ₀
  let _ := hTF
  let τ := T.map (forwardTag x₀ y₀)
  let _ := T.isFiniteMeasure_map (forwardTag x₀ y₀)
  let B : Measure (TaggedNode X Y) := μ.map (fun x => (false,x,y₀)) + ν.map (fun y => (true,x₀,y))
  let _ := μ.isFiniteMeasure_map (fun x => (false,x,y₀))
  let _ := ν.isFiniteMeasure_map (fun y => (true,x₀,y))
  let _ : IsFiniteMeasure B := by unfold B; infer_instance
  obtain ⟨r,hrF,L,hLM,_,hτ,_,hSnd,hSym,hP⟩ := exists_reversible_geometric_control τ B
  let _ := hrF
  let _ := hLM
  let F := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
  let _ : IsFiniteMeasure F := by
    change IsFiniteMeasure ((r ⊗ₘ L).restrict (range (forwardTag x₀ y₀)) |>.map controlledForwardRead)
    infer_instance
  have hTF' : T ≪ F := (physical_control_iff_tagged_control x₀ y₀ (r ⊗ₘ L) T).2 hτ
  obtain ⟨D,E,hD,_,hDS,hSE,hED⟩ := analytic_borel_core F hS
  have hSD : F (S \ D) = 0 := measure_mono_null (s:=S \ D) (t:=E \ D) (fun _ h => ⟨hSE h.1,h.2⟩) hED
  let C := F.restrict D
  have hTC : T ≪ C := by
    have hN : ∀ᵐ z ∂T, z ∉ S \ D := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hTF' hSD
    have he : ∀ᵐ z ∂T, z ∈ D := by
      filter_upwards [hTS,hN] with z hz hn
      exact Classical.byContradiction (fun hh => hn ⟨hz,hh⟩)
    have h := hTF'.restrict D
    rwa [Measure.restrict_eq_self_of_ae_mem he] at h
  have hLag (z : TaggedNode X Y) : (L ∘ₖ L) z ≪ L z := by
    change (L * L) z ≪ L z
    simpa only [pow_two] using hP 2 z
  have hDiag (z : TaggedNode X Y) : Kernel.id z ≪ L z := by
    change (1 : Kernel _ _) z ≪ L z
    simpa only [pow_zero] using hP 0 z
  have hStat : L ∘ₘ r = r := by rw [← Measure.snd_compProd,hSnd]
  obtain ⟨K,hK,hKF⟩ := exists_compact_borel_drain F hD
  refine ⟨r,hrF,L,hLM,D,hLag,hDiag,hSym,hStat,hD,hDS,hSD,inferInstance,
    (Measure.absolutelyContinuous_of_le hπ₀T).trans hTC,⟨K,fun n => ⟨(hK n).1,(hK n).2.trans hDS⟩,?_⟩,?_⟩
  · have hKm : MeasurableSet (⋃ n, K n) := MeasurableSet.iUnion (fun n => (hK n).1.measurableSet)
    change (F.restrict D) (⋃ n, K n)ᶜ = 0
    rw [Measure.restrict_apply hKm.compl]
    rwa [inter_comm]
  · intro p hp hpx hpy hpS U V hU hV hz
    exact hTa p hpx hpy hpS U V hU hV (hTC hz)

end SingleControlSeed
#print axioms exists_single_analytic_control_seed

end InvariantsUniversality.Transport.SharpRepair
