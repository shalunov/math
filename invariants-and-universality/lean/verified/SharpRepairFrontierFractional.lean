module
public import SharpRepairPhysicalAccount
public import SharpRepairFrontierSharp
import all SharpRepairPhysicalAccount
public import Mathlib.Tactic.Linarith

public section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def truncatePhysicalBank (B : PhysicalPathBank X Y) (k : ℕ) : PhysicalPathBank X Y :=
  fun n => if n ≤ k then B n else 0

theorem truncatePhysicalBank_le (B : PhysicalPathBank X Y) (k n : ℕ) :
    truncatePhysicalBank B k n ≤ B n := by
  unfold truncatePhysicalBank
  split_ifs
  · exact le_rfl
  · exact Measure.zero_le _

private theorem sum_measure_mono_local {Z : Type*} [MeasurableSpace Z] {F G : ℕ → Measure Z}
    (h : ∀ n, F n ≤ G n) : Measure.sum F ≤ Measure.sum G := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact ENNReal.tsum_le_tsum (fun n => h n s)

theorem physicalBank_monotone {B C : PhysicalPathBank X Y} (h : ∀ n, B n ≤ C n) :
    pathStartLaw B ≤ pathStartLaw C ∧ pathEndLaw B ≤ pathEndLaw C ∧
      pathBackwardLaw B ≤ pathBackwardLaw C ∧ pathForwardLaw B ≤ pathForwardLaw C := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [pathStartLaw,pathStartLaw]
    exact sum_measure_mono_local (fun n => Measure.map_mono (h n)
      ((measurable_pi_apply 0).comp measurable_fst))
  · rw [pathEndLaw,pathEndLaw]
    exact sum_measure_mono_local (fun n => Measure.map_mono (h n)
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
  · rw [pathBackwardLaw,pathBackwardLaw]
    apply sum_measure_mono_local
    intro n
    exact Finset.sum_le_sum (fun i _ => Measure.map_mono (h n) (((measurable_pi_apply i.succ).comp measurable_fst).prodMk
      ((measurable_pi_apply i.castSucc).comp measurable_snd)))
  · rw [pathForwardLaw,pathForwardLaw]
    apply sum_measure_mono_local
    intro n
    exact Finset.sum_le_sum (fun i _ => Measure.map_mono (h n) (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))

theorem truncatePhysicalBank_mass (B : PhysicalPathBank X Y) (k : ℕ) :
    pathStartLaw B univ = pathStartLaw (truncatePhysicalBank B k) univ +
      (∑' n : ℕ, if k < n then B n univ else 0) := by
  rw [pathBank_start_mass,pathBank_start_mass]
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  by_cases hn : n ≤ k
  · simp [truncatePhysicalBank,hn,not_lt_of_ge hn]
  · simp [truncatePhysicalBank,hn,lt_of_not_ge hn]

section RetainedActualPaths

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- The physical input to a deterministic realization, before any
fractional flip. Every back-edge occurrence is still paid from the old
physical law, and no mass is asserted merely from a projection. -/
theorem actual_retained_cutoff_paths_from_finite_laws {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (π σ : Measure (X × Y)) [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hπX : π.fst ≤ a) (hπY : π.snd ≤ b) (hσX : σ.fst ≤ a) (hσY : σ.snd ≤ b)
    (hπ : ∀ᵐ z ∂π, z ∈ S) (hσ : ∀ᵐ z ∂σ, z ∈ S) (k : ℕ) :
    ∃ C : PhysicalPathBank X Y,
      (∀ n, k < n → C n = 0) ∧
      pathStartLaw C ≤ a - π.fst ∧ pathEndLaw C ≤ b - π.snd ∧
      pathBackwardLaw C ≤ π ∧
      (∀ n, ∀ i : Fin n, (C n).map (fun w => (w.1 i.succ,w.2 i.castSucc)) ≤ π) ∧
      (∀ n, ∀ᵐ w ∂C n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n w) ∧
        IsShortcutFree (fun x y => (x,y) ∈ S) (rawWord n w)) ∧
      σ univ - π univ ≤ pathStartLaw C univ + π univ / (k+1 : ℕ) := by
  obtain ⟨B,hMass,hStart,hEnd,hBack,_,hAlt,hTail,_⟩ := physical_sharp_repair_account
    S hS x₀ y₀ σ π a b hσX hσY hπX hπY hσ hπ
  let C := truncatePhysicalBank B k
  have hc := physicalBank_monotone (truncatePhysicalBank_le B k)
  have hCb := hc.2.2.1.trans hBack
  refine ⟨C,fun n hn => by simp [C,truncatePhysicalBank,not_le_of_gt hn],
    hc.1.trans hStart,hc.2.1.trans hEnd,hCb,?_,?_,?_⟩
  · intro n i
    apply le_trans _ hCb
    rw [pathBackwardLaw]
    refine le_trans ?_ (Measure.le_sum (fun j => ∑ i : Fin j, (C j).map ((fun w => (w.1 i.succ,w.2 i.castSucc)))) n)
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum (fun j _ => zero_le (a := (Measure.map ((fun w => (w.1 j.succ,w.2 j.castSucc))) (C n)) s))
      (Finset.mem_univ i)
  · intro n
    exact (hAlt n).filter_mono (Measure.absolutelyContinuous_of_le (truncatePhysicalBank_le B k n)).ae_le
  · rw [← hMass,truncatePhysicalBank_mass]
    have h := hTail k
    gcongr

end RetainedActualPaths

#print axioms actual_retained_cutoff_paths_from_finite_laws


section FixedOptimization
variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

structure PhysicalFeasiblePlan (a : Measure X) (b : Measure Y) (S : Set (X × Y)) where
  law : Measure (X × Y)
  first : law.fst ≤ a
  second : law.snd ≤ b
  carried : ∀ᵐ z ∂law, z ∈ S

instance physicalSubplanFinite {a : Measure X} [IsFiniteMeasure a] {b : Measure Y}
    {S : Set (X × Y)} (P : PhysicalFeasiblePlan a b S) : IsFiniteMeasure P.law := by
  constructor
  have h := P.first univ
  rw [Measure.fst_univ] at h
  exact h.trans_lt (measure_lt_top a _)

structure PhysicalRepairStep {a : Measure X} {b : Measure Y} {S : Set (X × Y)}
    (P T : PhysicalFeasiblePlan a b S) where
  out : PhysicalFeasiblePlan a b S
  bank : PhysicalPathBank X Y
  physical : out.law = flipPhysicalPaths P.law bank
  back : pathBackwardLaw bank ≤ P.law
  startFits : pathStartLaw bank ≤ a - P.law.fst
  endFits : pathEndLaw bank ≤ b - P.law.snd
  gain : pathStartLaw bank univ = T.law univ - P.law univ
  cap : ∀ n : ℕ, physicalRepairDepth S < (n : ℝ≥0∞) → bank n = 0
  support : ∀ᵐ z ∂pathForwardLaw bank, z ∈ S
  mass : out.law univ = P.law univ + pathStartLaw bank univ

noncomputable def physicalRepairStep {a : Measure X} {b : Measure Y} [IsFiniteMeasure a] [IsFiniteMeasure b]
    {S : Set (X × Y)} (hS : AnalyticSet S) (x₀ : X) (y₀ : Y)
    (P T : PhysicalFeasiblePlan a b S) : PhysicalRepairStep P T :=
  let h := physical_sharp_repair_account S hS x₀ y₀ T.law P.law a b T.first T.second
    P.first P.second T.carried P.carried
  let C := Classical.choose h
  have hData := Classical.choose_spec h
  let rho := flipPhysicalPaths P.law C
  have he := Classical.choose_spec hData.2.2.2.2.2.2.2
  { out := ⟨rho,he.1,he.2.1,he.2.2.1⟩
    bank := C
    physical := rfl
    back := hData.2.2.2.1
    startFits := hData.2.1
    endFits := hData.2.2.1
    gain := hData.1
    cap := hData.2.2.2.2.1
    support := by
      rw [pathForwardLaw,Measure.ae_sum_iff]
      intro n
      rw [← Measure.sum_fintype,Measure.ae_sum_iff]
      intro i
      have hF : ∀ᵐ w ∂C n, pathFwd n i w ∈ S := (hData.2.2.2.2.2.1 n).mono
        (fun w hw => hw.1.2.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
      let _ := pathBank_isFinite_of_start C
        (isFiniteMeasure_of_le _ hData.2.1) n
      exact ae_map_of_nullMeasurable_local (measurable_pathFwd n i)
        (analytic_nullMeasurableSet _ hS) hF
    mass := he.2.2.2.1.trans (congrArg (P.law univ + ·) hData.1.symm) }

end FixedOptimization

#print axioms physicalRepairStep

section CutoffPhysical

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- A physical cutoff flip on any analytic relation, without assuming
finite depth or the existence of a globally maximizing comparison law. -/
theorem physical_cutoff_path_flip {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P T : PhysicalFeasiblePlan a b S) (k : ℕ)
    (hTW : P.law univ ≤ T.law univ) :
    ∃ Q : PhysicalFeasiblePlan a b S,
      P.law univ ≤ Q.law univ ∧ T.law univ ≤ Q.law univ + P.law univ / (k+1 : ℕ) ∧
      (Q.law.toSignedMeasure - P.law.toSignedMeasure).totalVariation univ ≤
        (2 * (k : ℝ≥0∞) + 1) * (Q.law univ - P.law univ) := by
  let E := physicalRepairStep hS x₀ y₀ P T
  let C := truncatePhysicalBank E.bank k
  have hMono := physicalBank_monotone (truncatePhysicalBank_le E.bank k)
  have hAc (n : ℕ) (hn : (k : ℝ≥0∞) < (n : ℝ≥0∞)) : C n = 0 := by
    have hh : k < n := by exact_mod_cast hn
    simp [C,truncatePhysicalBank,not_le_of_gt hh]
  obtain ⟨_,hPA,hPB,hs,mQ,hVar⟩ := flipPhysicalPaths_certificate P.law C a b
    (hMono.2.2.1.trans E.back)
    (hMono.1.trans E.startFits) (hMono.2.1.trans E.endFits)
    P.first P.second (fun x y => (x,y) ∈ S) P.carried (ae_mono hMono.2.2.2 E.support) k hAc
  let Q : PhysicalFeasiblePlan a b S := ⟨flipPhysicalPaths P.law C,hPA,hPB,hs⟩
  have hmQ : Q.law univ = P.law univ + pathStartLaw C univ := mQ
  have hMass := truncatePhysicalBank_mass E.bank k
  have hg := E.gain
  have hTail : (∑' n : ℕ, if k < n then E.bank n univ else 0) ≤ P.law univ / (k+1 : ℕ) := by
    apply (pathBank_tail_mass E.bank k).trans
    have h := E.back univ
    gcongr
  refine ⟨Q,?_,?_,?_⟩
  · rw [hmQ]
    exact le_add_right le_rfl
  · calc
      T.law univ = P.law univ + pathStartLaw E.bank univ := by rw [hg,add_comm,tsub_add_cancel_of_le hTW]
      _ = Q.law univ + (∑' n : ℕ, if k < n then E.bank n univ else 0) := by rw [hMass,hmQ,add_assoc]
      _ ≤ _ := by gcongr
  · have hδ : Q.law univ - P.law univ = pathStartLaw C univ := by
      rw [hmQ,add_comm,ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    rw [hδ]
    apply hVar.trans
    calc
      _ ≤ pathStartLaw C univ + 2*((k : ℝ≥0∞) * pathStartLaw C univ) := by gcongr; exact min_le_left _ _
      _ = _ := by ring

end CutoffPhysical

#print axioms physical_cutoff_path_flip

noncomputable def physicalFrontierFraction (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / ((k : ℝ) + 2)

theorem physical_frontier_threshold_lt (k : ℕ) {m v : ℝ}
    (h : m < physicalFrontierFraction k * v) :
    physicalFrontierFraction k * v + m / ((k : ℝ) + 1) < v := by
  have hp : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have he : physicalFrontierFraction k * v +
      (physicalFrontierFraction k * v) / ((k : ℝ) + 1) = v := by
    unfold physicalFrontierFraction
    field_simp
    ring
  exact (add_lt_add_right (div_lt_div_of_pos_right h hp) (physicalFrontierFraction k * v)).trans_eq he

section FractionalFrontier

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- Every initial fractional subplan reaches the printed plateau
fraction at physical variation cost at most 2k+1 per unit gain.
Neither finite depth nor attainment of the original supremum is used. -/
theorem physical_fractional_frontier_lower {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P : PhysicalFeasiblePlan a b S) (k : ℕ) :
    let v := ⨆ Q : PhysicalFeasiblePlan a b S, Q.law univ
    ∃ Q : PhysicalFeasiblePlan a b S,
      P.law univ ≤ Q.law univ ∧
      physicalFrontierFraction k * v.toReal ≤ Q.law.real univ ∧
      (Q.law.toSignedMeasure - P.law.toSignedMeasure).totalVariation univ ≤
        (2 * (k : ℝ≥0∞) + 1) * (Q.law univ - P.law univ) := by
  intro v
  let m := P.law.real univ
  let t := physicalFrontierFraction k * v.toReal
  have hv : v ≠ ⊤ := ne_top_of_lt ((iSup_le fun Q : PhysicalFeasiblePlan a b S => by
    have h := Q.first univ
    rwa [Measure.fst_univ] at h).trans_lt (measure_lt_top a univ))
  by_cases hm : t ≤ m
  · exact ⟨P,le_rfl,hm,by simp [SignedMeasure.totalVariation_zero]⟩
  have hm' : m < t := lt_of_not_ge hm
  let u := t + m / ((k : ℝ) + 1)
  have hu : u < v.toReal := physical_frontier_threshold_lt k hm'
  have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have hFrac : 0 ≤ physicalFrontierFraction k := by unfold physicalFrontierFraction; positivity
  have hu₀ : 0 ≤ u := by
    unfold u t
    positivity
  have hmU : m ≤ u := hm'.le.trans (le_add_of_nonneg_right (by positivity))
  have hpU : P.law univ ≤ ENNReal.ofReal u := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P.law _) ENNReal.ofReal_ne_top).mp
    simpa only [m,Measure.real_def,ENNReal.toReal_ofReal hu₀] using hmU
  have huv : ENNReal.ofReal u < v := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hv).mp
    simpa only [ENNReal.toReal_ofReal hu₀] using hu
  obtain ⟨T,hT⟩ := (lt_iSup_iff.mp huv)
  obtain ⟨Q,hMQ,hTU,hTV⟩ := physical_cutoff_path_flip hS x₀ y₀ P T k (hpU.trans hT.le)
  have hTu : u < T.law.real univ := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top T.law _)).mpr hT
    simpa only [ENNReal.toReal_ofReal hu₀,Measure.real_def] using h
  have hqFin : Q.law univ + P.law univ / (k+1 : ℕ) ≠ ⊤ := by
    apply (ENNReal.add_lt_top.mpr ⟨measure_lt_top Q.law _,?_⟩).ne
    exact ENNReal.div_lt_top (measure_ne_top P.law _) (by simp)
  have hTQ := ENNReal.toReal_mono hqFin hTU
  rw [ENNReal.toReal_add (measure_ne_top Q.law _)
    (ENNReal.div_lt_top (measure_ne_top P.law _) (by simp)).ne,ENNReal.toReal_div,
    ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one] at hTQ
  change T.law.real univ ≤ Q.law.real univ + m / ((k : ℝ)+1) at hTQ
  refine ⟨Q,hMQ,?_,hTV⟩
  change t ≤ Q.law.real univ
  exact (lt_of_add_lt_add_right (hTu.trans_le hTQ)).le

end FractionalFrontier

#print axioms physical_fractional_frontier_lower

end InvariantsUniversality.Transport.SharpRepair


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

/-- Printed fractional lower arm, including the empty-space case,
with original finite source and target laws and real price. -/
theorem printed_analytic_subplan_frontier {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]
    {a : Measure X} {b : Measure Y} [IsFiniteMeasure a] [IsFiniteMeasure b]
    {S : Set (X × Y)} (hS : AnalyticSet S) (P : PhysicalFeasiblePlan a b S)
    (L : ℝ) (hL : 1 ≤ L) :
    let k := ⌊(L-1)/2⌋₊
    let v := (⨆ Q : PhysicalFeasiblePlan a b S, Q.law univ).toReal
    ∃ Q : PhysicalFeasiblePlan a b S,
      max (P.law.real univ) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤ Q.law.real univ ∧
      (Q.law.toSignedMeasure-P.law.toSignedMeasure).totalVariation.real univ ≤
        L*(Q.law.real univ-P.law.real univ) := by
  classical
  intro k v
  have emp (he : (univ : Set (X × Y)) = ∅) :
      ∃ Q : PhysicalFeasiblePlan a b S,
        max (P.law.real univ) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤ Q.law.real univ ∧
        (Q.law.toSignedMeasure-P.law.toSignedMeasure).totalVariation.real univ ≤
          L*(Q.law.real univ-P.law.real univ) := by
    refine ⟨P,?_⟩
    simp [v,he,Measure.real,SignedMeasure.totalVariation_zero]
  by_cases hx : Nonempty X
  · by_cases hy : Nonempty Y
    · obtain ⟨Q,hPQ,hQv,hCost⟩ := physical_fractional_frontier_lower hS hx.some hy.some P k
      have hm : P.law.real univ ≤ Q.law.real univ := ENNReal.toReal_mono (measure_ne_top _ _) hPQ
      have hv : (((k : ℝ)+1)/((k : ℝ)+2))*v ≤ Q.law.real univ := hQv
      refine ⟨Q,max_le hm hv,?_⟩
      have htwo : (2 : ℝ≥0∞) * (k : ℝ≥0∞) ≠ ∞ :=
        ENNReal.mul_ne_top (by simp) (by simp)
      have ht := ENNReal.toReal_mono (show (2*(k : ℝ≥0∞)+1)*(Q.law univ-P.law univ) ≠ ∞ by
        apply ENNReal.mul_ne_top ?_ ?_
        · exact ENNReal.add_ne_top.mpr ⟨htwo,by simp⟩
        · exact ne_top_of_le_ne_top (measure_ne_top Q.law _) tsub_le_self) hCost
      rw [ENNReal.toReal_mul,ENNReal.toReal_add htwo (by simp),ENNReal.toReal_mul,
        ENNReal.toReal_natCast,ENNReal.toReal_sub_of_le hPQ (measure_ne_top Q.law _)] at ht
      have hLen : 2*(k : ℝ)+1 ≤ L := (sharp_frontier_length_bounds L hL).1
      refine ht.trans ?_
      change (((2 : ℝ≥0∞).toReal * (k : ℝ)) + (1 : ℝ≥0∞).toReal) *
        (Q.law.real univ-P.law.real univ) ≤ L*(Q.law.real univ-P.law.real univ)
      simpa using mul_le_mul_of_nonneg_right hLen (sub_nonneg.2 hm)
    · apply emp
      ext p
      exact (hy ⟨p.2⟩).elim
  · apply emp
    ext p
    exact (hx ⟨p.1⟩).elim

#print axioms printed_analytic_subplan_frontier

end InvariantsUniversality.Transport.SharpRepair
