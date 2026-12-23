module
public import SharpRepairAnalyticControlSeed
import all SharpRepairBandPreservingStep
import all SharpRepairParametricBorelAccount
import all SharpRepairPhysicalAccount
import all SharpRepairAnalyticControlSeed
public import Mathlib.Probability.Kernel.Composition.Prod
public import SharpRepairBorelBandMaximizer
public import SharpRepairBorelExactBandCover
import all SharpRepairBorelBandMaximizer

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators
namespace InvariantsUniversality.Transport.SharpRepair

variable {A X Y U : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U]

noncomputable def physicalKernelSubPointwise
    (P Q : Kernel A U) (h : Q ≤ P) (hFin : ∀ a, IsFiniteMeasure (Q a)) :
    Kernel A U :=
  ⟨fun a => P a - Q a,
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      have he (a : A) : (P a-Q a) s = P a s-Q a s := by
        let _ := hFin a
        exact Measure.sub_apply hs (h _)
      simp_rw [he]
      exact (P.measurable_coe hs).sub (Q.measurable_coe hs))⟩

theorem physicalKernelSubPointwise_apply
    (P Q : Kernel A U) (h : Q ≤ P) (hFin : ∀ a, IsFiniteMeasure (Q a)) (a : A) :
    physicalKernelSubPointwise P Q h hFin a = P a-Q a := by
  simp only [physicalKernelSubPointwise,Kernel.coe_mk]

theorem moving_borel_physical_ledger_pointwise_cap
    (S : Set (A × (X × Y))) (C : Kernel A (X × Y))
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (π F D : ℕ → Kernel A (X × Y)) (hπF : ∀ n, IsFiniteKernel (π n))
    (I : A → ℕ → Measure X) (J : A → ℕ → Measure Y)
    (d : A → ℝ≥0∞) (hd : ∀ a, d a ≠ ⊤) (v : A → ℝ≥0∞)
    (hv : ∀ a, v a ≤ α.bound) (hUpper : ∀ a n, π n a univ ≤ v a)
    (hBalance : ∀ a n, π (n+1) a + D n a = π n a + F n a)
    (hFX : ∀ a n, (F n a).fst = I a n + (D n a).fst)
    (hFY : ∀ a n, (F n a).snd = J a n + (D n a).snd)
    (hδ : ∀ a n, π (n+1) a univ = π n a univ + I a n univ)
    (hCost : ∀ a n, (F n a + D n a) univ ≤ (2*d a+1) * I a n univ)
    (hπA : ∀ a n, (π n a).fst ≤ α a) (hπB : ∀ a n, (π n a).snd ≤ β a)
    (hπS : ∀ a, ∀ᵐ z ∂π 0 a, (a,z) ∈ S) (hFS : ∀ a n, ∀ᵐ z ∂F n a, (a,z) ∈ S)
    (hπC : ∀ a, π 0 a ≪ C a) (hFC : ∀ a n, F n a ≪ C a) :
    ∃ ρ : Kernel A (X × Y), ∃ (_ : IsFiniteKernel ρ),
      ∀ a,
      (∀ n, π n a univ ≤ ρ a univ) ∧
      (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, (a,z) ∈ S) ∧ ρ a ≪ C a ∧
      ((ρ a).toSignedMeasure - (π 0 a).toSignedMeasure).totalVariation univ ≤
         (2*d a+1)*(v a-π 0 a univ) := by
  let _ (n : ℕ) := hπF n
  let c (a : A) := 2*d a+1
  have hc (a : A) : c a ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hd a),by simp⟩
  let Fsum := Kernel.sum F
  let Dsum := Kernel.sum D
  let T := π 0 + Fsum
  have hGain (a : A) : (∑' n, I a n univ) ≤ v a-π 0 a univ :=
    physical_path_increment_sum_le (fun n => I a n univ) (fun n => π n a univ)
      (hδ a) (v a) (hUpper a) (measure_ne_top _ _)
  have hCost' (a : A) : (Measure.sum (fun n => F n a) + Measure.sum (fun n => D n a)) univ ≤
      c a*(v a-π 0 a univ) := by
    rw [Measure.sum_add_sum,Measure.sum_apply _ MeasurableSet.univ]
    calc
      _ ≤ ∑' n, c a * I a n univ := ENNReal.tsum_le_tsum (hCost a)
      _ = c a * (∑' n, I a n univ) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hGain a

  have hFiniteF (a : A) : IsFiniteMeasure (Fsum a) := by
    constructor
    rw [show Fsum = _ from rfl,Kernel.sum_apply]
    calc
      _ ≤ (Measure.sum (fun n => F n a) + Measure.sum (fun n => D n a)) univ := by
        rw [Measure.add_apply]
        exact le_add_right le_rfl
      _ ≤ c a*(v a-π 0 a univ) := hCost' a
      _ < ⊤ := ENNReal.mul_lt_top (hc a).lt_top ((tsub_le_self.trans (hv a)).trans_lt α.bound_lt_top)
  have hFiniteD (a : A) : IsFiniteMeasure (Dsum a) := by
    constructor
    rw [show Dsum = _ from rfl,Kernel.sum_apply]
    calc
      _ ≤ (Measure.sum (fun n => F n a) + Measure.sum (fun n => D n a)) univ := by
        rw [Measure.add_apply]
        exact le_add_left le_rfl
      _ ≤ c a*(v a-π 0 a univ) := hCost' a
      _ < ⊤ := ENNReal.mul_lt_top (hc a).lt_top ((tsub_le_self.trans (hv a)).trans_lt α.bound_lt_top)
  have hLE : Dsum ≤ T := by
    intro a
    simp only [Dsum,T,Fsum,add_apply,Kernel.sum_apply]
    exact balanced_total_le (fun n => π n a) (fun n => F n a) (fun n => D n a) (hBalance a)
  let ρ := physicalKernelSubPointwise T Dsum hLE hFiniteD
  have hρ (a : A) : ρ a = π 0 a + Measure.sum (fun n => F n a) - Measure.sum (fun n => D n a) := by
    unfold ρ T Fsum Dsum
    rw [physicalKernelSubPointwise_apply,add_apply,Kernel.sum_apply,Kernel.sum_apply]
  have hBase (a : A) :
      ∃ (_ : IsFiniteMeasure (Measure.sum fun n => F n a)),
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ x ∂ρ a, (a,x) ∈ S) ∧
          (ρ a) univ = π 0 a univ + ∑' n, I a n univ := by
    have hFF : IsFiniteMeasure (Measure.sum fun n => F n a) :=
      (Kernel.sum_apply F a) ▸ hFiniteF a
    let _ := hFF
    obtain ⟨_,_,_,hA,hB,hS,hM⟩ := physical_ledger_converges
      (fun n => π n a) (fun n => F n a) (fun n => D n a) (I a) (J a) (α a) (β a)
      (hBalance a) (hFX a) (hFY a) (hπA a) (hπB a) {z | (a,z) ∈ S} (hπS a) (hFS a)
    exact ⟨hFF,hρ a ▸ hA,hρ a ▸ hB,hρ a ▸ hS,hρ a ▸ hM⟩
  have hρFin : IsFiniteKernel ρ := by
    refine ⟨α.bound,α.bound_lt_top,fun a => ?_⟩
    have he := (hBase a).choose_spec.1 univ
    rw [Measure.fst_univ] at he
    exact he.trans (α.measure_le_bound a _)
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
  have hCA : ρ a ≪ C a := by
    rw [hρ]
    apply (Measure.absolutelyContinuous_of_le Measure.sub_le).trans
    apply Measure.AbsolutelyContinuous.add_left_iff.2
    refine ⟨hπC a,Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)⟩
    rw [Measure.sum_apply _ hs]
    simp only [funext (fun n => hFC a n h0),tsum_zero]
  have hVar := physical_ledger_total_variation (π:=fun n => π n a) (F:=fun n => F n a)
    (D:=fun n => D n a) (hBalance a) _ (hCost' a)
  have hvar' : ∀ (_ : IsFiniteMeasure (ρ a)),
      ((ρ a).toSignedMeasure - (π 0 a).toSignedMeasure).totalVariation univ ≤ c a*(v a-π 0 a univ) := by
    simpa only [hρ a] using hVar
  exact ⟨hStages,hA,hB,hS,hCA,hvar' (IsFiniteKernel.isFiniteMeasure a)⟩


#print axioms moving_borel_physical_ledger_pointwise_cap
end InvariantsUniversality.Transport.SharpRepair

public section
open MeasureTheory ProbabilityTheory Set MeasurableSpace TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology symmDiff
namespace InvariantsUniversality.Transport.SharpRepair
variable {X : Type*} [MeasurableSpace X]

theorem exists_universal_countable_measure_test_bank
    [CountablyGenerated X] :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ] (s : Set X), MeasurableSet s → ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, μ (C n ∆ s) < ε := by
  let M := generateSetAlgebra (countableGeneratingSet X)
  have hA : IsSetAlgebra M := isSetAlgebra_generateSetAlgebra
  have hGc : M.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hGen : MeasurableSpace.generateFrom M = ‹MeasurableSpace X› := by
    exact generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hU : (univ : Set X) ∈ M := hA.univ_mem
  obtain ⟨C,hC⟩ := hGc.exists_eq_range (show M.Nonempty from ⟨univ,hU⟩)
  have hCm (n : ℕ) : C n ∈ M := hC.symm ▸ mem_range_self n
  refine ⟨C,fun n => ?_,fun μ hμ s hs ε hε => ?_⟩
  · rw [← hGen]
    exact measurableSet_generateFrom (hCm n)
  · have hU' : ∃ D : Set (Set X), D.Countable ∧ D ⊆ M ∧ μ (⋃₀ D)ᶜ = 0 :=
      ⟨{univ},by simp,by simpa using hU,by simp⟩
    obtain ⟨t,ht,hh⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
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

theorem exists_universal_common_fragment_density_bank [CountablyGenerated X] :
    ∃ f : ℕ → X → ℝ≥0∞, ∃ c : ℕ → ℝ≥0∞,
      (∀ n, Measurable (f n) ∧ c n ≠ ⊤ ∧ ∀ x, f n x ≤ c n) ∧
      ∀ C : Measure X, ∀ (_ : IsFiniteMeasure C),
        ∀ (P : Measure X) [IsFiniteMeasure P], P ≪ C → ∀ (ε : ℝ≥0∞), 0 < ε →
        ∃ n, ∃ H : Measure X, H ≤ P ∧ H ≤ C.withDensity (f n) ∧
          P univ ≤ H univ + ε ∧ C.withDensity (f n) univ ≤ H univ + ε := by
  classical
  obtain ⟨F,hFm,hF⟩ := exists_universal_countable_measure_test_bank (X:=X)
  have hnCode : (univ : Set SimpleMeasureCode).Nonempty := ⟨⟨0,Fin.elim0⟩,mem_univ _⟩
  obtain ⟨e',he'⟩ := Set.countable_univ.exists_surjective hnCode
  let e (i : ℕ) := (e' i).1
  have he (q : SimpleMeasureCode) : ∃ i : ℕ, e i = q := by
    obtain ⟨i,hi⟩ := he' ⟨q,mem_univ _⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨fun i => codeDensity F (e i),fun i => codeBound (e i).1,
    fun i => ⟨codeDensity_measurable F hFm _,codeBound_finite _,codeDensity_le_bound F _⟩,?_⟩
  intro C hCF P hPF hPC ε hε
  let W (i : ℕ) := C.withDensity (codeDensity F (e i))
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
    hF C _ (hE i) (δ : ℝ≥0∞) (ENNReal.coe_pos.2 hδ)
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


#print axioms exists_universal_common_fragment_density_bank

section MovingCofinalClipping
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]

set_option maxHeartbeats 1200000 in
theorem exists_moving_cofinal_borel_clipped_bank
    [CountablyGenerated X] [CountablyGenerated Y]
    (C : Kernel A (X × Y)) [IsFiniteKernel C] (S : Set (A × (X × Y)))
    (hS : ∀ a, ∀ᵐ z ∂C a, (a,z) ∈ S)
    (a : Kernel A X) (b : Kernel A Y) [IsFiniteKernel a] [IsFiniteKernel b] :
    ∃ W : ℕ → Kernel A (X × Y), (∀ n, IsFiniteKernel (W n)) ∧
      (∀ n z, (W n z).fst ≤ a z ∧ (W n z).snd ≤ b z ∧ W n z ≪ C z ∧ (∀ᵐ x ∂W n z, (z,x) ∈ S)) ∧
      ∀ z (P : Measure (X × Y)) [IsFiniteMeasure P],
        P.fst ≤ a z → P.snd ≤ b z → P ≪ C z → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ n, P univ ≤ W n z univ + ε := by
  obtain ⟨f,c,hf,hApprox⟩ := exists_universal_common_fragment_density_bank (X:=X × Y)
  let D (n : ℕ) (z : A) := (C z).withDensity (f n)
  let ρ (n : ℕ) := physicalKernelDensity C (fun z => f n z.2) ((hf n).1.comp measurable_snd)
  have hρ (n : ℕ) (z : A) : ρ n z = D n z := by
    rw [show ρ n = _ from rfl,physicalKernelDensity_apply]
  have hr (n : ℕ) : IsFiniteKernel (ρ n) := by
    refine ⟨c n * C.bound, ENNReal.mul_lt_top (hf n).2.1.lt_top C.bound_lt_top,fun z => ?_⟩
    rw [hρ]
    exact (density_restrict_small (C z) MeasurableSet.univ (c n) (hf n).2.2).trans
      (mul_le_mul_right (C.measure_le_bound z univ) _)
  let _ (n : ℕ) := hr n
  choose U hUF hU using fun n => parametric_clip_first (ρ n) a
  let _ (n : ℕ) := hUF n
  choose W hWF hW using fun n => parametric_clip_second (U n) b
  have hU0 (n : ℕ) (z : A) : U n z ≤ D n z := by simpa only [hρ] using (hU n z).1
  have hUX (n : ℕ) (z : A) : (U n z).fst = (D n z).fst ⊓ a z := by
    simpa only [hρ] using (hU n z).2
  have hBand (n : ℕ) (z : A) : W n z ≪ C z :=
    (Measure.absolutelyContinuous_of_le ((hW n z).1.trans (hU0 n z))).trans
      (withDensity_absolutelyContinuous _ _)
  refine ⟨W,hWF,fun n z => ⟨?_,?_,hBand n z,(hBand n z).ae_le (hS z)⟩,?_⟩
  · exact (Measure.fst_mono (hW n z).1).trans ((hUX n z).trans_le inf_le_right)
  · exact (hW n z).2.trans_le inf_le_right
  intro z P hP hPX hPY hPC ε hε
  obtain ⟨n,H,hHP,hHD,hMassP,hMassD⟩ := hApprox (C z) (IsFiniteKernel.isFiniteMeasure z) P hPC (ε/2) (ENNReal.half_pos hε.ne')
  let _ : IsFiniteMeasure H := isFiniteMeasure_of_le _ hHP
  let _ : IsFiniteMeasure (D n z) := (hρ n z) ▸ IsFiniteKernel.isFiniteMeasure (κ:=ρ n) z
  have ht := common_fragment_survives_double_clip (D n z) (U n z) (W n z) H (a z) (b z) hHD
    ((Measure.fst_mono hHP).trans hPX) ((Measure.snd_mono hHP).trans hPY)
    (hU0 n z) (hUX n z) (hW n z).2
  have hMassD' : D n z univ ≤ H univ + ε/2 := hMassD
  have hSmall : D n z univ-H univ ≤ ε/2 := tsub_le_iff_right.mpr (by rw [add_comm]; exact hMassD')
  refine ⟨n,?_⟩
  calc
    _ ≤ H univ + ε/2 := hMassP
    _ ≤ (W n z univ + (D n z univ-H univ)) + ε/2 := by gcongr
    _ ≤ (W n z univ + ε/2) + ε/2 := by gcongr
    _ = _ := by rw [add_assoc,ENNReal.add_halves]

end MovingCofinalClipping
#print axioms exists_moving_cofinal_borel_clipped_bank

end InvariantsUniversality.Transport.SharpRepair

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]

noncomputable def retainKernelParameter (K : Kernel (A × Z) Z) : Kernel (A × Z) (A × Z) :=
  (Kernel.deterministic Prod.fst measurable_fst) ×ₖ K

instance retainKernelParameter_markov (K : Kernel (A × Z) Z) [IsMarkovKernel K] :
    IsMarkovKernel (retainKernelParameter K) := by unfold retainKernelParameter; infer_instance

theorem retainKernelParameter_apply (K : Kernel (A × Z) Z) [IsMarkovKernel K] (a : A) (z : Z) :
    retainKernelParameter K (a,z) = (K (a,z)).map (Prod.mk a) := by
  rw [retainKernelParameter,Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod]

noncomputable def sliceParametricKernel (K : Kernel (A × Z) Z) (a : A) : Kernel Z Z :=
  K.comap (Prod.mk a) measurable_prodMk_left

instance sliceParametricKernel_markov (K : Kernel (A × Z) Z) [IsMarkovKernel K] (a : A) :
    IsMarkovKernel (sliceParametricKernel K a) := by unfold sliceParametricKernel; infer_instance

theorem sliceParametricKernel_apply (K : Kernel (A × Z) Z) (a : A) (z : Z) :
    sliceParametricKernel K a z = K (a,z) := by rw [sliceParametricKernel,Kernel.comap_apply]

noncomputable def parametricKernelPower (K : Kernel (A × Z) Z) : ℕ → Kernel (A × Z) Z
  | 0 => (Kernel.id : Kernel Z Z).comap Prod.snd measurable_snd
  | n+1 => parametricKernelPower K n ∘ₖ retainKernelParameter K

instance parametricKernelPower_markov (K : Kernel (A × Z) Z) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (parametricKernelPower K n) := by
  induction n with
  | zero => change IsMarkovKernel ((Kernel.id : Kernel Z Z).comap Prod.snd measurable_snd); infer_instance
  | succ n ih =>
    change IsMarkovKernel (parametricKernelPower K n ∘ₖ retainKernelParameter K)
    infer_instance

theorem parametricKernelPower_apply (K : Kernel (A × Z) Z) [IsMarkovKernel K] (n : ℕ) (a : A) (z : Z) :
    parametricKernelPower K n (a,z) = ((sliceParametricKernel K a)^n) z := by
  induction n generalizing z with
  | zero => rw [parametricKernelPower,pow_zero]; rfl
  | succ n ih =>
    ext s hs
    rw [parametricKernelPower,Kernel.comp_apply' _ _ _ hs,retainKernelParameter_apply,
       lintegral_map ((parametricKernelPower K n).measurable_coe hs) measurable_prodMk_left,pow_succ]
    change (∫⁻ u, parametricKernelPower K n (a,u) s ∂K (a,z)) =
      (((sliceParametricKernel K a)^n) ∘ₖ sliceParametricKernel K a) z s
    rw [Kernel.comp_apply' _ _ _ hs,sliceParametricKernel_apply]
    simp only [ih]

private noncomputable def parametricScaleKernel (c : ℝ≥0∞) (K : Kernel (A × Z) Z) :
    Kernel (A × Z) Z :=
  ⟨fun x => c • K x, Measure.measurable_of_measurable_coe _ (fun s hs => by
    simp_rw [Measure.smul_apply,smul_eq_mul]
    exact measurable_const.mul (K.measurable_coe hs))⟩

private theorem parametricScaleKernel_apply (c : ℝ≥0∞) (K : Kernel (A × Z) Z) (p : A × Z) :
    parametricScaleKernel c K p = c • K p := rfl

noncomputable def parametricGeometricTransition (K : Kernel (A × Z) Z) : Kernel (A × Z) Z :=
  Kernel.sum (fun n => parametricScaleKernel (powerWeight n) (parametricKernelPower K n))

theorem parametricGeometricTransition_apply (K : Kernel (A × Z) Z) [IsMarkovKernel K] (a : A) (z : Z) :
    parametricGeometricTransition K (a,z) = geometricTransition (sliceParametricKernel K a) z := by
  rw [parametricGeometricTransition,geometricTransition,Kernel.sum_apply,Kernel.sum_apply]
  simp only [parametricScaleKernel_apply,rescaleKernel_apply,parametricKernelPower_apply]

instance parametricGeometricTransition_markov (K : Kernel (A × Z) Z) [IsMarkovKernel K] :
    IsMarkovKernel (parametricGeometricTransition K) where
  isProbabilityMeasure x := by
    rcases x with ⟨a,z⟩
    rw [parametricGeometricTransition_apply]
    let _ := geometricTransition_markov (sliceParametricKernel K a)
    exact IsMarkovKernel.isProbabilityMeasure z

#print axioms parametricKernelPower_apply
#print axioms parametricGeometricTransition_apply

section MovingReversibleControl
variable [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace.CountableOrCountablyGenerated A Z]

noncomputable def parametricControlSeed (T : Kernel A (Z × Z)) (B : Kernel A Z) :
    Kernel A (Z × Z) :=
  T + T.map Prod.swap + B.map geodesicDiag

instance parametricControlSeed_finite (T : Kernel A (Z × Z)) (B : Kernel A Z)
    [IsFiniteKernel T] [IsFiniteKernel B] : IsFiniteKernel (parametricControlSeed T B) := by
  unfold parametricControlSeed
  infer_instance

omit [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace.CountableOrCountablyGenerated A Z] in
theorem parametricControlSeed_apply (T : Kernel A (Z × Z)) (B : Kernel A Z) (a : A) :
    parametricControlSeed T B a = symmetricControlSeed (T a) (B a) := by
  rw [parametricControlSeed,symmetricControlSeed,add_apply,add_apply,
    Kernel.map_apply _ measurable_swap,Kernel.map_apply _ measurable_geodesicDiag]

omit [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace.CountableOrCountablyGenerated A Z] in
theorem kernel_pair_composition_slice (r : Kernel A Z) [IsFiniteKernel r]
    (L : Kernel (A × Z) Z) [IsMarkovKernel L] (a : A) :
    (r ⊗ₖ L) a = r a ⊗ₘ sliceParametricKernel L a := by
  ext s hs
  rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
  simp only [sliceParametricKernel_apply]

set_option maxHeartbeats 1200000 in
theorem exists_parametric_reversible_geometric_control
    (T : Kernel A (Z × Z)) (B : Kernel A Z) [IsFiniteKernel T] [IsFiniteKernel B] :
    ∃ (r : Kernel A Z) (_ : IsFiniteKernel r) (L : Kernel (A × Z) Z) (_ : IsMarkovKernel L)
      (C : Kernel A (Z × Z)) (_ : IsFiniteKernel C),
      ∀ a, let J := sliceParametricKernel L a
      C a = r a ⊗ₘ J ∧ B a ≤ r a ∧ T a ≪ C a ∧
      (C a).fst = r a ∧ (C a).snd = r a ∧ (C a).map Prod.swap = C a ∧
      ∀ n z, (J ^ n) z ≪ J z := by
  let F := parametricControlSeed T B
  let r := F.fst
  let K := F.condKernel
  let L := parametricGeometricTransition K
  let C := r ⊗ₖ L
  have hK : IsMarkovKernel K := by unfold K; infer_instance
  let _ := hK
  refine ⟨r,inferInstance,L,inferInstance,C,inferInstance,?_⟩
  intro a
  let I := sliceParametricKernel K a
  let J := sliceParametricKernel L a
  have hFa : F a = r a ⊗ₘ I := by
    have h := congrArg (fun f : Kernel A (Z × Z) => f a) (Kernel.disintegrate F K)
    rw [kernel_pair_composition_slice] at h
    exact h.symm
  let _ := geometricTransition_markov I
  have hJ (z : Z) : J z = geometricTransition I z :=
    (sliceParametricKernel_apply L a z).trans (parametricGeometricTransition_apply K a z)
  have hJ' : J = geometricTransition I := by
    ext z s hs
    rw [hJ]
  have hCa : C a = r a ⊗ₘ J := kernel_pair_composition_slice r L a
  have hSeed : F a = symmetricControlSeed (T a) (B a) := parametricControlSeed_apply T B a
  have hSe : (F a).map Prod.swap = F a := by rw [hSeed]; exact symmetricControlSeed_symm _ _
  have hR' : (F a).fst = r a := (Kernel.fst_apply F a).symm
  have hRs : (F a).snd = r a := by
    have he : (F a).snd = ((F a).map Prod.swap).fst := by
      ext s hs
      rw [Measure.snd_apply hs,Measure.fst_apply hs,Measure.map_apply measurable_swap (measurable_fst hs)]
      rfl
    rw [he,hSe,hR']
  have hKI : I ∘ₘ r a = r a := by rw [← Measure.snd_compProd,← hFa,hRs]
  have hT : T a ≪ C a := by
    apply (Measure.absolutelyContinuous_of_le (show T a ≤ F a by
      rw [hSeed]; exact symmetricControlSeed_edges _ _)).trans
    rw [hFa,hCa,hJ']
    apply Measure.AbsolutelyContinuous.compProd_right
    exact ae_of_all _ (fun z => by simpa only [pow_one] using original_power_ac_geometric I 1 z)
  refine ⟨hCa,by rw [← hR',hSeed]; exact symmetricControlSeed_vertices _ _,hT,?_,?_,?_,?_⟩
  · rw [hCa,Measure.fst_compProd]
  · rw [hCa,hJ',Measure.snd_compProd,stationary_geometricTransition _ _ hKI]
  · rw [hCa,hJ']
    apply stationary_geometric_reverse_symmetry
    rwa [← hFa]
  · change ∀ n z, (J^n) z ≪ J z
    rw [hJ']
    exact geometricTransition_power_ac I

end MovingReversibleControl
#print axioms exists_parametric_reversible_geometric_control

section MovingControlledRawPaths
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 2200000 in
theorem moving_parametric_raw_controlled_path_account
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y)
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R)
    (r : Kernel A (TaggedNode X Y)) [IsFiniteKernel r]
    (L₀ : Kernel (A × TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L₀]
    (hLag : ∀ a, let J := sliceParametricKernel L₀ a; ∀ z, (J ∘ₖ J) z ≪ J z)
    (hDiag : ∀ a z, Kernel.id z ≪ sliceParametricKernel L₀ a z)
    (hSym : ∀ a, (r a ⊗ₘ sliceParametricKernel L₀ a).map Prod.swap = r a ⊗ₘ sliceParametricKernel L₀ a)
    (hStat : ∀ a, (sliceParametricKernel L₀ a) ∘ₘ r a = r a)
    (hσBand : ∀ a, σ a ≪ physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L₀ a))
    (hπBand : ∀ a, π a ≪ physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L₀ a)) :
    ∃ B : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∀ a, let C : PhysicalPathBank X Y := fun n => B n a
        pathStartLaw C univ = σ a univ - π a univ ∧
        pathStartLaw C ≤ α a - (π a).fst ∧ pathEndLaw C ≤ β a - (π a).snd ∧
        pathBackwardLaw C ≤ π a ∧
        (∀ n, ∀ᵐ w ∂C n, (∀ i : Fin (n+1), (a,(w.1 i,w.2 i)) ∈ R) ∧
          (∀ i : Fin n, (a,(w.1 i.succ,w.2 i.castSucc)) ∈ R)) ∧
        ∀ n (i j : Fin (n+1)), ((C n).map (fun w => (w.1 i,w.2 j))) ≪
          physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L₀ a) := by
  let L := leftTag X Y
  have hL : MeasurableSet L := measurable_leftTag
  let Γ : Kernel A (TaggedNode X Y × TaggedNode X Y) :=
    σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)
  let _ : IsFiniteKernel Γ := by unfold Γ; infer_instance
  have hΓ (a : A) : Γ a = directedBipartiteFlow x₀ y₀ (σ a) (π a) := by
    rw [show Γ = _ from rfl,add_apply,Kernel.map_apply σ (measurable_forwardTag x₀ y₀),
      Kernel.map_apply π (measurable_reverseTag x₀ y₀)]
    rfl
  let d (a : A) := σ a univ - π a univ
  have hd : Measurable d := (σ.measurable_coe MeasurableSet.univ).sub (π.measurable_coe MeasurableSet.univ)
  have hBound (a : A) : d a ≤ directedEndpointMeasure (Γ a) (L ×ˢ Lᶜ) := by
    have h := directed_cut_gain (Γ a) L hL
    obtain ⟨h1,h2⟩ := directedBipartiteFlow_left_balances x₀ y₀ (σ a) (π a)
    have hF := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.fst L) (hΓ a)).trans h1
    have hS := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.snd L) (hΓ a)).trans h2
    rwa [hF,hS] at h
  obtain ⟨H,hMass,hH⟩ := physical_parametric_directed_cut_kernels Γ L hL d hd hBound
  let B (k : ℕ) := (H (2*k)).map (readTaggedWord k)
  refine ⟨B,?_⟩
  intro a
  let P (x : X) (y : Y) := (a,(x,y)) ∈ R
  have hP : MeasurableSet {z : X × Y | P z.1 z.2} := measurable_prodMk_left hR
  let η (n : ℕ) := H n a
  have hEta (n : ℕ) :
      η n ≤ traceExit (directedBipartiteFlow x₀ y₀ (σ a) (π a)).condKernel
        (directedAcceptance (directedBipartiteFlow x₀ y₀ (σ a) (π a)))
        ((directedBipartiteFlow x₀ y₀ (σ a) (π a)).fst -
          directedCommon (directedBipartiteFlow x₀ y₀ (σ a) (π a))) n ∧
      η n ((fun z : TraceHistory (TaggedNode X Y) (n+1) => (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹'
        (L ×ˢ Lᶜ))ᶜ = 0 := by
    have hh := hH a n
    exact ⟨hh.1.trans_eq (param_traceExit_congr_measure (hΓ a) n),hh.2⟩
  let C (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  have hB (k : ℕ) : B k a = C k := Kernel.map_apply _ (measurable_readTaggedWord k) a
  obtain ⟨hCross,hOdd,hMass',hWord⟩ := directed_physical_word_bank_from_crossing
    P hP x₀ y₀ (σ a) (π a) (hσ a) (hπ a) η (hMass a) hEta
  have hCross' (n : ℕ) : ∀ᵐ w ∂η n, traceFirst (n+1) w ∈ L ∧ traceLast (n+1) w ∉ L :=
    (hCross n).mono (fun _ hw => ⟨hw.1,fun he => Bool.noConfusion (hw.2.symm.trans he)⟩)
  obtain ⟨hStart,hEnd⟩ := directed_cut_selected_endpoint_budgets
    (directedBipartiteFlow x₀ y₀ (σ a) (π a)) L hL η (fun n => (hEta n).1) hCross'
  obtain ⟨hA,hD⟩ := bipartite_residual_endpoint_budgets x₀ y₀ (σ a) (π a) (α a) (β a)
    (hσX a) (hπX a) (hσY a) (hπY a) _ _ hStart hEnd
  have hBack := directed_typed_bank_backward_le x₀ y₀ (σ a) (π a) P hP (hσ a) (hπ a)
    η (fun n => (hEta n).1) (fun k => (hCross (2*k)).mono (fun _ hw => hw.1))
  have he : (fun n => B n a) = C := funext hB
  rw [he]
  dsimp only
  refine ⟨(pathBank_start_mass C).trans hMass',(pathBank_start_read η hOdd).le.trans hA,
    (pathBank_end_read η hOdd).le.trans hD,hBack,hWord,?_⟩
  intro n i j
  have hγ := tagged_directed_flow_control x₀ y₀ (r a ⊗ₘ sliceParametricKernel L₀ a) (hSym a) (σ a) (π a) (hσBand a) (hπBand a)
  exact controlled_readTaggedWord_all_pairs x₀ y₀ (σ a) (π a) (r a) (sliceParametricKernel L₀ a) hγ (hLag a) (hDiag a) (hSym a) (hStat a)
    n (η (2*n)) (hEta (2*n)).1 ((hCross (2*n)).mono (fun _ hw => hw.1)) i j


end MovingControlledRawPaths
#print axioms moving_parametric_raw_controlled_path_account


section MovingControlPacking
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

set_option maxHeartbeats 2400000 in
theorem moving_controlled_compress_path_bank
    (W : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)))
    (hFin : ∀ n, IsFiniteKernel (W n)) (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y) (C₀ : Kernel A (X × Y))
    (depth : A → ℝ≥0∞)
    (witness : ∀ a, ∃ R : Set (X × Y),
      (∀ᵐ z ∂C₀ a, (a,z) ∈ S ↔ z ∈ R) ∧ physicalRepairDepth R ≤ depth a)
    (hBand : ∀ a n i j, (W n a).map (crossPair n i j) ≪ C₀ a)
    (hInput : ∀ a n, ∀ᵐ w ∂W n a, (∀ i : Fin (n+1), (a,(w.1 i,w.2 i)) ∈ S) ∧
      (∀ i : Fin n, (a,(w.1 i.succ,w.2 i.castSucc)) ∈ S)) :
    ∃ C : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∀ a, let B : PhysicalPathBank X Y := fun n => W n a
        let P : PhysicalPathBank X Y := fun n => C n a
        pathStartLaw P = pathStartLaw B ∧ pathEndLaw P = pathEndLaw B ∧
        pathBackwardLaw P ≤ pathBackwardLaw B ∧
        (∀ n : ℕ, depth a < (n : ℝ≥0∞) → P n = 0) ∧
        (∀ n, ∀ᵐ w ∂P n, IsShortcutFree (fun x y => (a,(x,y)) ∈ S) (rawWord n w)) ∧
        (∀ᵐ z ∂pathForwardLaw P, (a,z) ∈ S) ∧ pathForwardLaw P ≪ C₀ a := by
  let obs (k : ℕ) (w : Fin k → X × Y) : PackedPath X Y := ⟨k,w⟩
  have hObs (k : ℕ) : Measurable (obs k) := measurable_sigma_mk_local k
  choose F hF hSpec using fun n => measurable_parametric_cutoff_provenance n S hS obs hObs
  let _ (n : ℕ) := hFin n
  let Q := Kernel.sum fun n => physicalKernelReadout (W n) (F n) (hF n)
  have hQ (a : A) : Q a = Measure.sum fun n => (W n a).map (fun w => F n (a,w)) := by
    rw [show Q = _ from rfl,Kernel.sum_apply]
    simp only [physicalKernelReadout_apply]
  let C (n : ℕ) := (physicalKernelFibre Q (Sigma.mk (n+1))
    (measurableEmbedding_sigma_mk_local (n+1))).map (splitPackedWord (n+1))
  refine ⟨C,?_⟩
  intro a B P
  let Sa := {xy : X × Y | (a,xy) ∈ S}
  have hC : P = packedPathBank (Q a) := by
    funext n
    change C n a = _
    rw [show C n = _ from rfl,Kernel.map_apply _ (measurable_splitPackedWord _),
      physicalKernelFibre_apply]
    rfl
  have hSa : MeasurableSet Sa := measurable_prodMk_left hS
  have hGood (n : ℕ) : ∀ᵐ w ∂B n, ∃ (q : List (X × Y)) (ids : List (Fin (n+1) × Fin (n+1))),
      q = ids.map (pairMap w.1 w.2) ∧ IsAlternating (fun x y => (a,(x,y)) ∈ S) q ∧
      IsShortcutFree (fun x y => (a,(x,y)) ∈ S) q ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n (a,w) = ⟨q.length,q.get⟩ := by
    filter_upwards [hInput a n] with w hw
    have hp : IsAlternating (fun x y => (a,(x,y)) ∈ S) (rawWord n w) := by
      refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩
      · intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact hw.1 i
      · rw [rawWord,pathBackward_ofFn]
        intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact hw.2 i
    obtain ⟨q,ids,he,hQAlt,hQShort,hFirst,hLast,hBack,_,hO⟩ := hSpec n a w hp
    exact ⟨q,ids,he,hQAlt,hQShort,hFirst,hLast,hBack,hO⟩
  obtain ⟨R,hR,hDepth⟩ := witness a
  have hD := (physicalRepairDepth_le_iff R _).mp hDepth
  have hCross (n : ℕ) : ∀ᵐ w ∂B n, ∀ i j : Fin (n+1),
      (a,(w.1 i,w.2 j)) ∈ S ↔ (w.1 i,w.2 j) ∈ R := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact ae_of_ae_map (measurable_crossPair n i j).aemeasurable ((hBand a n i j).ae_le hR)
  have hCore (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ Sa) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ depth a ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n (a,w) = ⟨q.length,q.get⟩ := by

    filter_upwards [hGood n,hCross n] with w hw hEqTest
    obtain ⟨q,ids,hq,hA,hS',hFirst,hLast,hBack,hEq⟩ := hw
    have hPred : (fun i j : Fin (n+1) => (a,(w.1 i,w.2 j)) ∈ S) =
        (fun i j : Fin (n+1) => (w.1 i,w.2 j) ∈ R) := by
      funext i j
      exact propext (hEqTest i j)
    have hAr : IsAlternating (fun x y => (x,y) ∈ R) q := by
      rw [hq] at hA ⊢
      apply (alternating_pairMap_iff _ _ _ _).mpr
      rw [← hPred]
      exact (alternating_pairMap_iff _ _ _ _).mp hA
    have hSr : IsShortcutFree (fun x y => (x,y) ∈ R) q := by
      rw [hq] at hS' ⊢
      apply shortcutFree_pairMap _ _ _ _
      rw [← hPred]
      exact shortcutFree_pairMap_pull _ _ _ _ hS'
    exact ⟨q,hA.1,hA.2.1,hD q hAr hSr,hFirst,hLast,hBack,hEq⟩
  have hSlice (n : ℕ) : Measurable (fun w => F n (a,w)) := (hF n).comp measurable_prodMk_left
  obtain ⟨Q',hQ',hFst,hSnd,hBwd,hCap,hPres⟩ := compressPhysicalPathBank B Sa hSa
    (depth a) x₀ y₀ (fun n w => F n (a,w)) hSlice hCore
  have hEq : P = Q' := by rw [hC,hQ (a:=a),hQ']
  have hRemain : pathForwardLaw P ≪ C₀ a := by
    rw [hC]
    apply packed_forward_ac
    intro N hN hz
    rw [hQ,Measure.ae_sum_iff]
    intro n
    apply (ae_map_iff (hSlice n).aemeasurable (measurable_packedAvoid N hN)).mpr
    filter_upwards [hGood n,cross_pairs_avoid_null (C₀ a) (B n) (hBand a n) N hz] with w hw hAvoid
    obtain ⟨q,ids,hi,_,_,_,_,_,he⟩ := hw
    rw [he]
    intro i
    have hsub : q ⊆ ids.map (pairMap w.1 w.2) := by rw [← hi]
    have hg : q.get i ∈ ids.map (pairMap w.1 w.2) := hsub (List.get_mem q i)
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hg
    change q.get i ∉ N
    rw [← hj]
    exact hAvoid j.1 j.2
  refine ⟨hEq.symm ▸ hFst,hEq.symm ▸ hSnd,hEq.symm ▸ hBwd,hEq.symm ▸ hCap,?_,hEq.symm ▸ hPres,hRemain⟩
  have hShort : ∀ᵐ z ∂Q a, packedNoShortcut Sa z := by
    rw [hQ,Measure.ae_sum_iff]
    intro n
    apply (ae_map_iff (hSlice n).aemeasurable (measurableSet_packedShortcutAbsence Sa hSa)).mpr
    filter_upwards [hGood n] with w hw
    obtain ⟨q,_,_,_,hQShort,_,_,_,he⟩ := hw
    rw [he,packedNoShortcut_iff]
    simpa only [List.ofFn_get,Sa,Set.mem_ofPred_eq] using hQShort
  intro n
  rw [hC]
  have hMeasEmb : MeasurableEmbedding (splitPackedWord (X:=X) (Y:=Y) (n+1)) := by
    let e : (Fin (n+1) → X × Y) ≃ᵐ ((Fin (n+1) → X) × (Fin (n+1) → Y)) :=
      { toFun := splitPackedWord (n+1)
        invFun := fun w i => (w.1 i,w.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_splitPackedWord _
        measurable_invFun := Measurable.of_eval fun i => measurable_pathFwd n i }
    exact e.measurableEmbedding
  apply hMeasEmb.ae_map_iff.mpr
  filter_upwards [packedAE_each_fibre hShort (n+1)] with w hw
  exact (packedNoShortcut_iff Sa ⟨n+1,w⟩).mp hw



end MovingControlPacking
#print axioms moving_controlled_compress_path_bank


section MovingBorelControlFlip
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 2400000 in
theorem moving_borel_band_repair_step
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R)
    (r : Kernel A (TaggedNode X Y)) [IsFiniteKernel r]
    (L₀ : Kernel (A × TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L₀]
    (hLag : ∀ a, let J := sliceParametricKernel L₀ a; ∀ z, (J ∘ₖ J) z ≪ J z)
    (hDiag : ∀ a z, Kernel.id z ≪ sliceParametricKernel L₀ a z)
    (hSym : ∀ a, (r a ⊗ₘ sliceParametricKernel L₀ a).map Prod.swap = r a ⊗ₘ sliceParametricKernel L₀ a)
    (hStat : ∀ a, (sliceParametricKernel L₀ a) ∘ₘ r a = r a)
    (C₀ : Kernel A (X × Y))
    (hRef : ∀ a, C₀ a = physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L₀ a))
    (hσBand : ∀ a, σ a ≪ C₀ a) (hπBand : ∀ a, π a ≪ C₀ a)
    (depth : A → ℝ≥0∞)
    (witness : ∀ a, ∃ S : Set (X × Y),
      (∀ᵐ z ∂C₀ a, (a,z) ∈ R ↔ z ∈ S) ∧ physicalRepairDepth S ≤ depth a) :
    ∃ C : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∃ ρ : Kernel A (X × Y), ∃ (_ : IsFiniteKernel ρ),
      ∀ a, let B : PhysicalPathBank X Y := fun n => C n a
        let δ := σ a univ - π a univ
        let d := depth a
        pathStartLaw B univ = δ ∧ pathStartLaw B ≤ α a - (π a).fst ∧
        pathEndLaw B ≤ β a - (π a).snd ∧ pathBackwardLaw B ≤ π a ∧
        (∀ n, ∀ᵐ w ∂B n, IsAlternating (fun x y => (a,(x,y)) ∈ R) (rawWord n w) ∧
          IsShortcutFree (fun x y => (a,(x,y)) ∈ R) (rawWord n w)) ∧
        (∀ k : ℕ, (∑' n : ℕ, if k < n then B n univ else 0) ≤ π a univ / (k+1 : ℕ)) ∧
        ρ a = flipPhysicalPaths (π a) B ∧
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, (a,z) ∈ R) ∧
        ρ a ≪ C₀ a ∧ ρ a univ = π a univ + δ ∧
        ((ρ a).toSignedMeasure - (π a).toSignedMeasure).totalVariation univ ≤ δ + 2*min (d*δ) (π a univ) := by
  obtain ⟨W,hW⟩ := moving_parametric_raw_controlled_path_account R hR x₀ y₀ σ π α β
    hσX hσY hπX hπY hσ hπ r L₀ hLag hDiag hSym hStat
    (fun a => hRef a ▸ hσBand a) (fun a => hRef a ▸ hπBand a)
  have hWF (n : ℕ) : IsFiniteKernel (W n) := by
    refine ⟨σ.bound,σ.bound_lt_top,?_⟩
    intro a
    have hz := (hW a).1
    rw [pathBank_start_mass] at hz
    calc
      _ ≤ ∑' j, W j a univ := ENNReal.le_tsum n
      _ = σ a univ - π a univ := hz
      _ ≤ σ.bound := tsub_le_self.trans (σ.measure_le_bound a _)
  obtain ⟨C,hC⟩ := moving_controlled_compress_path_bank W hWF R hR x₀ y₀ C₀ depth witness
    (fun a => hRef a ▸ (hW a).2.2.2.2.2) (fun a => (hW a).2.2.2.2.1)
  let B (a : A) : PhysicalPathBank X Y := fun n => C n a
  let back := Kernel.sum (fun n => Kernel.sum (fun i : Fin n => (C n).map (pathBwd n i)))
  let fwd := Kernel.sum (fun n => Kernel.sum (fun i : Fin (n+1) => (C n).map (pathFwd n i)))
  have hBack (a : A) : back a = pathBackwardLaw (B a) := by
    unfold back pathBackwardLaw B
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathBwd _ _),Measure.sum_fintype]
  have hFwd (a : A) : fwd a = pathForwardLaw (B a) := by
    unfold fwd pathForwardLaw B
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathFwd _ _),Measure.sum_fintype]
  have hBwd (a : A) : pathBackwardLaw (B a) ≤ π a := ((hC a).2.2.1).trans (hW a).2.2.2.1
  have hBK : back ≤ π := fun a => (hBack a).symm ▸ hBwd a
  let _ : IsFiniteKernel back := isFiniteKernel_of_le hBK
  let ρ := physicalKernelSub π back hBK + fwd
  have hρ (a : A) : ρ a = flipPhysicalPaths (π a) (B a) := by
    unfold ρ
    rw [add_apply,physicalKernelSub_apply,hBack,hFwd,flipPhysicalPaths]
  have hEnds (a : A) : pathStartLaw (B a) univ = σ a univ - π a univ ∧
      pathStartLaw (B a) ≤ α a - (π a).fst ∧ pathEndLaw (B a) ≤ β a - (π a).snd := by
    rw [(hC a).1,(hC a).2.1]
    exact ⟨(hW a).1,(hW a).2.1,(hW a).2.2.1⟩
  have hCert (a : A) := flipPhysicalPaths_certificate (π a) (B a) (α a) (β a)
    (hBwd a) (hEnds a).2.1 (hEnds a).2.2 (hπX a) (hπY a)
    (fun x y => (a,(x,y)) ∈ R) (hπ a) (hC a).2.2.2.2.2.1
    (depth a) (hC a).2.2.2.1
  have hFinite : IsFiniteKernel ρ := by
    refine ⟨α.bound,α.bound_lt_top,?_⟩
    intro a
    obtain ⟨_,hA,_,_,_,_⟩ := hCert a
    rw [hρ]
    exact (show (flipPhysicalPaths (π a) (B a)) univ ≤ α a univ by
      have he := hA univ
      rwa [Measure.fst_univ] at he).trans (α.measure_le_bound a _)
  let _ := hFinite
  refine ⟨C,ρ,hFinite,?_⟩
  intro a
  refine ⟨(hEnds a).1,(hEnds a).2.1,(hEnds a).2.2,hBwd a,?_,?_,hρ a,?_⟩
  · intro n
    have hFront (i : Fin (n+1)) : ∀ᵐ w ∂B a n, pathFwd n i w ∈ {z | (a,z) ∈ R} := by
      have hf : ∀ᵐ z ∂pathForwardLaw (B a), (a,z) ∈ R := (hC a).2.2.2.2.2.1
      have hh := Measure.ae_sum_iff.mp hf n
      rw [← Measure.sum_fintype] at hh
      exact ae_of_ae_map (measurable_pathFwd n i).aemeasurable (Measure.ae_sum_iff.mp hh i)
    have hOld (i : Fin n) : ∀ᵐ w ∂B a n, pathBwd n i w ∈ {z | (a,z) ∈ R} := by
      have hb : ∀ᵐ z ∂pathBackwardLaw (B a), (a,z) ∈ R := ae_mono (hBwd a) (hπ a)
      have hh := Measure.ae_sum_iff.mp hb n
      rw [← Measure.sum_fintype] at hh
      exact ae_of_ae_map (measurable_pathBwd n i).aemeasurable (Measure.ae_sum_iff.mp hh i)
    filter_upwards [ae_all_iff.mpr hFront,ae_all_iff.mpr hOld,(hC a).2.2.2.2.1 n] with w hf hb hs
    refine ⟨⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩,hs⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hf i
    · rw [rawWord,pathBackward_ofFn]
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hb i
  · intro k
    apply (pathBank_tail_mass (B a) k).trans
    have h := hBwd a univ
    gcongr
  · obtain ⟨fin,hα,hβ,hSupport,hMass,hVar⟩ := hCert a
    simp only [hρ a]
    rw [(hEnds a).1] at hMass hVar
    refine ⟨hα,hβ,hSupport,?_ ,hMass,hVar⟩
    exact Measure.AbsolutelyContinuous.add_left_iff.2
      ⟨(Measure.absolutelyContinuous_of_le Measure.sub_le).trans (hπBand a),(hC a).2.2.2.2.2.2⟩



end MovingBorelControlFlip
#print axioms moving_borel_band_repair_step

section MovingBandOptimizer
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

structure MovingBorelBandPlan (S : Set (A × (X × Y))) (C : Kernel A (X × Y))
    (α : Kernel A X) (β : Kernel A Y) where
  law : Kernel A (X × Y)
  finite : IsFiniteKernel law
  first_le : ∀ a, (law a).fst ≤ α a
  second_le : ∀ a, (law a).snd ≤ β a
  legal : ∀ a, ∀ᵐ z ∂law a, (a,z) ∈ S
  band : ∀ a, law a ≪ C a

set_option maxHeartbeats 1000000 in
theorem moving_borel_band_maximizer_of_cofinal
    (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y)
    (r : Kernel A (TaggedNode X Y)) [IsFiniteKernel r]
    (L : Kernel (A × TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ a, let J := sliceParametricKernel L a; ∀ z, (J ∘ₖ J) z ≪ J z)
    (hDiag : ∀ a z, Kernel.id z ≪ sliceParametricKernel L a z)
    (hSym : ∀ a, (r a ⊗ₘ sliceParametricKernel L a).map Prod.swap = r a ⊗ₘ sliceParametricKernel L a)
    (hStat : ∀ a, (sliceParametricKernel L a) ∘ₘ r a = r a)
    (C : Kernel A (X × Y))
    (hRef : ∀ a, C a = physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L a))
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (d : A → ℝ≥0∞) (hd : ∀ a, d a ≠ ⊤)
    (witness : ∀ a, ∃ R : Set (X × Y),
      (∀ᵐ z ∂C a, (a,z) ∈ S ↔ z ∈ R) ∧ physicalRepairDepth R ≤ d a) :
    ∀ (p₀ : MovingBorelBandPlan S C α β) (W : ℕ → MovingBorelBandPlan S C α β),
      (∀ a (q : Measure (X × Y)) [IsFiniteMeasure q],
        q.fst ≤ α a → q.snd ≤ β a → q ≪ C a → (∀ᵐ z ∂q, (a,z) ∈ S) →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, q univ ≤ (W n).law a univ + ε) →
      ∃ ρ : MovingBorelBandPlan S C α β, letI := ρ.finite; letI := p₀.finite
        ∀ a, (∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
           q.fst ≤ α a → q.snd ≤ β a → q ≪ C a → (∀ᵐ z ∂q, (a,z) ∈ S) → q univ ≤ ρ.law a univ) ∧
        ((ρ.law a).toSignedMeasure - (p₀.law a).toSignedMeasure).totalVariation univ ≤
           (2*d a+1)*(ρ.law a univ-p₀.law a univ) := by
  classical
  intro p₀ W hW
  let B := MovingBorelBandPlan S C α β
  have step (p q : B) : ∃ f : B, ∃ I : A → Measure X, ∃ J : A → Measure Y,
      ∀ a, (f.law a).fst = (p.law a).fst + I a ∧ (f.law a).snd = (p.law a).snd + J a ∧
        I a univ = q.law a univ-p.law a univ ∧ f.law a univ = p.law a univ + I a univ ∧
        ((f.law a-p.law a)+(p.law a-f.law a)) univ ≤ (2*d a+1)*I a univ := by
    let _ := p.finite
    let _ := q.finite
    obtain ⟨P,ρ,hρF,hρ⟩ := moving_borel_band_repair_step S hS x₀ y₀ q.law p.law α β
      q.first_le q.second_le p.first_le p.second_le q.legal p.legal
      r L hLag hDiag hSym hStat C hRef q.band p.band d witness
    let _ := hρF
    refine ⟨⟨ρ,hρF,fun a => (hρ a).2.2.2.2.2.2.2.1,
      fun a => (hρ a).2.2.2.2.2.2.2.2.1,fun a => (hρ a).2.2.2.2.2.2.2.2.2.1,
      fun a => (hρ a).2.2.2.2.2.2.2.2.2.2.1⟩,
      fun a => pathStartLaw (fun n => P n a),fun a => pathEndLaw (fun n => P n a),?_⟩
    intro a
    obtain ⟨hδ,_,_,hBack,_,_,hFlip,_,_,_,_,hGain,hCost⟩ := hρ a
    have hEnds := flipPhysicalPaths_marginals (p.law a) (fun n => P n a) hBack
    refine ⟨hFlip.symm ▸ hEnds.1,hFlip.symm ▸ hEnds.2,hδ,by rw [hδ]; exact hGain,?_⟩
    rw [jordan_ledger_variation,hδ]
    calc
      _ ≤ _ := hCost
      _ ≤ (2*d a+1)*(q.law a univ-p.law a univ) := by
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
        ((π (n+1) a-π n a)+(π n a-π (n+1) a)) univ ≤ (2*d a+1)*I a n univ :=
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
  obtain ⟨ρ,hρF,hρ⟩ := moving_borel_physical_ledger_pointwise_cap S C α β π F R hπF I J d hd v hv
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
        (2*d a+1)*(ρ a univ-π 0 a univ)
    apply ((hρ a).2.2.2.2.2).trans
    have hm : v a-π 0 a univ ≤ ρ a univ-π 0 a univ := tsub_le_tsub_right (iSup_le (hρ a).1) _
    exact mul_le_mul_right hm _


end MovingBandOptimizer
#print axioms moving_borel_band_maximizer_of_cofinal

section MovingControlledCover
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

theorem ac_restrict_of_carried {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} {D : Set Z}
    (h : μ ≪ ν) (hD : ∀ᵐ z ∂μ, z ∈ D) : μ ≪ ν.restrict D := by
  have H := h.restrict D
  rwa [Measure.restrict_eq_self_of_ae_mem hD] at H

theorem restrict_ae_eq_of_mutual_ac {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {U V : Set Z} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : μ.restrict U ≪ μ.restrict V) (g : μ.restrict V ≪ μ.restrict U) :
    ∀ᵐ z ∂μ, z ∈ U ↔ z ∈ V := by
  have hu := (ae_restrict_iff' hU).mp (h.ae_le (ae_restrict_mem hV))
  have hv := (ae_restrict_iff' hV).mp (g.ae_le (ae_restrict_mem hU))
  filter_upwards [hu,hv] with z hu hv
  exact ⟨hu,hv⟩

theorem restrict_eq_of_ae_membership {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {U V : Set Z}
    (h : ∀ᵐ z ∂μ, z ∈ U ↔ z ∈ V) : μ.restrict U = μ.restrict V := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
  apply measure_congr
  filter_upwards [h] with z he
  exact propext (and_congr Iff.rfl he)

set_option maxHeartbeats 1400000 in
theorem moving_borel_controlled_repair_and_cover
    (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y)
    (r : Kernel A (TaggedNode X Y)) [IsFiniteKernel r]
    (L : Kernel (A × TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ a, let J := sliceParametricKernel L a; ∀ z, (J ∘ₖ J) z ≪ J z)
    (hDiag : ∀ a z, Kernel.id z ≪ sliceParametricKernel L a z)
    (hSym : ∀ a, (r a ⊗ₘ sliceParametricKernel L a).map Prod.swap = r a ⊗ₘ sliceParametricKernel L a)
    (hStat : ∀ a, (sliceParametricKernel L a) ∘ₘ r a = r a)
    (F : Kernel A (X × Y)) [IsFiniteKernel F]
    (hRef : ∀ a, F a = physicalForwardControl x₀ y₀ (r a ⊗ₘ sliceParametricKernel L a))
    (D : Kernel A (X × Y)) [IsFiniteKernel D]
    (hD : ∀ a, D a = (F a).restrict {z | (a,z) ∈ S})
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (d : A → ℝ≥0∞) (hd : ∀ a, d a ≠ ⊤)
    (witness : ∀ a, ∃ R : Set (X × Y),
      (∀ᵐ z ∂F a, (a,z) ∈ S ↔ z ∈ R) ∧ physicalRepairDepth R ≤ d a)
    (p₀ : MovingBorelBandPlan S D α β) :
    ∃ ρ : MovingBorelBandPlan S D α β, ∃ U : Set (A × X), ∃ V : Set (A × Y),
      MeasurableSet U ∧ MeasurableSet V ∧
        (letI := ρ.finite; letI := p₀.finite; ∀ a,
          let Uₐ := (fun z => (a,z)) ⁻¹' U
          let Vₐ := (fun z => (a,z)) ⁻¹' V
          (∀ᵐ z ∂D a, z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ) ∧ α a Uₐ + β a Vₐ = ρ.law a univ ∧
          ((ρ.law a).toSignedMeasure - (p₀.law a).toSignedMeasure).totalVariation univ ≤
            (2*d a+1)*(ρ.law a univ - p₀.law a univ)) := by
  have hDom (a : A) : D a ≪ F a := by
    rw [hD]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hDlegal (a : A) : ∀ᵐ z ∂D a, (a,z) ∈ S := by
    rw [hD]
    exact ae_restrict_mem (measurable_prodMk_left hS)
  let p : MovingBorelBandPlan S F α β :=
    ⟨p₀.law,p₀.finite,p₀.first_le,p₀.second_le,p₀.legal,fun a => (p₀.band a).trans (hDom a)⟩
  obtain ⟨W,hWF,hW,hCof⟩ := exists_moving_cofinal_borel_clipped_bank D S hDlegal α β
  let Q (n : ℕ) : MovingBorelBandPlan S F α β :=
    ⟨W n,hWF n,fun a => (hW n a).1,fun a => (hW n a).2.1,fun a => (hW n a).2.2.2,
      fun a => ((hW n a).2.2.1).trans (hDom a)⟩
  have hRestr (a : A) (μ : Measure (X × Y)) (hμ : μ ≪ F a)
      (hL : ∀ᵐ z ∂μ, (a,z) ∈ S) : μ ≪ D a := by
    rw [hD]
    exact ac_restrict_of_carried hμ hL
  obtain ⟨v,hv⟩ := moving_borel_band_maximizer_of_cofinal S hS x₀ y₀ r L
    hLag hDiag hSym hStat F hRef α β d hd witness p Q
    (fun a q hq hx hy hc hl ε he => hCof a q hx hy (hRestr a q hc hl) ε he)
  let ρ : MovingBorelBandPlan S D α β :=
    ⟨v.law,v.finite,v.first_le,v.second_le,v.legal,fun a => hRestr a (v.law a) (v.band a) (v.legal a)⟩
  let _ := ρ.finite
  have hMax (a : A) (q : Measure (X × Y)) [IsFiniteMeasure q]
      (hx : q.fst ≤ α a) (hy : q.snd ≤ β a) (hc : q ≪ D a) : q univ ≤ ρ.law a univ :=
    (hv a).1 q hx hy (hc.trans (hDom a)) (hc.ae_le (hDlegal a))
  obtain ⟨U,V,hU,hV,hOut⟩ := borel_exact_band_strip_cover D ρ.law α β ρ.first_le ρ.second_le ρ.band hMax
  exact ⟨ρ,U,V,hU,hV,fun a => ⟨(hOut a).1,(hOut a).2,(hv a).2⟩⟩

end MovingControlledCover
#print axioms moving_borel_controlled_repair_and_cover


section ActualMovingData
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

abbrev BoundedRepairSeed (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (N : ℕ) := {s : Measure (X × Y) × Measure X × Measure Y //
      s.1 univ ≤ (N : ℝ≥0∞) ∧ s.2.1 univ ≤ (N : ℝ≥0∞) ∧ s.2.2 univ ≤ (N : ℝ≥0∞)}

noncomputable def seedWitness (N : ℕ) : Kernel (BoundedRepairSeed X Y N) (X × Y) :=
  ⟨fun a => a.1.1, measurable_fst.comp measurable_subtype_coe⟩

noncomputable def seedRowBudget (N : ℕ) : Kernel (BoundedRepairSeed X Y N) X :=
  ⟨fun a => a.1.2.1, (measurable_fst.comp measurable_snd).comp measurable_subtype_coe⟩

noncomputable def seedColumnBudget (N : ℕ) : Kernel (BoundedRepairSeed X Y N) Y :=
  ⟨fun a => a.1.2.2, (measurable_snd.comp measurable_snd).comp measurable_subtype_coe⟩

instance seedWitness_finite (N : ℕ) : IsFiniteKernel (seedWitness (X:=X) (Y:=Y) N) :=
  ⟨N,by simp,fun a => a.2.1⟩
instance seedRowBudget_finite (N : ℕ) : IsFiniteKernel (seedRowBudget (X:=X) (Y:=Y) N) :=
  ⟨N,by simp,fun a => a.2.2.1⟩
instance seedColumnBudget_finite (N : ℕ) : IsFiniteKernel (seedColumnBudget (X:=X) (Y:=Y) N) :=
  ⟨N,by simp,fun a => a.2.2.2⟩

omit [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem physicalRepairDepth_finite_isNat (S : Set (X × Y))
    (h : physicalRepairDepth S ≠ ⊤) : ∃ n : ℕ, physicalRepairDepth S = (n : ℝ≥0∞) := by
  classical
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
  have e : ∃ n : ℕ, physicalRepairDepth S ≤ (n : ℝ≥0∞) := ⟨n,hn.le⟩
  let m := Nat.find e
  refine ⟨m,le_antisymm (Nat.find_spec e) ?_⟩
  by_cases hm : m=0
  · simp [hm]
  have hm' : m-1 < m := by omega
  have hlt : ((m-1 : ℕ) : ℝ≥0∞) < physicalRepairDepth S :=
    lt_of_not_ge (Nat.find_min e hm')
  obtain ⟨q,ha,hs,hq⟩ : ∃ q : List (X × Y),
      IsAlternating (fun x y => (x,y) ∈ S) q ∧ IsShortcutFree (fun x y => (x,y) ∈ S) q ∧
        ((m-1 : ℕ) : ℝ≥0∞) < ((q.length-1 : ℕ) : ℝ≥0∞) := by
    by_contra! H
    exact (not_le_of_gt hlt) ((physicalRepairDepth_le_iff _ _).mpr H)
  exact (show (m : ℝ≥0∞) ≤ ((q.length-1 : ℕ) : ℝ≥0∞) by
    apply Nat.cast_le.mpr
    have he : m-1 < q.length-1 := by exact_mod_cast hq
    omega).trans ((physicalRepairDepth_le_iff S _).mp le_rfl q ha hs)

set_option maxHeartbeats 1000000 in
theorem exists_universal_bounded_seed_control (N : ℕ) (x₀ : X) (y₀ : Y) :
    ∃ (r : Kernel (BoundedRepairSeed X Y N) (TaggedNode X Y)) (_ : IsFiniteKernel r)
      (L : Kernel (BoundedRepairSeed X Y N × TaggedNode X Y) (TaggedNode X Y)) (_ : IsMarkovKernel L)
      (F : Kernel (BoundedRepairSeed X Y N) (X × Y)) (_ : IsFiniteKernel F),
      ∀ a, let J := sliceParametricKernel L a
        F a = physicalForwardControl x₀ y₀ (r a ⊗ₘ J) ∧ seedWitness N a ≪ F a ∧
        (∀ z, (J ∘ₖ J) z ≪ J z) ∧ (∀ z, Kernel.id z ≪ J z) ∧
        (r a ⊗ₘ J).map Prod.swap = r a ⊗ₘ J ∧ J ∘ₘ r a = r a := by
  let _ : Nonempty (TaggedNode X Y) := ⟨(false,x₀,y₀)⟩
  let T := seedWitness (X:=X) (Y:=Y) N
  let τ := T.map (forwardTag x₀ y₀)
  let B : Kernel (BoundedRepairSeed X Y N) (TaggedNode X Y) :=
    (seedRowBudget N).map (fun x => (false,x,y₀)) + (seedColumnBudget N).map (fun y => (true,x₀,y))
  let _ : IsFiniteKernel τ := by unfold τ T; infer_instance
  let _ : IsFiniteKernel B := by unfold B; infer_instance
  obtain ⟨r,hr,L,hL,C,hC,hSeed⟩ := exists_parametric_reversible_geometric_control τ B
  let _ := hr
  let _ := hL
  let _ := hC
  let E := range (forwardTag x₀ y₀)
  have hE : MeasurableSet E := (forwardTag_embedding x₀ y₀).measurableSet_range
  let H := restrictByMovingSet C {z | z.2 ∈ E} (measurable_snd hE)
  let F := H.map controlledForwardRead
  have hF : IsFiniteKernel F := by unfold F H; infer_instance
  refine ⟨r,hr,L,hL,F,hF,?_⟩
  intro a J
  obtain ⟨he,_,ht,_,hSnd,hSym,hPow⟩ := hSeed a
  have hRef : F a = physicalForwardControl x₀ y₀ (r a ⊗ₘ J) := by
    rw [show F=H.map controlledForwardRead from rfl,Kernel.map_apply _ measurable_controlledForwardRead,
      show H= _ from rfl,restrictByMovingSet_apply,he]
    rfl
  refine ⟨hRef,?_,?_,?_,he ▸ hSym,?_⟩
  · rw [hRef]
    apply (physical_control_iff_tagged_control x₀ y₀ _ _).mpr
    rw [← he,← Kernel.map_apply _ (measurable_forwardTag x₀ y₀)]
    exact ht
  · intro z
    change (J * J) z ≪ J z
    simpa only [pow_two] using hPow 2 z
  · intro z
    change (1 : Kernel _ _) z ≪ J z
    simpa only [pow_zero] using hPow 0 z
  · rw [← Measure.snd_compProd,← he]
    exact hSnd

end ActualMovingData
#print axioms physicalRepairDepth_finite_isNat
#print axioms exists_universal_bounded_seed_control


section ExactMovingWitness
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

structure BorelWitnessRepair (S : Set (A × (X × Y)))
    (T p : Kernel A (X × Y)) (α : Kernel A X) (β : Kernel A Y)
    (pFin : ∀ a, IsFiniteMeasure (p a)) where
  law : Kernel A (X × Y)
  finite : ∀ a, IsFiniteMeasure (law a)
  rowStrip : Set (A × X)
  columnStrip : Set (A × Y)
  rowBorel : MeasurableSet rowStrip
  columnBorel : MeasurableSet columnStrip
  firstBudget : ∀ a, (law a).fst ≤ α a
  secondBudget : ∀ a, (law a).snd ≤ β a
  legal : ∀ a, ∀ᵐ z ∂law a, (a,z) ∈ S
  covers : ∀ a, ∀ᵐ z ∂T a, (a,z.1) ∈ rowStrip ∨ (a,z.2) ∈ columnStrip
  exactCost : ∀ a,
    α a ((fun z => (a,z)) ⁻¹' rowStrip) + β a ((fun z => (a,z)) ⁻¹' columnStrip) = law a univ
  variation : ∀ a, letI := finite a; letI := pFin a
    ((law a).toSignedMeasure - (p a).toSignedMeasure).totalVariation univ ≤
      (2*physicalRepairDepth {z | (a,z) ∈ S}+1)*(law a univ-p a univ)
  sameData : ∀ a b, T a = T b → α a = α b → β a = β b → p a = p b →
    (∀ z, (a,z) ∈ S ↔ (b,z) ∈ S) →
      law a = law b ∧ ((fun z => (a,z)) ⁻¹' rowStrip) = ((fun z => (b,z)) ⁻¹' rowStrip) ∧
      ((fun z => (a,z)) ⁻¹' columnStrip) = ((fun z => (b,z)) ⁻¹' columnStrip)

abbrev CanonicalMovingRepairData {N : ℕ}
    (F : Kernel (BoundedRepairSeed X Y N) (X × Y)) :=
  {j : BoundedRepairSeed X Y N × Measure (X × Y) × Measure (X × Y) //
    j.2.1.fst ≤ j.1.1.2.1 ∧ j.2.1.snd ≤ j.1.1.2.2 ∧ j.2.1 ≪ j.1.1.1 ∧ j.1.1.1 ≪ j.2.2 ∧
      ∃ R : Set (X × Y), MeasurableSet R ∧ j.2.2 = (F j.1).restrict R ∧ physicalRepairDepth R ≠ ⊤}

private theorem finiteKernel_comap_actual {A B Z : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (K : Kernel B Z) [IsFiniteKernel K] (f : A → B) (hf : Measurable f) :
    IsFiniteKernel (K.comap f hf) :=
  ⟨K.bound,K.bound_lt_top,fun a => K.measure_le_bound (f a) _⟩

private theorem markovKernel_comap_actual {A B Z : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (K : Kernel B Z) [IsMarkovKernel K] (f : A → B) (hf : Measurable f) :
    IsMarkovKernel (K.comap f hf) :=
  ⟨fun a => show IsProbabilityMeasure (K (f a)) from inferInstance⟩

set_option maxHeartbeats 3400000 in
theorem bounded_borel_repair_from_one_moving_witness
    (N : ℕ) (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y)
    (T p : Kernel A (X × Y)) (α : Kernel A X) (β : Kernel A Y)
    (hBound : ∀ a, T a univ ≤ (N : ℝ≥0∞) ∧ α a univ ≤ (N : ℝ≥0∞) ∧ β a univ ≤ (N : ℝ≥0∞))
    (hT : ∀ a, ∀ᵐ z ∂T a, (a,z) ∈ S) (hp : ∀ a, p a ≪ T a)
    (hpX : ∀ a, (p a).fst ≤ α a) (hpY : ∀ a, (p a).snd ≤ β a)
    (hd : ∀ a, physicalRepairDepth {z | (a,z) ∈ S} ≠ ⊤) :
    ∃ (pFin : ∀ a, IsFiniteMeasure (p a)), Nonempty (BorelWitnessRepair S T p α β pFin) := by
  classical
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  obtain ⟨r,hr,L,hL,F,hF,hData⟩ := exists_universal_bounded_seed_control N x₀ y₀
  let _ := hr
  let _ := hL
  let _ := hF
  let f (a : A) : BoundedRepairSeed X Y N := ⟨(T a,α a,β a),hBound a⟩
  have hf : Measurable f := (T.measurable.prodMk (α.measurable.prodMk β.measurable)).subtype_mk
  let F₀ := F.comap f hf
  let _ : IsFiniteKernel F₀ := finiteKernel_comap_actual F f hf
  let D₀ := restrictByMovingSet F₀ S hS
  have hD₀ (a : A) : D₀ a = (F (f a)).restrict {z | (a,z) ∈ S} := by
    rw [show D₀=_ from rfl,restrictByMovingSet_apply]
    rfl
  have hTF₀ (a : A) : T a ≪ F (f a) := (hData (f a)).2.1
  have hTD₀ (a : A) : T a ≪ D₀ a := by
    rw [hD₀]
    exact ac_restrict_of_carried (hTF₀ a) (hT a)
  let B := CanonicalMovingRepairData F
  let j (a : A) : B := ⟨(f a,p a,D₀ a),hpX a,hpY a,hp a,hTD₀ a,
    {z | (a,z) ∈ S},measurable_prodMk_left hS,hD₀ a,hd a⟩
  have hj : Measurable j := (hf.prodMk (p.measurable.prodMk D₀.measurable)).subtype_mk
  let g (a : B) : BoundedRepairSeed X Y N := a.1.1
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  let G := F.comap g hg
  let _ : IsFiniteKernel G := finiteKernel_comap_actual F g hg
  let D : Kernel B (X × Y) := ⟨fun a => a.1.2.2,
    (measurable_snd.comp measurable_snd).comp measurable_subtype_coe⟩
  let _ : IsFiniteKernel D := isFiniteKernel_of_le (ν:=G) (fun a => by
    obtain ⟨R,_,hR,_⟩ := a.2.2.2.2.2
    change a.1.2.2 ≤ F (g a)
    rw [hR]
    exact Measure.restrict_le_self)
  let aa := (seedRowBudget N).comap g hg
  let bb := (seedColumnBudget N).comap g hg
  let _ : IsFiniteKernel aa := finiteKernel_comap_actual (seedRowBudget N) g hg
  let _ : IsFiniteKernel bb := finiteKernel_comap_actual (seedColumnBudget N) g hg
  let rr := r.comap g hg
  let ll := L.comap (fun z : B × TaggedNode X Y => (g z.1,z.2))
    ((hg.comp measurable_fst).prodMk measurable_snd)
  let _ : IsFiniteKernel rr := finiteKernel_comap_actual r g hg
  let _ : IsMarkovKernel ll := markovKernel_comap_actual L _ _
  have hSlice (a : B) : sliceParametricKernel ll a = sliceParametricKernel L (g a) := by
    ext z s hs
    rfl
  have hDG (a : B) : D a ≪ G a := by
    obtain ⟨R,_,hR,_⟩ := a.2.2.2.2.2
    change a.1.2.2 ≪ F (g a)
    rw [hR]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨R,hR,hAC⟩ := exists_borel_positive_carrier D G hDG
  let Rₐ (a : B) : Set (X × Y) := {z | (a,z) ∈ R}
  have hRm (a : B) : MeasurableSet (Rₐ a) := measurable_prodMk_left hR
  have hRes (a : B) : D a = (G a).restrict (Rₐ a) := by
    obtain ⟨Q,hQ,he,_⟩ := a.2.2.2.2.2
    have he' : D a = (G a).restrict Q := he
    have H := hAC a
    change D a ≪ (G a).restrict (Rₐ a) ∧ (G a).restrict (Rₐ a) ≪ D a at H
    rw [he'] at H ⊢
    exact restrict_eq_of_ae_membership (restrict_ae_eq_of_mutual_ac hQ (hRm a) H.1 H.2)
  have admissible (a : B) : ∃ n : ℕ, ∃ Q : Set (X × Y), MeasurableSet Q ∧
      D a = (G a).restrict Q ∧ physicalRepairDepth Q ≤ (n : ℝ≥0∞) := by
    obtain ⟨Q,hQ,he,hdQ⟩ := a.2.2.2.2.2
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hdQ
    exact ⟨n,Q,hQ,he,hn.le⟩
  let d (a : B) : ℝ≥0∞ := (Nat.find (admissible a) : ℕ)
  have hLeast (a : B) (Q : Set (X × Y)) (hQ : MeasurableSet Q)
      (hE : D a = (G a).restrict Q) (hF' : physicalRepairDepth Q ≠ ⊤) :
      d a ≤ physicalRepairDepth Q := by
    obtain ⟨n,hn⟩ := physicalRepairDepth_finite_isNat Q hF'
    rw [hn]
    exact Nat.cast_le.mpr (Nat.find_min' (admissible a) ⟨Q,hQ,hE,hn.le⟩)
  have hRep (a : B) : ∃ Q : Set (X × Y),
      (∀ᵐ z ∂G a, (a,z) ∈ R ↔ z ∈ Q) ∧ physicalRepairDepth Q ≤ d a := by
    obtain ⟨Q,hQ,he,hdQ⟩ := Nat.find_spec (admissible a)
    have he' : (G a).restrict (Rₐ a) = (G a).restrict Q := (hRes a).symm.trans he
    exact ⟨Q,restrict_ae_eq_of_mutual_ac (hRm a) hQ he'.le.absolutelyContinuous
      he'.ge.absolutelyContinuous,hdQ⟩
  let pp : Kernel B (X × Y) := ⟨fun a => a.1.2.1,
    (measurable_fst.comp measurable_snd).comp measurable_subtype_coe⟩
  have hpp (a : B) : pp a ≪ D a := a.2.2.2.1.trans a.2.2.2.2.1
  have hp' (a : B) : ∀ᵐ z ∂pp a, (a,z) ∈ R :=
    (hpp a).ae_le (hRes a ▸ ae_restrict_mem (hRm a))
  have hpFin : IsFiniteKernel pp := by
    refine ⟨N,by simp,fun a => ?_⟩
    have e := a.2.1 univ
    rw [Measure.fst_univ] at e
    exact e.trans a.1.1.2.2.1
  let pStart : MovingBorelBandPlan R D aa bb :=
    ⟨pp,hpFin,fun a => a.2.1,fun a => a.2.2.1,hp',hpp⟩
  obtain ⟨ρ,U,V,hU,hV,hρ⟩ := moving_borel_controlled_repair_and_cover R hR x₀ y₀ rr ll
    (fun a => by rw [hSlice]; exact (hData (g a)).2.2.1)
    (fun a => by rw [hSlice]; exact (hData (g a)).2.2.2.1)
    (fun a => by rw [hSlice]; exact (hData (g a)).2.2.2.2.1)
    (fun a => by rw [hSlice]; exact (hData (g a)).2.2.2.2.2)
    G (fun a => by rw [hSlice]; exact (hData (g a)).1)
    D hRes aa bb d (by intro a; simp [d]) hRep pStart
  let _ := ρ.finite
  let _ := hpFin
  let K := ρ.law.comap j hj
  let U₀ := (fun z : A × X => (j z.1,z.2)) ⁻¹' U
  let V₀ := (fun z : A × Y => (j z.1,z.2)) ⁻¹' V
  have hPF (a : A) : IsFiniteMeasure (p a) := IsFiniteKernel.isFiniteMeasure (κ:=pp) (j a)
  have hKF (a : A) : IsFiniteMeasure (K a) := IsFiniteKernel.isFiniteMeasure (κ:=ρ.law) (j a)
  refine ⟨hPF,⟨⟨K,hKF,U₀,V₀,((hj.comp measurable_fst).prodMk measurable_snd) hU,
    ((hj.comp measurable_fst).prodMk measurable_snd) hV,
    fun a => ρ.first_le (j a),fun a => ρ.second_le (j a),?_,?_,?_,?_,?_⟩⟩⟩
  · intro a
    have hD' : D (j a) = (F (f a)).restrict {z | (a,z) ∈ S} := hD₀ a
    exact (ρ.band (j a)).ae_le (hD' ▸ ae_restrict_mem (measurable_prodMk_left hS))
  · intro a
    exact (hTD₀ a).ae_le (hρ (j a)).1
  · intro a
    exact (hρ (j a)).2.1
  · intro a
    have hDepth := hLeast (j a) {z | (a,z) ∈ S} (measurable_prodMk_left hS) (hD₀ a) (hd a)
    have hScale : (2*d (j a)+1)*(K a univ-p a univ) ≤
        (2*physicalRepairDepth {z | (a,z) ∈ S}+1)*(K a univ-p a univ) := by gcongr
    exact ((hρ (j a)).2.2).trans hScale
  · intro a b ht ha hb hp' he
    have hf' : f a = f b := Subtype.ext (Prod.ext ht (Prod.ext ha hb))
    have hS' : {z | (a,z) ∈ S} = {z | (b,z) ∈ S} := Set.ext he
    have hD' : D₀ a = D₀ b := by rw [hD₀,hD₀,hf',hS']
    have hj' : j a = j b := Subtype.ext (Prod.ext hf' (Prod.ext hp' hD'))
    change ρ.law (j a) = ρ.law (j b) ∧
      ((fun z => (j a,z)) ⁻¹' U) = ((fun z => (j b,z)) ⁻¹' U) ∧
      ((fun z => (j a,z)) ⁻¹' V) = ((fun z => (j b,z)) ⁻¹' V)
    rw [hj']
    exact ⟨rfl,rfl,rfl⟩

end ExactMovingWitness
#print axioms bounded_borel_repair_from_one_moving_witness


section PointwiseExactMovingWitness
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem BorelWitnessRepair.dominates_every_witness_subplan
    {S : Set (A × (X × Y))} {T p : Kernel A (X × Y)} {α : Kernel A X} {β : Kernel A Y}
    {pFin : ∀ a, IsFiniteMeasure (p a)} (z : BorelWitnessRepair S T p α β pFin)
    (a : A) (q : Measure (X × Y)) (hX : q.fst ≤ α a) (hY : q.snd ≤ β a) (hAC : q ≪ T a) :
    q univ ≤ z.law a univ := by
  rw [← z.exactCost a]
  exact strip_cover_bounds_plan q (α a) (β a) _ _
    (measurable_prodMk_left z.rowBorel) (measurable_prodMk_left z.columnBorel)
    hX hY (hAC.ae_le (z.covers a))

private noncomputable def pasteMovingStrip {Z : Type*} [MeasurableSpace Z]
    (D : ℕ → Set A) (i : A → ℕ) (U : ∀ n, Set (D n × Z)) : Set (A × Z) :=
  ⋃ n, {z : A × Z | i z.1=n} ∩ (fun z : D n × Z => (z.1.1,z.2)) '' U n

private theorem pasteMovingStrip_measurable {Z : Type*} [MeasurableSpace Z]
    (D : ℕ → Set A) (hD : ∀ n, MeasurableSet (D n)) (i : A → ℕ) (hi : Measurable i)
    (U : ∀ n, Set (D n × Z)) (hU : ∀ n, MeasurableSet (U n)) :
    MeasurableSet (pasteMovingStrip D i U) := by
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.inter ((hi.comp measurable_fst) (measurableSet_singleton n))
  exact ((MeasurableEmbedding.subtype_coe (hD n)).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (hU n)

omit [MeasurableSpace A] in
private theorem pasteMovingStrip_mem {Z : Type*} [MeasurableSpace Z]
    (D : ℕ → Set A) (i : A → ℕ) (U : ∀ n, Set (D n × Z))
    (n : ℕ) (a : A) (ha : a ∈ D n) (hi : i a=n) (z : Z) :
    (a,z) ∈ pasteMovingStrip D i U ↔ (⟨a,ha⟩,z) ∈ U n := by
  unfold pasteMovingStrip
  constructor
  · intro h
    obtain ⟨m,hm,⟨v,hv,he⟩⟩ := mem_iUnion.mp h
    have hm' : n=m := hi.symm.trans hm
    clear hm
    subst m
    have hv' : v = (⟨a,ha⟩,z) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : A × Z → Z) he)
    exact hv' ▸ hv
  · intro h
    exact mem_iUnion.mpr ⟨n,hi,⟨(⟨a,ha⟩,z),h,rfl⟩⟩

set_option maxHeartbeats 4300000 in
/-- Printed §7.2.2. Borel moving actual relations and witness laws, with
arbitrary pointwise finite budgets and pointwise finite sharp depth.
Same data gives literal equality of both physical strip sections and
the output law, not just almost-everywhere agreement or shared codes. -/
theorem borel_repair_from_one_witness_exact
    (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y)
    (T p : Kernel A (X × Y)) (α : Kernel A X) (β : Kernel A Y)
    (hTF : ∀ a, IsFiniteMeasure (T a)) (hαF : ∀ a, IsFiniteMeasure (α a))
    (hβF : ∀ a, IsFiniteMeasure (β a))
    (hT : ∀ a, ∀ᵐ z ∂T a, (a,z) ∈ S) (hp : ∀ a, p a ≪ T a)
    (hpX : ∀ a, (p a).fst ≤ α a) (hpY : ∀ a, (p a).snd ≤ β a)
    (hd : ∀ a, physicalRepairDepth {z | (a,z) ∈ S} ≠ ⊤) :
    ∃ (pFin : ∀ a, IsFiniteMeasure (p a)), Nonempty (BorelWitnessRepair S T p α β pFin) := by
  classical
  let D (n : ℕ) := {a : A | T a univ ≤ (n : ℝ≥0∞) ∧
    α a univ ≤ (n : ℝ≥0∞) ∧ β a univ ≤ (n : ℝ≥0∞)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_le (T.measurable_coe MeasurableSet.univ) measurable_const).inter
    ((measurableSet_le (α.measurable_coe MeasurableSet.univ) measurable_const).inter
     (measurableSet_le (β.measurable_coe MeasurableSet.univ) measurable_const))
  have hEx (a : A) : ∃ n, a ∈ D n := by
    let _ := hTF a
    let _ := hαF a
    let _ := hβF a
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt
      (show max (T a univ) (max (α a univ) (β a univ)) ≠ ⊤ from
        max_ne_top (measure_ne_top _ _) (max_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))
    exact ⟨n,(le_max_left _ _).trans hn.le,
      (le_max_left _ _).trans ((le_max_right _ _).trans hn.le),
      (le_max_right _ _).trans ((le_max_right _ _).trans hn.le)⟩
  let i := firstDomain D hEx
  have hi : Measurable i := measurable_first_domain D hD hEx
  have hc (a : A) : a ∈ D (i a) := firstDomain_mem D hEx a
  let T' (n : ℕ) := T.comap (Subtype.val : D n → A) measurable_subtype_coe
  let p' (n : ℕ) := p.comap (Subtype.val : D n → A) measurable_subtype_coe
  let α' (n : ℕ) := α.comap (Subtype.val : D n → A) measurable_subtype_coe
  let β' (n : ℕ) := β.comap (Subtype.val : D n → A) measurable_subtype_coe
  let S' (n : ℕ) : Set (D n × (X × Y)) := (fun z => (z.1.1,z.2)) ⁻¹' S
  have hS' (n : ℕ) : MeasurableSet (S' n) :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) hS
  have hLocal (n : ℕ) := bounded_borel_repair_from_one_moving_witness n (S' n) (hS' n)
    x₀ y₀ (T' n) (p' n) (α' n) (β' n) (fun t => t.2)
    (fun t => hT t.1) (fun t => hp t.1) (fun t => hpX t.1) (fun t => hpY t.1) (fun t => hd t.1)
  choose fin W using hLocal
  let W₀ (n : ℕ) := (W n).some
  let K := physicalKernelPaste D hD i hi hc (fun n => (W₀ n).law)
  let U := pasteMovingStrip D i (fun n => (W₀ n).rowStrip)
  let V := pasteMovingStrip D i (fun n => (W₀ n).columnStrip)
  have hK (n : ℕ) (a : A) (ha : a ∈ D n) (he : i a=n) : K a = (W₀ n).law ⟨a,ha⟩ := by
    subst n
    exact physicalKernelPaste_apply _ _ _ _ _ _ _
  have hU (n : ℕ) (a : A) (ha : a ∈ D n) (he : i a=n) (x : X) :
      (a,x) ∈ U ↔ (⟨a,ha⟩,x) ∈ (W₀ n).rowStrip :=
    pasteMovingStrip_mem _ _ _ _ _ ha he x
  have hV (n : ℕ) (a : A) (ha : a ∈ D n) (he : i a=n) (y : Y) :
      (a,y) ∈ V ↔ (⟨a,ha⟩,y) ∈ (W₀ n).columnStrip :=
    pasteMovingStrip_mem _ _ _ _ _ ha he y
  have hPF (a : A) : IsFiniteMeasure (p a) := fin (i a) ⟨a,hc a⟩
  have hKF (a : A) : IsFiniteMeasure (K a) :=
    (hK (i a) a (hc a) rfl).symm ▸ (W₀ (i a)).finite ⟨a,hc a⟩
  refine ⟨hPF,⟨⟨K,hKF,U,V,pasteMovingStrip_measurable _ hD _ hi _ (fun n => (W₀ n).rowBorel),
    pasteMovingStrip_measurable _ hD _ hi _ (fun n => (W₀ n).columnBorel),
    ?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro a
    rw [hK (i a) a (hc a) rfl]
    exact (W₀ (i a)).firstBudget ⟨a,hc a⟩
  · intro a
    rw [hK (i a) a (hc a) rfl]
    exact (W₀ (i a)).secondBudget ⟨a,hc a⟩
  · intro a
    rw [hK (i a) a (hc a) rfl]
    exact (W₀ (i a)).legal ⟨a,hc a⟩
  · intro a
    filter_upwards [(W₀ (i a)).covers ⟨a,hc a⟩] with z hz
    exact hz.imp ((hU (i a) a (hc a) rfl z.1).mpr) ((hV (i a) a (hc a) rfl z.2).mpr)
  · intro a
    rw [hK (i a) a (hc a) rfl,
      show ((fun z => (a,z)) ⁻¹' U) = ((fun z => (⟨a,hc a⟩,z)) ⁻¹' (W₀ (i a)).rowStrip) from
        Set.ext (hU (i a) a (hc a) rfl),
      show ((fun z => (a,z)) ⁻¹' V) = ((fun z => (⟨a,hc a⟩,z)) ⁻¹' (W₀ (i a)).columnStrip) from
        Set.ext (hV (i a) a (hc a) rfl)]
    exact (W₀ (i a)).exactCost ⟨a,hc a⟩
  · intro a
    have h := (W₀ (i a)).variation ⟨a,hc a⟩
    simpa only [hK (i a) a (hc a) rfl,p',Kernel.comap_apply,S',Set.mem_preimage] using h
  · intro a b hT' hα' hβ' hp' hRel
    have e (n : ℕ) : a ∈ D n ↔ b ∈ D n := by
      change (T a univ ≤ _ ∧ α a univ ≤ _ ∧ β a univ ≤ _) ↔
        (T b univ ≤ _ ∧ α b univ ≤ _ ∧ β b univ ≤ _)
      rw [hT',hα',hβ']
    have he : i a=i b := by
      unfold i firstDomain
      exact @Nat.find_congr' (fun n => a ∈ D n) (fun n => b ∈ D n)
        (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (hEx a) (hEx b)
        (fun {n} => e n)
    let n := i a
    have bD : b ∈ D n := (e n).mp (hc a)
    have hs := (W₀ n).sameData ⟨a,hc a⟩ ⟨b,bD⟩ hT' hα' hβ' hp' hRel
    refine ⟨(hK n a (hc a) rfl).trans (hs.1.trans (hK n b bD he.symm).symm),?_,?_⟩
    · exact (Set.ext (hU n a (hc a) rfl)).trans (hs.2.1.trans (Set.ext (hU n b bD he.symm)).symm)
    · exact (Set.ext (hV n a (hc a) rfl)).trans (hs.2.2.trans (Set.ext (hV n b bD he.symm)).symm)

end PointwiseExactMovingWitness
#print axioms borel_repair_from_one_witness_exact
#print axioms BorelWitnessRepair.dominates_every_witness_subplan


section NoNonemptyAssumption
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Literal printed §7.2.2, including empty standard Borel factors. The
witness is a finite physical measure carried by the moving relation;
the starting physical subplan is witness-continuous and obeys both
actual budgets. The output need not be witness-continuous. -/
theorem printed_repair_from_one_witness
    (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (T p : Kernel A (X × Y)) (α : Kernel A X) (β : Kernel A Y)
    (hTF : ∀ a, IsFiniteMeasure (T a)) (hαF : ∀ a, IsFiniteMeasure (α a))
    (hβF : ∀ a, IsFiniteMeasure (β a))
    (hT : ∀ a, ∀ᵐ z ∂T a, (a,z) ∈ S) (hp : ∀ a, p a ≪ T a)
    (hpX : ∀ a, (p a).fst ≤ α a) (hpY : ∀ a, (p a).snd ≤ β a)
    (hd : ∀ a, physicalRepairDepth {z | (a,z) ∈ S} ≠ ⊤) :
    ∃ (pFin : ∀ a, IsFiniteMeasure (p a)) (z : BorelWitnessRepair S T p α β pFin),
      ∀ a (q : Measure (X × Y)), q.fst ≤ α a → q.snd ≤ β a → q ≪ T a → q univ ≤ z.law a univ := by
  classical
  have h : ∃ (pFin : ∀ a, IsFiniteMeasure (p a)), Nonempty (BorelWitnessRepair S T p α β pFin) := by
    rcases isEmpty_or_nonempty (X × Y) with hEmpty | ⟨⟨x₀,y₀⟩⟩
    · let _ := hEmpty
      have hPF (a : A) : IsFiniteMeasure (p a) := inferInstance
      refine ⟨hPF,⟨⟨0,fun _ => inferInstance,∅,∅,MeasurableSet.empty,MeasurableSet.empty,
        ?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
      · intro a
        simp only [zero_apply,Measure.fst_zero]
        change (⊥ : Measure X) ≤ α a
        exact bot_le
      · intro a
        simp only [zero_apply,Measure.snd_zero]
        change (⊥ : Measure Y) ≤ β a
        exact bot_le
      · intro a; simp
      · intro a; rw [Measure.eq_zero_of_isEmpty (T a)]; simp
      · intro a; simp
      · intro a
        simp [Measure.eq_zero_of_isEmpty (p a),SignedMeasure.totalVariation_zero]
      · intro a b _ _ _ _ _
        exact ⟨rfl,rfl,rfl⟩
    · exact borel_repair_from_one_witness_exact S hS x₀ y₀ T p α β hTF hαF hβF hT hp hpX hpY hd
  obtain ⟨pFin,⟨z⟩⟩ := h
  exact ⟨pFin,z,fun a q hx hy hac => z.dominates_every_witness_subplan a q hx hy hac⟩

end NoNonemptyAssumption
#print axioms printed_repair_from_one_witness

end InvariantsUniversality.Transport.SharpRepair
