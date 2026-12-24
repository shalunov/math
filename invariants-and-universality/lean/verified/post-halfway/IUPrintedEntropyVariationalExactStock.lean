module
public import IUPrintedEntropyBankCombinationStock
public import IUPrintedEntropyFullIncidenceStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set (EntropyAllowed X)}

def countableEntropyInf (I : Set (EntropyAllowed X)) : ℝ≥0∞ :=
  ⨅ B : CountableEntropyBank I, functionEntropy π B.cover

def finiteEntropyInf (I : Set (EntropyAllowed X)) : ℝ≥0∞ :=
  ⨅ B : FiniteEntropyBank I, functionEntropy π B.cover

omit [IsProbabilityMeasure π] in
theorem functionEntropy_ae_congr {a b : X→ℝ} (h : a=ᵐ[π] b) :
    functionEntropy π a=functionEntropy π b :=
  lintegral_congr_ae (h.mono fun _ h=>congrArg extendedLogLoss h)

theorem entropyValue_le_countableInf : entropyValue π I≤countableEntropyInf π I := by
  apply le_iInf
  intro B
  exact (entropyValue_lower π (B.value_in_closedHull π)).trans_eq (functionEntropy_ae_congr π (B.value_read π))

theorem entropyValue_le_finiteInf : entropyValue π I≤finiteEntropyInf π I := by
  apply le_iInf
  intro B
  exact (entropyValue_lower π (subset_closure (B.value_mem π))).trans_eq (functionEntropy_ae_congr π (B.value_read π))

theorem countableEntropyInf_eq_value (hI : I.Nonempty) :
    countableEntropyInf π I=entropyValue π I := by
  refine le_antisymm ?_ (entropyValue_le_countableInf π)
  by_cases hf : entropyValue π I=∞
  · rw [hf]
    exact le_top
  obtain ⟨a,ha,hV,_,hV'⟩ := finiteMin_actual_reciprocal_certificate π hI hf
  let A := positiveEntropyRepresentative π a
  have hA0 := positiveEntropyRepresentative_bounds π a
  have hAM := positiveEntropyRepresentative_measurable π a
  have hFin : functionEntropy π A≠∞ := hV'.trans_ne hf
  obtain ⟨F,hL,hRare⟩ := entropyFiniteApprox_aeAndRare π ha (hV.trans_ne hf)
  obtain ⟨D,hD⟩ := entropy_finite_cost_buffer π hAM hA0 hFin F hL hRare
  rw [←hV']
  refine functionEntropy_le_of_mixes π hAM D.cover_measurable (fun n=>(F n).cover_measurable)
    (fun n x=>((F n).cover_bounds x).1) (fun x=>(hA0 x).1.le) (fun x=>(hA0 x).2) hFin
    (fun x=>(D.cover_bounds x).1) (fun x=>(D.cover_bounds x).2) hD hL ?_
  intro t ht ht1 n
  obtain ⟨B,hB⟩ := CountableEntropyBank.ofFinite (F n)
  obtain ⟨M,hM⟩ := B.combine D ht.le ht1.le
  have hEq : M.cover = entropyMix t (F n).cover D.cover := by
    rw [hM,funext hB]
  rw [←hEq]
  exact iInf_le _ M

theorem finiteEntropyInf_eq_value_of_cover (hI : I.Nonempty) {n : ℕ}
    (J : Fin n→EntropyAllowed X) (hJ : ∀ i,J i∈I)
    (hc : ∀ᵐ x ∂π, ∃ i,x∈(J i).val) :
    entropyValue π I≠∞ ∧ finiteEntropyInf π I=entropyValue π I := by
  obtain ⟨D,hD⟩ := finite_cover_cost_buffer π J hJ hc
  have hf : entropyValue π I≠∞ :=
    ((entropyValue_le_finiteInf π).trans (iInf_le _ D)).trans_lt (lt_top_iff_ne_top.mpr hD) |>.ne
  refine ⟨hf,le_antisymm ?_ (entropyValue_le_finiteInf π)⟩
  obtain ⟨a,ha,hV,_,hV'⟩ := finiteMin_actual_reciprocal_certificate π hI hf
  let A := positiveEntropyRepresentative π a
  have hA0 := positiveEntropyRepresentative_bounds π a
  have hAM := positiveEntropyRepresentative_measurable π a
  have hFin : functionEntropy π A≠∞ := hV'.trans_ne hf
  obtain ⟨F,hL,_⟩ := entropyFiniteApprox_aeAndRare π ha (hV.trans_ne hf)
  rw [←hV']
  refine functionEntropy_le_of_mixes π hAM D.cover_measurable (fun n=>(F n).cover_measurable)
    (fun n x=>((F n).cover_bounds x).1) (fun x=>(hA0 x).1.le) (fun x=>(hA0 x).2) hFin
    (fun x=>(D.cover_bounds x).1) (fun x=>(D.cover_bounds x).2) hD hL ?_
  intro t ht ht1 n
  obtain ⟨B,hB⟩ := (F n).combine π D ht.le ht1.le
  rw [←functionEntropy_ae_congr π hB]
  exact iInf_le _ B

def fullEntropyInf (I : Set (EntropyAllowed X)) : ℝ≥0∞ :=
  ⨅ B : FullEntropyBank π I, functionEntropy π B.cover

theorem fullEntropyInf_ge_certificateSup : certificateSup π I≤fullEntropyInf π I := by
  apply iSup_le
  intro b
  apply le_iInf
  intro B
  exact B.certificate_le_cost b.property

theorem CountableEntropyBank.asFull (B : CountableEntropyBank I) :
    ∃ F : FullEntropyBank π I, F.cover=ᵐ[π] B.cover := by
  let _ : MeasurableSpace I := ⊤
  let e (i : ℕ) : I := ⟨B.sets i,B.allowed i⟩
  let ν := mixtureIndexLaw B.weight
  let _ : IsProbabilityMeasure ν := mixtureIndexLaw_prob _ B.weight_sum
  have hm : Measurable e := fun _ _ => MeasurableSet.of_discrete
  let μ := Measure.map e ν
  let _ : IsProbabilityMeasure μ := ⟨by
    change (Measure.map e ν) univ=1
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let V : Set (I×X) := ⋃ i : ℕ,{e i} ×ˢ (B.sets i).val
  have hV : MeasurableSet V := MeasurableSet.iUnion
    (fun i=>(MeasurableSet.of_discrete (s:={e i})).prod (B.sets i).property)
  have hmR : MeasurableSet (range e) := MeasurableSet.of_discrete
  have hR : ∀ᵐ i ∂μ, i∈range e := by
    rw [ae_iff]
    have he : e ⁻¹' (range e)ᶜ = ∅ := by ext i; simp
    change (Measure.map e ν) (range e)ᶜ=0
    rw [Measure.map_apply hm hmR.compl,he,measure_empty]
  have hSame : actualIncidence I =ᵐ[μ.prod π] V := by
    have hr' : ∀ᵐ p ∂μ.prod π,p.1∈range e :=
      (Measure.ae_prod_iff_ae_ae (hmR.preimage measurable_fst)).mpr (hR.mono fun _ h=>Eventually.of_forall fun _=>h)
    filter_upwards [hr'] with p hp
    apply propext
    obtain ⟨i,hi⟩ := hp
    constructor
    · intro h
      refine mem_iUnion.mpr ⟨i,?_⟩
      refine ⟨mem_singleton_iff.mpr hi.symm,?_⟩
      simpa only [actualIncidence,mem_ofPred_eq,←hi] using h
    · intro q
      obtain ⟨j,hj⟩ := mem_iUnion.mp q
      have he : p.1=e j := mem_singleton_iff.mp hj.1
      change p.2∈p.1.val.val
      rw [he]
      exact hj.2
  let F : FullEntropyBank π I := ⟨⊤,μ,inferInstance,V,hV,hSame⟩
  refine ⟨F,?_⟩
  filter_upwards [F.cover_reads_completed_incidence] with x hx
  unfold FullEntropyBank.cover CountableEntropyBank.cover
  rw [hx]
  change (Measure.map e ν {i | x∈i.val.val}).toReal=(B.coverENN x).toReal
  rw [Measure.map_apply hm MeasurableSet.of_discrete,CountableEntropyBank.coverENN,
    ←countableMixtureCoverage_read]
  rfl

theorem entropy_all_variational_values (hI : I.Nonempty) :
    countableEntropyInf π I=entropyValue π I ∧ fullEntropyInf π I=entropyValue π I ∧
      certificateSup π I=entropyValue π I := by
  have hcn := countableEntropyInf_eq_value π hI
  have hFull : fullEntropyInf π I≤countableEntropyInf π I := by
    apply le_iInf
    intro B
    obtain ⟨F,hF⟩ := B.asFull π
    exact (iInf_le _ F).trans_eq (functionEntropy_ae_congr π hF)
  have hChain := (fullEntropyInf_ge_certificateSup π).trans (hFull.trans_eq hcn)
  exact ⟨hcn,le_antisymm (hFull.trans_eq hcn)
    ((entropyValue_le_certificateSup π hI).trans (fullEntropyInf_ge_certificateSup π)),
    le_antisymm hChain (entropyValue_le_certificateSup π hI)⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropy_all_variational_values
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.finiteEntropyInf_eq_value_of_cover
