
module
public import AnalyticHull
public import SharpRepairBound
public import AnalyticDiffuseCase
public import SimultaneousLocalTransfer
import all SimultaneousLocalTransfer
import all SharpRepairFrontierMaps
import all AnalyticDiffuseCase
import all SharpRepairPhysicalAccount
import all SharpRepairFrontierFractional
public section
open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
namespace InvariantsUniversality.Transport.InvertibleSampler

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

def analyticCrossing (F : Setoid X) (A B : Set X) : Set (X × X) :=
  {p | p.1∈A ∧ p.2∈B ∧ F.r p.1 p.2}

private theorem analyticCrossing_analytic (F : Setoid X) (hF : AnalyticSet (graphOf F))
    {A B : Set X} (mA : MeasurableSet A) (mB : MeasurableSet B) :
    AnalyticSet (analyticCrossing F A B) := by
  rw [show analyticCrossing F A B = (A ×ˢ B) ∩ graphOf F by
    ext p
    exact and_assoc.symm]
  exact analytic_inter (mA.prod mB).analyticSet hF

omit [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem analyticCrossing_depth_zero (F : Setoid X) (A B : Set X) :
    physicalRepairDepth (analyticCrossing F A B)=0 := by
  apply le_antisymm _ zero_le
  apply (physicalRepairDepth_le_iff _ _).2
  intro q hAlt hFree
  match q with
  | [] => simp
  | [u] => simp
  | u::v::rest =>
    have hu := hAlt.2.1 u (by simp)
    have hv := hAlt.2.1 v (by simp)
    have hb := hAlt.2.2 (v.1,u.2) (by simp [pathBackward])
    have hcross : (u.1,v.2) ∈ analyticCrossing F A B :=
      ⟨hu.1,hv.2.1,F.trans hu.2.2 (F.trans (F.symm hb.2.2) hv.2.2)⟩
    exact (hFree [] u [] v rest rfl hcross).elim

set_option maxHeartbeats 2700000 in
/-- If all invariant Borel sets have mass 0/1 and A and B have equal
mass, the physical crossing problem has a full plan under either
literal restricted marginal. Neither F nor its orbits need be Borel. -/
theorem ergodic_analytic_equal_mass_crossing_plan (μ : Measure X) [IsProbabilityMeasure μ]
    (x₀ : X) (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (hErg : ∀ D : Set X, MeasurableSet D →
      (∀ x ∈ D, ∀ y, F.r x y → y∈D) → μ D=0 ∨ μ D=1)
    (A B : Set X) (mA : MeasurableSet A) (mB : MeasurableSet B) (heq : μ A=μ B) :
    ∃ P : PhysicalFeasiblePlan (μ.restrict A) (μ.restrict B) (analyticCrossing F A B),
      P.law.fst=μ.restrict A ∧ P.law.snd=μ.restrict B := by
  let S := analyticCrossing F A B
  have hS : AnalyticSet S := analyticCrossing_analytic F hF mA mB
  let P₀ : PhysicalFeasiblePlan (μ.restrict A) (μ.restrict B) S :=
    ⟨0,by rw [Measure.fst_zero]; exact Measure.zero_le _,
      by rw [Measure.snd_zero]; exact Measure.zero_le _,by simp⟩
  have hD : physicalRepairDepth S ≠ ⊤ := by
    rw [analyticCrossing_depth_zero]
    exact ENNReal.zero_ne_top
  obtain ⟨P,hVal,_⟩ := physical_repair_attains_global_optimum hS x₀ x₀ P₀ hD
  have hUp (q : Measure (X×X)) [IsFiniteMeasure q] (h₁ : q.fst≤μ) (h₂ : q.snd≤μ)
      (hh : ∀ᵐ p ∂q, p∈S) : q univ≤P.law univ := by
    have hQa : ∀ᵐ x ∂q.fst, x∈A := (ae_map_iff measurable_fst.aemeasurable mA).2
      (hh.mono fun _ h => h.1)
    have hQb : ∀ᵐ x ∂q.snd, x∈B := (ae_map_iff measurable_snd.aemeasurable mB).2
      (hh.mono fun _ h => h.2.1)
    have ha : q.fst≤μ.restrict A := by
      rw [← Measure.restrict_eq_self_of_ae_mem hQa]
      exact Measure.restrict_mono Subset.rfl h₁
    have hb : q.snd≤μ.restrict B := by
      rw [← Measure.restrict_eq_self_of_ae_mem hQb]
      exact Measure.restrict_mono Subset.rfl h₂
    exact (le_iSup (fun P : PhysicalFeasiblePlan (μ.restrict A) (μ.restrict B) S =>
      P.law univ) ⟨q,ha,hb,hh⟩).trans_eq hVal.symm
  have hMeasure : P.law univ=μ A := by
    apply le_antisymm
    · have h := P.first univ
      rwa [Measure.fst_univ,Measure.restrict_apply_univ] at h
    · by_contra! hlt
      obtain ⟨C,D,mC,mD,hCov,hCost⟩ := pointwise_strips_of_analytic_subplan_upper_bound
        μ μ S hS (P.law univ) (measure_ne_top _ _) hUp
      have hlt₁ : μ C < μ A := (le_add_right le_rfl).trans_lt (hCost.trans_lt hlt)
      have hlt₂ : μ D < μ B := by
        rw [← heq]
        exact (le_add_left le_rfl).trans_lt (hCost.trans_lt hlt)
      have ha (S T : Set X) (h : μ T < μ S) : 0 < μ (S \ T) := by
        by_contra! hzero
        have hz : μ (S \ T)=0 := le_antisymm hzero zero_le
        have hh := measure_le_inter_add_sdiff μ S T
        rw [hz,add_zero] at hh
        exact (not_le.mpr h) (hh.trans (measure_mono inter_subset_right))
      have hs (x : X) (hx : x∈A\C) (y : X) (hy : y∈B\D) : ¬ F.r x y := by
        intro h
        rcases hCov (show (x,y)∈S from ⟨hx.1,hy.1,h⟩) with h|h
        · exact hx.2 h.1
        · exact hy.2 h.2
      obtain ⟨U,hU,hV,mU,hInv⟩ :=
        exists_invariant_borel_separator hF (mA.diff mC).analyticSet
          (mB.diff mD).analyticSet hs
      rcases hErg U mU hInv with h0|h1
      · exact not_lt_of_ge ((measure_mono hU).trans_eq h0) (ha A C hlt₁)
      · have hUc : μ Uᶜ=0 := by rw [measure_compl mU (measure_ne_top _ _),measure_univ,h1,tsub_self]
        have hsub : B\D ⊆ Uᶜ := fun x hx hu => disjoint_left.mp hV hu hx
        exact not_lt_of_ge ((measure_mono hsub).trans_eq hUc) (ha B D hlt₂)
  refine ⟨P,Measure.eq_of_le_of_measure_univ_eq P.first ?_,
    Measure.eq_of_le_of_measure_univ_eq P.second ?_⟩
  · rw [Measure.fst_univ,Measure.restrict_apply_univ,hMeasure]
  · rw [Measure.snd_univ,Measure.restrict_apply_univ,hMeasure,heq]

#print axioms analyticCrossing_depth_zero
#print axioms ergodic_analytic_equal_mass_crossing_plan

private theorem physicalConullIso_has_total_versions {U X : Type*}
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure U} {ν : Measure X} {f : U → X} (h : IsPhysicalConullIso μ ν f) :
    ∃ J : TransferIso μ ν, J.toFun=f := by
  obtain ⟨hf,D,mD,hD,hInj,_,hRange⟩ := h
  let _ : StandardBorelSpace D := mD.standardBorel
  let j : D → X := D.domRestrict f
  have hme : MeasurableEmbedding j :=
    (hf.measurable.comp measurable_subtype_coe).measurableEmbedding hInj.injective
  let g := Function.extend j Subtype.val (fun _ => Classical.choice ‹Nonempty U›)
  have mg : Measurable g := hme.measurable_extend measurable_subtype_coe measurable_const
  have hL : ∀ᵐ a ∂μ, g (f a)=a := hD.mono (fun a ha => hme.injective.extend_apply _ _ ⟨a,ha⟩)
  have hR : ∀ᵐ x ∂ν, f (g x)=x := by
    filter_upwards [hRange] with x hx
    obtain ⟨a,ha,rfl⟩ := hx
    change f (g (j ⟨a,ha⟩))=j ⟨a,ha⟩
    rw [show g (j ⟨a,ha⟩)=a from hme.injective.extend_apply _ _ ⟨a,ha⟩]
    rfl
  have hg : MeasurePreserving g ν μ := by
    refine ⟨mg,?_⟩
    rw [← hf.map_eq,Measure.map_map mg hf.measurable]
    exact (Measure.map_congr hL).trans Measure.map_id
  exact ⟨⟨f,g,hf,hg,hL,hR⟩,rfl⟩

private theorem analytic_rectify_involution (μ : Measure X) [IsFiniteMeasure μ]
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (t : X → X) (ht : MeasurePreserving t μ μ)
    (hS : ∀ᵐ x ∂μ, F.r x (t x)) (hI : ∀ᵐ x ∂μ, t (t x)=x) :
    ∃ t' : X → X, MeasurePreserving t' μ μ ∧ Involutive t' ∧
      (∀ x, F.r x (t' x)) ∧ t' =ᵐ[μ] t := by
  classical
  let j (x : X) := (x,t x)
  have hj : Measurable j := measurable_id.prodMk ht.measurable
  have hEmb : MeasurableEmbedding j := hj.measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
  let ν := μ.map j
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hA : ∀ᵐ z ∂ν, z∈graphOf F := hEmb.ae_map_iff.2 hS
  obtain ⟨D,mD,hD,hD₀⟩ := analytic_borel_carrier ν hF (by rwa [ae_iff] at hA)
  have hDA : ∀ᵐ x ∂μ, j x∈D := hEmb.ae_map_iff.1 (ae_iff.2 hD₀)
  let C := {x | t (t x)=x ∧ j x∈D}
  have mC : MeasurableSet C := (measurableSet_eq_fun (ht.measurable.comp ht.measurable)
    measurable_id).inter (hj mD)
  have hC : ∀ᵐ x ∂μ, x∈C := hI.and hDA
  let B := C∩t⁻¹'C
  have mB : MeasurableSet B := mC.inter (ht.measurable mC)
  have hB : ∀ᵐ x ∂μ, x∈B := hC.and (ae_transport_preserving (P:=fun x => x∈C) ht hC)
  let t' := fun x => if x∈B then t x else x
  have he : t'=ᵐ[μ]t := hB.mono (fun _ h => ite_eq_left h)
  refine ⟨t',⟨ht.measurable.ite mB measurable_id,(Measure.map_congr he).trans ht.map_eq⟩,?_,?_,he⟩
  · intro x
    by_cases hx : x∈B
    · have hy : t x∈B := ⟨hx.2,by change t (t x)∈C; rw [hx.1.1]; exact hx.1⟩
      simp only [t',ite_eq_left hx,ite_eq_left hy]
      exact hx.1.1
    · simp [t',hx]
  · intro x
    by_cases hx : x∈B
    · rw [show t' x=t x from ite_eq_left hx]
      exact hD hx.1.2
    · rw [show t' x=x from ite_eq_right hx]

set_option maxHeartbeats 3600000 in
theorem replay_analytic_symmetric_color_pairs {A : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure A) [SigmaFinite η] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (c : X → ℕ) (mc : Measurable c) (ρ : Measure (X×X)) [IsProbabilityMeasure ρ]
    (hρ : ρ.fst=μ) (hSym : ρ.map (Prod.swap : X×X → X×X)=ρ)
    (hOrb : ∀ᵐ p ∂ρ, F.r p.1 p.2) :
    ∃ t : X → X, MeasurePreserving t μ μ ∧ Involutive t ∧ (∀ x, F.r x (t x)) ∧
      μ.map (fun x => (c x,c (t x))) = ρ.map (fun p => (c p.1,c p.2)) := by
  classical
  let Z := (X × X) × Stream
  let law := ρ.prod (fair ℕ)
  have hx₀ : Nonempty X := by
    by_contra h
    have hu : (univ : Set X)=∅ := eq_empty_iff_forall_notMem.2 fun x _ => h ⟨x⟩
    exact one_ne_zero (show (1 : ℝ≥0∞)=0 by rw [← measure_univ (μ:=μ),hu,measure_empty])
  let _ : Nonempty Z := ⟨((Classical.choice hx₀,Classical.choice hx₀),fun _ => false)⟩
  have hY : MeasurePreserving (Prod.fst : X×X → X) ρ μ := ⟨measurable_fst,hρ⟩
  let σ : Z → Z := Prod.map (Prod.swap : X×X → X×X) id
  have iσ : Involutive σ := fun _ => rfl
  have pσ : MeasurePreserving σ law law := ⟨measurable_swap.prodMap measurable_id,by
    change ((ρ.prod (fair ℕ)).map σ) = _
    rw [← Measure.map_prod_map ρ (fair ℕ) measurable_swap measurable_id,hSym,Measure.map_id]⟩
  obtain ⟨j,hj,hRead,_,_⟩ := printed_simultaneous_transfer_with_local_requests
    (I:=Empty) (K:=Empty) η ρ μ Chart hY mc
    (p:=fun i => nomatch i) (fun i => nomatch i) (E:=fun k => nomatch k)
    (fun k => nomatch k) (fun k => nomatch k) (ℓ:=fun _ => 0) measurable_const
    (fun _ => univ) (fun _ => MeasurableSet.univ) (ae_of_all _ (fun _ => mem_univ _))
        (fun _ => 0) (fun _ => 0) (fun _ => by simp) (fun _ => Measure.AbsolutelyContinuous.zero _)
    (fun _ _ => Classical.choice hx₀) (fun _ => measurable_const)
    (fun _ => ∅) (fun _ => MeasurableSet.empty) univ MeasurableSet.univ
    (ae_of_all _ (fun _ => mem_univ _)) (fun _ _ _ _ _ => measure_empty)
  obtain ⟨J,hJ⟩ := physicalConullIso_has_total_versions hj
  rw [← hJ] at hRead
  let q := Prod.fst ∘ Chart.invFun
  let y (z : Z) := z.1.1
  have fP : MeasurePreserving (Prod.fst : Z → X×X) law ρ := ⟨measurable_fst,by
    rw [show law.map Prod.fst=(ρ.prod (fair ℕ)).map Prod.fst from rfl,
      Measure.map_fst_prod,measure_univ,one_smul]⟩
  have py : MeasurePreserving y law μ := hY.comp fP
  have hFC : ∀ᵐ x ∂μ, Chart.invFun x ∈ C := ae_transport_preserving
    (P:=fun z => z∈C) Chart.invPreserving hC
  have hSame : ∀ᵐ z ∂law, F.r (y z) (J.toFun z) := by
    filter_upwards [hRead,ae_transport_preserving py hFC,
      ae_transport_preserving J.preserving hFC,
      ae_transport_preserving py Chart.rightInv,
      ae_transport_preserving J.preserving Chart.rightInv] with z hz hp hq hp' hq'
    have h := hFib _ _ hp hq (congrArg Prod.fst hz.1).symm
    rwa [hp',hq'] at h
  have hOld : ∀ᵐ z ∂law, F.r z.1.1 z.1.2 :=
    ae_transport_preserving (P:=fun p : X×X => F.r p.1 p.2) fP hOrb
  have hJOrb : ∀ᵐ z ∂law, F.r (J.toFun z) (J.toFun (σ z)) := by
    filter_upwards [hSame,ae_transport_preserving pσ hSame,hOld] with z h1 h2 h3
    exact F.trans (F.symm h1) (F.trans h3 h2)
  let raw (x : X) := J.toFun (σ (J.invFun x))
  have hRaw : MeasurePreserving raw μ μ := J.preserving.comp (pσ.comp J.invPreserving)
  have hR : ∀ᵐ x ∂μ, F.r x (raw x) := by
    filter_upwards [J.rightInv,ae_transport_preserving J.invPreserving hJOrb] with x h1 h2
    change F.r (J.toFun (J.invFun x)) (raw x) at h2
    rwa [h1] at h2
  have hI : ∀ᵐ x ∂μ, raw (raw x)=x := by
    filter_upwards [J.rightInv,ae_transport_preserving (pσ.comp J.invPreserving) J.leftInv] with x h1 h2
    change J.invFun (J.toFun (σ (J.invFun x))) = σ (J.invFun x) at h2
    change J.toFun (σ (J.invFun (J.toFun (σ (J.invFun x)))))=x
    rw [h2,iσ,h1]
  obtain ⟨t,ht,hi,hT,he⟩ := analytic_rectify_involution μ F hF raw hRaw hR hI
  have hTF : ∀ᵐ z ∂law, t (J.toFun z)=J.toFun (σ z) := by
    filter_upwards [ae_transport_preserving J.preserving he,J.leftInv] with z hg h
    rw [hg]
    change J.toFun (σ (J.invFun (J.toFun z)))=_
    rw [h]
  have hs : ∀ᵐ z ∂law, c (J.toFun z)=c (y z) :=
    hRead.mono fun _ h => congrArg Prod.snd h.1
  have hs' : ∀ᵐ z ∂law, c (J.toFun (σ z))=c z.1.2 :=
    ae_transport_preserving pσ hs
  refine ⟨t,ht,hi,hT,?_⟩
  have m₁ : Measurable (fun x => (c x,c (t x))) := mc.prodMk (mc.comp ht.measurable)
  have m₂ : Measurable (fun p : X×X => (c p.1,c p.2)) :=
    (mc.comp measurable_fst).prodMk (mc.comp measurable_snd)
  rw [← J.preserving.map_eq,Measure.map_map m₁ J.preserving.measurable]
  conv_rhs => rw [← fP.map_eq,Measure.map_map m₂ measurable_fst]
  apply Measure.map_congr
  filter_upwards [hTF,hs,hs'] with z h1 h2 h3
  exact Prod.ext h2 ((congrArg c h1).trans h3)

#print axioms replay_analytic_symmetric_color_pairs


set_option maxHeartbeats 3400000 in
theorem ergodic_analytic_equal_mass_exchange {A : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure A) [SigmaFinite η] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (hErg : ∀ D : Set X, MeasurableSet D →
      (∀ x ∈ D, ∀ y, F.r x y → y∈D) → μ D=0 ∨ μ D=1)
    (U V : Set X) (mU : MeasurableSet U) (mV : MeasurableSet V)
    (hD : Disjoint U V) (hM : μ U=μ V) :
    ∃ t : X → X, MeasurePreserving t μ μ ∧ Involutive t ∧ (∀ x, F.r x (t x)) ∧
      MeasurePreserving t (μ.restrict U) (μ.restrict V) ∧
      MeasurePreserving t (μ.restrict V) (μ.restrict U) := by
  classical
  have hx : Nonempty X := by
    by_contra h
    have hu : (univ : Set X)=∅ := eq_empty_iff_forall_notMem.2 fun x _ => h ⟨x⟩
    exact one_ne_zero (show (1 : ℝ≥0∞)=0 by rw [← measure_univ (μ:=μ),hu,measure_empty])
  obtain ⟨P,hPU,hPV⟩ := ergodic_analytic_equal_mass_crossing_plan μ (Classical.choice hx)
    F hF hErg U V mU mV hM
  let p := P.law
  let σ : X×X → X×X := Prod.swap
  let diag (x : X) := (x,x)
  have md : Measurable diag := measurable_id.prodMk measurable_id
  let δ := μ.restrict (U∪V)ᶜ
  let ρ := p + p.map σ + δ.map diag
  have hs₁ : (p.map σ).fst=p.snd := by
    change (p.map σ).map Prod.fst=p.map Prod.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hd₁ : (δ.map diag).fst=δ := by
    change (δ.map diag).map Prod.fst=δ
    rw [Measure.map_map measurable_fst md]
    exact Measure.map_id
  have hρF : ρ.fst=μ := by
    change (p+p.map σ+δ.map diag).fst=μ
    rw [Measure.fst_add,Measure.fst_add,hs₁,hd₁]
    change P.law.fst+P.law.snd+δ=μ
    rw [hPU,hPV,← Measure.restrict_union hD mV]
    exact Measure.restrict_add_restrict_compl (mU.union mV)
  have hρS : ρ.map σ=ρ := by
    change (p+p.map σ+δ.map diag).map σ=_
    rw [Measure.map_add _ _ measurable_swap,Measure.map_add _ _ measurable_swap,
      Measure.map_map measurable_swap measurable_swap,Measure.map_map measurable_swap md]
    change p.map σ+p.map id+δ.map diag=ρ
    rw [Measure.map_id,add_comm (p.map σ) p]
  let _ : IsProbabilityMeasure ρ := ⟨by rw [← Measure.fst_univ,hρF,measure_univ]⟩
  have hP : ∀ᵐ z ∂p, z.1∈U ∧ z.2∈V ∧ F.r z.1 z.2 := P.carried
  have hS : ∀ᵐ z ∂p.map σ, z.1∈V ∧ z.2∈U ∧ F.r z.1 z.2 :=
    (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X).measurableEmbedding.ae_map_iff.2
      (hP.mono fun _ h => ⟨h.2.1,h.1,F.symm h.2.2⟩)
  have hDiag : ∀ᵐ z ∂δ.map diag, z.1=z.2 :=
    (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
      (ae_of_all _ (fun _ => rfl))
  have hFO : ∀ᵐ z ∂ρ, F.r z.1 z.2 := ae_add_measure_iff.2
    ⟨ae_add_measure_iff.2 ⟨hP.mono (fun _ h => h.2.2),hS.mono (fun _ h => h.2.2)⟩,
      hDiag.mono (fun z h => h ▸ F.refl z.1)⟩
  let c (x : X) : ℕ := if x∈U then 1 else if x∈V then 2 else 0
  have mc : Measurable c := measurable_const.ite mU (measurable_const.ite mV measurable_const)
  obtain ⟨t,ht,hI,hTf,hColor⟩ :=
    replay_analytic_symmetric_color_pairs μ η Chart F hF C hC hFib c mc ρ hρF hρS hFO
  have hc1 (x : X) : c x=1 ↔ x∈U := by
    by_cases h : x∈U <;> by_cases h' : x∈V <;> simp [c,h,h']
  have hc2 (x : X) : c x=2 ↔ x∈V := by
    by_cases h : x∈U
    · have h' : x∉V := fun h' => disjoint_left.mp hD h h'
      simp [c,h,h']
    · by_cases h' : x∈V <;> simp [c,h,h']
  have hPmass : p (U ×ˢ V)=μ U := by
    have hAE : ∀ᵐ z ∂p, z∈U ×ˢ V := hP.mono (fun _ h => ⟨h.1,h.2.1⟩)
    have he : p (U ×ˢ V)=p univ := measure_congr (hAE.mono fun _ h => propext ⟨
      fun _ => mem_univ _,fun _ => h⟩)
    rw [he,← Measure.fst_univ,show p.fst=P.law.fst from rfl,hPU,Measure.restrict_apply_univ]
  have hTransport : μ (U∩t⁻¹'V)=μ U := by
    have e := congrArg (fun q : Measure (ℕ×ℕ) => q {(1,2)}) hColor
    have m₁ : Measurable (fun x => (c x,c (t x))) := mc.prodMk (mc.comp ht.measurable)
    have m₂ : Measurable (fun p : X×X => (c p.1,c p.2)) :=
      (mc.comp measurable_fst).prodMk (mc.comp measurable_snd)
    rw [Measure.map_apply m₁ (measurableSet_singleton _),Measure.map_apply m₂
      (measurableSet_singleton _)] at e
    have he1 : (fun x => (c x,c (t x))) ⁻¹' {(1,2)} = U∩t⁻¹'V := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq,hc1,hc2,mem_inter_iff]
    have he2 : (fun p : X×X => (c p.1,c p.2)) ⁻¹' {(1,2)} = U ×ˢ V := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq,hc1,hc2,mem_prod]
    rw [he1,he2] at e
    rw [e]
    change (p+p.map σ+δ.map diag) (U ×ˢ V)=_
    rw [Measure.add_apply,Measure.add_apply,hPmass,Measure.map_apply md (mU.prod mV)]
    have hz : (p.map σ) (U ×ˢ V)=0 := by
      have hBad : ∀ᵐ z ∂p.map σ, z ∉ U ×ˢ V :=
        hS.mono fun _ hp hx => disjoint_left.mp hD hx.1 hp.1
      have he : {z | ¬ z ∉ U ×ˢ V} = U ×ˢ V := by ext z; simp
      rwa [ae_iff,he] at hBad
    have hd : diag ⁻¹' (U ×ˢ V)=∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => disjoint_left.mp hD hx.1 hx.2
    rw [hz,hd,measure_empty,add_zero,add_zero]
  have hpre : μ (t⁻¹'V)=μ V := (Measure.map_apply ht.measurable mV).symm.trans
    (congrArg (fun μ' : Measure X => μ' V) ht.map_eq)
  have eqU : μ.restrict (U∩t⁻¹'V)=μ.restrict U :=
    Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono inter_subset_left le_rfl)
      (by rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,hTransport])
  have eqV : μ.restrict (U∩t⁻¹'V)=μ.restrict (t⁻¹'V) :=
    Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono inter_subset_right le_rfl)
      (by rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,hTransport,hpre,hM])
  have hTP : MeasurePreserving t (μ.restrict U) (μ.restrict V) := ⟨ht.measurable,by
    rw [← eqU,eqV,← Measure.restrict_map ht.measurable mV, ht.map_eq]⟩
  have hTP' : MeasurePreserving t (μ.restrict V) (μ.restrict U) := ⟨ht.measurable,by
    rw [← hTP.map_eq,Measure.map_map ht.measurable ht.measurable]
    have he : t∘t=id := funext hI
    rw [he,Measure.map_id]⟩
  exact ⟨t,ht,hI,hTf,hTP,hTP'⟩

#print axioms ergodic_analytic_equal_mass_exchange


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem diffuse_chart_nullSingleton {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    (μ : Measure X) (η : Measure A) [SigmaFinite η]
    (Chart : TransferIso (η.prod (fair ℕ)) μ) : NullSingletonClass μ := by
  constructor
  intro x
  have h : ({x} : Set X) ⊆ Chart.invFun ⁻¹' {Chart.invFun x} := by
    rintro y hy
    rw [mem_singleton_iff] at hy
    subst y
    exact mem_singleton _
  apply measure_mono_null h
  rw [← Measure.map_apply Chart.invPreserving.measurable (measurableSet_singleton _),
    Chart.invPreserving.map_eq]
  have e : ({Chart.invFun x} : Set (A×Stream)) =
      { (Chart.invFun x).1 } ×ˢ { (Chart.invFun x).2 } := by
    ext z
    simp [Prod.ext_iff]
  rw [e,Measure.prod_prod,show (fair ℕ) {(Chart.invFun x).2}=0 from measure_singleton _,mul_zero]

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 1200000 in
theorem atomless_borel_subset_exact_measure [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {D : Set X} (mD : MeasurableSet D) (r : ℝ≥0∞) (hr : r≤μ D) :
    ∃ B : Set X, MeasurableSet B ∧ B⊆D ∧ μ B=r := by
  by_cases hn : μ D=0
  · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_⟩
    rw [measure_empty]
    exact le_antisymm zero_le (hr.trans_eq hn)
  · have hN : Nonempty X := by
      by_contra h
      have he : D=∅ := eq_empty_iff_forall_notMem.2 fun x _ => h ⟨x⟩
      exact hn (he ▸ measure_empty)
    let _ : Nonempty X := hN
    let d := (μ D)⁻¹
    have hd : d≠0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    have hdT : d≠⊤ := ENNReal.inv_ne_top.mpr hn
    let μ' := d • μ.restrict D
    let _ : IsProbabilityMeasure μ' := ⟨by
      change (d • μ.restrict D) univ=1
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)⟩
    let _ : NullSingletonClass μ' := ⟨by
      intro x
      change (d • μ.restrict D) {x} = 0
      rw [Measure.smul_apply,measure_singleton,smul_zero]⟩
    obtain ⟨U,_,hU,_,_,_⟩ := exists_unconditional_uniform_iso μ'
    let s := d*r
    have hs : s≤1 := by
      calc
        s ≤ d*μ D := by dsimp only [s]; gcongr
        _ = 1 := ENNReal.inv_mul_cancel hn (measure_ne_top _ _)
    have hsT : s≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    let B := D∩U⁻¹' Iic s.toReal
    refine ⟨B,mD.inter (hU.measurable measurableSet_Iic),inter_subset_left,?_⟩
    have e := congrArg (fun μ : Measure ℝ => μ (Iic s.toReal)) hU.map_eq
    rw [Measure.map_apply hU.measurable measurableSet_Iic,
      uniformReal_Iic _ ENNReal.toReal_nonneg (by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs),ENNReal.ofReal_toReal hsT] at e
    change (d • μ.restrict D) (U ⁻¹' Iic s.toReal)=s at e
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hU.measurable measurableSet_Iic),
      inter_comm] at e
    exact (ENNReal.mul_right_inj hd hdT).mp e

#print axioms diffuse_chart_nullSingleton
#print axioms atomless_borel_subset_exact_measure


def FiniteTapeChanges (a b : Stream) : Prop := {n | a n ≠ b n}.Finite

theorem finiteTapeChanges_refl (a : Stream) : FiniteTapeChanges a a := by
  simp [FiniteTapeChanges]

theorem finiteTapeChanges_symm {a b : Stream} (h : FiniteTapeChanges a b) :
    FiniteTapeChanges b a := by simpa [FiniteTapeChanges,ne_comm] using h

theorem finiteTapeChanges_trans {a b c : Stream} (h : FiniteTapeChanges a b)
    (h' : FiniteTapeChanges b c) : FiniteTapeChanges a c :=
  (h.union h').subset (fun i hi => by
    by_cases h₂ : a i=b i
    · exact Or.inr fun h₃ => hi (h₂.trans h₃)
    · exact Or.inl h₂)

def splitFairTape (u : Stream) : Stream×Stream :=
  (fun i => u (2*i),fun i => u (2*i+1))

def joinFairTape (p : Stream×Stream) : Stream :=
  fun i => if i%2=0 then p.1 (i/2) else p.2 (i/2)

theorem join_split_fair (u : Stream) : joinFairTape (splitFairTape u)=u := by
  funext i
  by_cases h : i%2=0
  · simp only [joinFairTape,ite_eq_left h,splitFairTape]
    congr
    omega
  · simp only [joinFairTape,ite_eq_right h,splitFairTape]
    congr
    omega

theorem split_join_fair (p : Stream×Stream) : splitFairTape (joinFairTape p)=p := by
  apply Prod.ext <;> funext i
  · simp [splitFairTape,joinFairTape]
  · have hd : (2*i+1)/2=i := by omega
    simp [splitFairTape,joinFairTape,hd]

theorem splitTape_preserves : MeasurePreserving splitFairTape (fair ℕ) ((fair ℕ).prod (fair ℕ)) := by
  have hm : Measurable splitFairTape :=
    (measurable_pi_iff.2 (fun i => measurable_pi_apply (2*i))).prodMk
      (measurable_pi_iff.2 (fun i => measurable_pi_apply (2*i+1)))
  refine ⟨hm,?_⟩
  let e (p : Fin 2 × ℕ) := 2*p.2+p.1.val
  have he : Injective e := by
    rintro ⟨a,m⟩ ⟨b,n⟩ h
    change 2*m+a.val=2*n+b.val at h
    have h1 := a.isLt
    have h2 := b.isLt
    apply Prod.ext
    · change a=b
      exact Fin.ext (by omega)
    · change m=n
      omega
  have h := fair_pair_map ℕ e he (fun _ _ => false)
  have heq (x : Stream) : shift (fun _ => false) x=x := by funext i; simp [shift]
  change (fair ℕ).map (fun x : Stream => (fun n => x (2*n),fun n => x (2*n+1))) = _
  simpa [e,heq] using h

theorem joinTape_measurable : Measurable joinFairTape := by
  apply measurable_pi_iff.2
  intro i
  have h₁ : Measurable (fun p : Stream×Stream => p.1 (i/2)) :=
    (measurable_pi_apply (i/2)).comp measurable_fst
  have h₂ : Measurable (fun p : Stream×Stream => p.2 (i/2)) :=
    (measurable_pi_apply (i/2)).comp measurable_snd
  by_cases hi : i%2=0
  · simpa [joinFairTape,hi] using h₁
  · simpa [joinFairTape,hi] using h₂

theorem joinTape_preserves : MeasurePreserving joinFairTape ((fair ℕ).prod (fair ℕ)) (fair ℕ) := by
  refine ⟨joinTape_measurable,?_⟩
  rw [← splitTape_preserves.map_eq,
    Measure.map_map joinTape_measurable splitTape_preserves.measurable]
  have he : joinFairTape ∘ splitFairTape=id := funext join_split_fair
  rw [he,Measure.map_id]

def finiteTapeShift (s : Finset ℕ) (x : Stream) : Stream :=
  shift (fun i => decide (i∈s)) x

theorem finiteChanges_iff_finite_shift (x y : Stream) :
    FiniteTapeChanges x y ↔ ∃ s : Finset ℕ, y=finiteTapeShift s x := by
  classical
  constructor
  · intro h
    refine ⟨h.toFinset,?_⟩
    funext i
    have hi : (i ∈ h.toFinset) ↔ x i≠y i := h.mem_toFinset
    change y i = Bool.xor (decide (i∈h.toFinset)) (x i)
    by_cases he : x i=y i
    · have hn : i∉h.toFinset := fun hm => hi.1 hm he
      rw [decide_eq_false hn,← he]
      cases x i <;> rfl
    · have hp : i∈h.toFinset := hi.2 he
      rw [decide_eq_true hp]
      cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro ⟨s,rfl⟩
    apply s.finite_toSet.subset
    intro i h
    by_contra! hn
    have hn' : i∉s := hn
    apply h
    change x i = Bool.xor (decide (i∈s)) (x i)
    rw [decide_eq_false hn']
    cases x i <;> rfl

def TwoTapeChanges (x y : Stream×Stream) : Prop :=
  FiniteTapeChanges x.1 y.1 ∧ FiniteTapeChanges x.2 y.2

def moveTwoTapes (k : Finset ℕ × Finset ℕ) (z : Stream×Stream) : Stream×Stream :=
  (finiteTapeShift k.1 z.1,finiteTapeShift k.2 z.2)

theorem twoTapeChanges_iff_move (x y : Stream×Stream) :
    TwoTapeChanges x y ↔ ∃ k, y=moveTwoTapes k x := by
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨s,hs⟩ := (finiteChanges_iff_finite_shift _ _).1 hx
    obtain ⟨t,ht⟩ := (finiteChanges_iff_finite_shift _ _).1 hy
    exact ⟨(s,t),Prod.ext hs ht⟩
  · rintro ⟨⟨s,t⟩,rfl⟩
    exact ⟨(finiteChanges_iff_finite_shift _ _).2 ⟨s,rfl⟩,
      (finiteChanges_iff_finite_shift _ _).2 ⟨t,rfl⟩⟩

theorem moveTwoTapes_preserves (k : Finset ℕ × Finset ℕ) :
    MeasurePreserving (moveTwoTapes k) ((fair ℕ).prod (fair ℕ)) ((fair ℕ).prod (fair ℕ)) := by
  have m₁ : Measurable (finiteTapeShift k.1) := measurable_shift _
  have m₂ : Measurable (finiteTapeShift k.2) := measurable_shift _
  refine ⟨m₁.prodMap m₂,?_⟩
  have he : moveTwoTapes k=Prod.map (finiteTapeShift k.1) (finiteTapeShift k.2) := rfl
  rw [he,← Measure.map_prod_map _ _ m₁ m₂]
  exact congrArg₂ Measure.prod (fair_map_shift _) (fair_map_shift _)

theorem split_tape_finiteChanges {a b : Stream} (h : FiniteTapeChanges a b) :
    TwoTapeChanges (splitFairTape a) (splitFairTape b) := by
  constructor
  · exact h.preimage (f:=fun i => 2*i) (fun m _ n _ h => show m=n by change 2*m=2*n at h; omega)
  · exact h.preimage (f:=fun i => 2*i+1) (fun m _ n _ h => show m=n by change 2*m+1=2*n+1 at h; omega)

#print axioms splitTape_preserves
#print axioms moveTwoTapes_preserves


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 4000000 in
/-- The final half of the invertible sampler: once a physical fair
readout carrying finite changes into F is available, even without an
inverse, simultaneous transfer adds all prescribed avoidance and gives
one actual Borel conull isomorphism on one invariant fair domain. -/
theorem upgrade_fair_readout_to_orbit_isomorphism {A : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure A) [SigmaFinite η]
    (Chart : TransferIso (η.prod (fair ℕ)) μ) (F : Setoid X)
    (C : Set (A×Stream)) (mC : MeasurableSet C) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (Y : Stream → X) (hY : MeasurePreserving Y (fair ℕ) μ)
    (B : Set Stream) (mB : MeasurableSet B) (hBa : ∀ᵐ x ∂fair ℕ, x∈B)
    (hYF : ∀ x ∈ B, ∀ y ∈ B, FiniteTapeChanges x y → F.r (Y x) (Y y))
    (O : ℕ → Set (X × X)) (mO : ∀ n, MeasurableSet (O n))
    (Ret : Set A) (mRet : MeasurableSet Ret) (hRet : ∀ᵐ a ∂η, a∈Ret)
    (hO : ∀ n a b, a∈Ret → b∈Ret →
      (((fair ℕ).map (fun u => Chart.toFun (a,u))).prod
        ((fair ℕ).map (fun u => Chart.toFun (b,u)))) (O n) = 0) :
    ∃ T : Stream → X, IsPhysicalConullIso (fair ℕ) μ T ∧
      ∃ D : Set Stream, MeasurableSet D ∧ (∀ᵐ x ∂fair ℕ, x∈D) ∧
        InjOn T D ∧ (∀ a ∈ D, ∀ b, FiniteTapeChanges a b → b∈D) ∧
        (∀ a ∈ D, ∀ b, FiniteTapeChanges a b → F.r (T a) (T b)) ∧
        (∀ a ∈ D, ∀ b, a≠b → FiniteTapeChanges a b → ∀ i, (T a,T b) ∉ O i) := by
  classical
  let Z := Stream×Stream
  let m := (fair ℕ).prod (fair ℕ)
  let d₀ : Stream := fun _ => false
  let x₀ := Y d₀
  obtain ⟨k,hk⟩ := exists_surjective_nat (Finset ℕ×Finset ℕ)
  let M (n : ℕ) := moveTwoTapes (k n)
  have hM (n : ℕ) : MeasurePreserving (M n) m m := moveTwoTapes_preserves (k n)
  let j (n : ℕ) (z : Z) := (z,M n z)
  have hj (n : ℕ) : Measurable (j n) := measurable_id.prodMk (hM n).measurable
  let κ (n : ℕ) := m.map (j n)
  let _ (n : ℕ) : IsProbabilityMeasure (κ n) :=
    ⟨by rw [show κ n=m.map (j n) from rfl,Measure.map_apply (hj n) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  have hκ (n : ℕ) : (κ n).fst ≪ m ∧ (κ n).snd ≪ m := by
    constructor
    · change (m.map (j n)).map Prod.fst ≪ m
      rw [Measure.map_map measurable_fst (hj n)]
      change m.map id ≪ m
      rw [Measure.map_id]
    · change (m.map (j n)).map Prod.snd ≪ m
      rw [Measure.map_map measurable_snd (hj n)]
      change m.map (M n) ≪ m
      rw [(hM n).map_eq]
  obtain ⟨J,hJ,hRead,hPair,_⟩ := printed_simultaneous_transfer_with_local_requests
    (I:=Empty) (K:=Empty) η (fair ℕ) μ Chart hY (c:=fun _ => 0) measurable_const
    (p:=fun i => nomatch i) (fun i => nomatch i) (E:=fun k => nomatch k)
    (fun k => nomatch k) (fun k => nomatch k) (ℓ:=fun _ => 0) measurable_const
    (fun _ => univ) (fun _ => MeasurableSet.univ) (ae_of_all _ (fun _ => mem_univ _))
    κ (fun _ => 0) hκ (fun _ => Measure.AbsolutelyContinuous.zero _)
    (fun _ _ => x₀) (fun _ => measurable_const) O mO Ret mRet hRet hO
  obtain ⟨S,hS⟩ := physicalConullIso_has_total_versions hJ
  let q := Prod.fst ∘ Chart.invFun
  have mq : Measurable q := measurable_fst.comp Chart.invPreserving.measurable
  have hFst : MeasurePreserving (Prod.fst : Z → Stream) m (fair ℕ) := ⟨measurable_fst,by
    rw [show m.map Prod.fst=((fair ℕ).prod (fair ℕ)).map Prod.fst from rfl,
      Measure.map_fst_prod,measure_univ,one_smul]⟩
  let Y' : Z → X := Y ∘ Prod.fst
  have hY' : MeasurePreserving Y' m μ := hY.comp hFst
  have ht : MeasurePreserving J m μ := hJ.1
  have ha : ∀ᵐ z ∂m, z.1∈B := ae_transport_preserving (P:=fun x => x∈B) hFst hBa
  have hC' : ∀ᵐ x ∂μ, Chart.invFun x∈C := ae_transport_preserving
    (P:=fun z => z∈C) Chart.invPreserving hC
  let G₀ := {z : Z | z.1∈B ∧ Chart.invFun (Y' z)∈C ∧ Chart.invFun (J z)∈C ∧
    Chart.toFun (Chart.invFun (Y' z))=Y' z ∧ Chart.toFun (Chart.invFun (J z))=J z ∧
    q (J z)=q (Y' z)}
  have mG₀ : MeasurableSet G₀ := by
    apply (measurable_fst mB).inter
    apply ((Chart.invPreserving.measurable.comp hY'.measurable) mC).inter
    apply ((Chart.invPreserving.measurable.comp ht.measurable) mC).inter
    apply (measurableSet_eq_fun (Chart.preserving.measurable.comp
      (Chart.invPreserving.measurable.comp hY'.measurable)) hY'.measurable).inter
    apply (measurableSet_eq_fun (Chart.preserving.measurable.comp
      (Chart.invPreserving.measurable.comp ht.measurable)) ht.measurable).inter
    exact measurableSet_eq_fun (mq.comp ht.measurable) (mq.comp hY'.measurable)
  have hG₀ : ∀ᵐ z ∂m, z∈G₀ := by
    filter_upwards [hRead,ha,ae_transport_preserving hY' hC',ae_transport_preserving ht hC',
      ae_transport_preserving hY' Chart.rightInv,ae_transport_preserving ht Chart.rightInv]
      with z h0 h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5,congrArg (fun p : A×ℕ => p.1) h0.1⟩
  have hOrb (z : Z) (hz : z∈G₀) : F.r (Y' z) (J z) := by
    have h := hFib _ _ hz.2.1 hz.2.2.1 hz.2.2.2.2.2.symm
    rwa [hz.2.2.2.1,hz.2.2.2.2.1] at h
  let G₁ (n i : ℕ) := {z : Z | z = M n z ∨ (J z,J (M n z))∉O i}
  have mG₁ (n i : ℕ) : MeasurableSet (G₁ n i) :=
    (measurableSet_eq_fun measurable_id (hM n).measurable).union
      ((ht.measurable.prodMk (ht.measurable.comp (hM n).measurable)) (mO i)).compl
  have hG₁ (n i : ℕ) : ∀ᵐ z ∂m, z∈G₁ n i := by
    have h := ae_of_ae_map (hj n).aemeasurable (hPair n)
    filter_upwards [h] with z hz
    by_cases hEq : z=M n z
    · exact Or.inl hEq
    · exact Or.inr ((hz hEq).2 i)
  obtain ⟨_,DJ,mDJ,hDJ,hInj,_,_⟩ := hJ
  let Good := G₀∩(DJ∩⋂ n,⋂ i,G₁ n i)
  have mGood : MeasurableSet Good := mG₀.inter
    (mDJ.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => mG₁ n i))
  have hGood : ∀ᵐ z ∂m, z∈Good :=
    hG₀.and (hDJ.and ((ae_all_iff.2 fun n => ae_all_iff.2 (hG₁ n)).mono
      (fun _ h => mem_iInter.2 (fun n => mem_iInter.2 (h n)))))
  let D₂ := ⋂ n, (M n) ⁻¹'Good
  have mD₂ : MeasurableSet D₂ := MeasurableSet.iInter fun n => (hM n).measurable mGood
  have hD₂ : ∀ᵐ z ∂m, z∈D₂ := by
    simp only [D₂,mem_iInter,mem_preimage]
    exact ae_all_iff.2 (fun n => ae_transport_preserving (P:=fun z => z∈Good) (hM n) hGood)
  have hGoodOf (x y : Z) (hx : x∈D₂) (h : TwoTapeChanges x y) : y∈Good := by
    obtain ⟨u,hu⟩ := (twoTapeChanges_iff_move _ _).1 h
    obtain ⟨n,hn⟩ := hk u
    have h := mem_iInter.1 hx n
    change moveTwoTapes (k n) x∈Good at h
    rwa [hn,← hu] at h
  have hRef (x : Z) : TwoTapeChanges x x := ⟨finiteTapeChanges_refl _,finiteTapeChanges_refl _⟩
  have hTr (x y z : Z) (h₁ : TwoTapeChanges x y) (h₂ : TwoTapeChanges y z) : TwoTapeChanges x z :=
    ⟨finiteTapeChanges_trans h₁.1 h₂.1,finiteTapeChanges_trans h₁.2 h₂.2⟩
  have hInv (x y : Z) (hx : x∈D₂) (hxy : TwoTapeChanges x y) : y∈D₂ := by
    exact mem_iInter.2 (fun n => hGoodOf x _ hx (hTr x y _ hxy
      ((twoTapeChanges_iff_move _ _).2 ⟨k n,rfl⟩)))
  have hFF (x y : Z) (hx : x∈D₂) (hxy : TwoTapeChanges x y) : F.r (J x) (J y) := by
    have gx := (hGoodOf x x hx (hRef x)).1
    have gy := (hGoodOf x y hx hxy).1
    exact F.trans (F.symm (hOrb x gx)) (F.trans (hYF _ gx.1 _ gy.1 hxy.1) (hOrb y gy))
  have hAvoid (x y : Z) (hx : x∈D₂) (hne : x≠y) (hxy : TwoTapeChanges x y) (i : ℕ) :
      (J x,J y) ∉ O i := by
    obtain ⟨u,hu⟩ := (twoTapeChanges_iff_move _ _).1 hxy
    obtain ⟨r,hr⟩ := hk u
    have eq : y=M r x := hu.trans (congrArg (fun k => moveTwoTapes k x) hr.symm)
    have h := mem_iInter.1 (mem_iInter.1 (hGoodOf x x hx (hRef x)).2.2 r) i
    exact (h.resolve_left (fun h => hne (h.trans eq.symm))) ∘ (fun ht => eq ▸ ht)
  have hSplit : TransferIso (fair ℕ) m :=
    ⟨splitFairTape,joinFairTape,splitTape_preserves,joinTape_preserves,
      ae_of_all _ join_split_fair,ae_of_all _ split_join_fair⟩
  let T : TransferIso (fair ℕ) μ :=
    ⟨S.toFun ∘ splitFairTape,joinFairTape ∘ S.invFun,
      S.preserving.comp splitTape_preserves,joinTape_preserves.comp S.invPreserving,
      (ae_transport_preserving splitTape_preserves S.leftInv).mono (fun x h => by
        change joinFairTape (S.invFun (S.toFun (splitFairTape x)))=x
        rw [h,join_split_fair]),
      S.rightInv.mono (fun x h => by
        change S.toFun (splitFairTape (joinFairTape (S.invFun x)))=x
        rw [split_join_fair,h])⟩
  let D := splitFairTape ⁻¹' D₂
  have hD : ∀ᵐ x ∂fair ℕ, x∈D :=
    ae_transport_preserving (P:=fun z => z∈D₂) splitTape_preserves hD₂
  have hForm (x : Stream) : T.toFun x=J (splitFairTape x) := by
    change S.toFun (splitFairTape x)=J (splitFairTape x)
    exact congrFun hS _
  refine ⟨T.toFun,T.isPhysicalConullIso,D,splitTape_preserves.measurable mD₂,hD,?_,?_,?_,?_⟩
  · intro a ha b hb h
    have ga := (hGoodOf _ _ ha (hRef (splitFairTape a))).2.1
    have gb := (hGoodOf _ _ hb (hRef (splitFairTape b))).2.1
    rw [hForm,hForm] at h
    have he := hInj ga gb h
    exact (join_split_fair a).symm.trans
      ((congrArg joinFairTape he).trans (join_split_fair b))
  · exact fun a ha b hab => hInv (splitFairTape a) (splitFairTape b) ha (split_tape_finiteChanges hab)
  · intro a ha b hab
    rw [hForm,hForm]
    exact hFF _ _ ha (split_tape_finiteChanges hab)
  · intro a ha b hab hfc i
    rw [hForm,hForm]
    apply hAvoid _ _ ha _ (split_tape_finiteChanges hfc) i
    intro he
    exact hab ((join_split_fair a).symm.trans
      ((congrArg joinFairTape he).trans (join_split_fair b)))

#print axioms upgrade_fair_readout_to_orbit_isomorphism


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 2400000 in
/-- Cut a prescribed finite number of equal-mass physical Borel pieces.
The rest is an actual Borel subset, not a new nonatomic model. -/
theorem equal_mass_borel_pieces [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (R : Set X) (mR : MeasurableSet R) (a : ℝ≥0∞) (n : ℕ) (h : (n : ℝ≥0∞)*a≤μ R) :
    ∃ P : Fin n → Set X, (∀ i, MeasurableSet (P i) ∧ P i⊆R ∧ μ (P i)=a) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  induction n generalizing R with
  | zero =>
    refine ⟨fun _ => ∅,?_,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    have ha : a≤μ R := by
      calc
        a = (1 : ℝ≥0∞)*a := (one_mul _).symm
        _ ≤ (n.succ : ℝ≥0∞)*a := by gcongr; exact_mod_cast Nat.succ_pos n
        _ ≤ μ R := h
    obtain ⟨B,mB,hB,hb⟩ := atomless_borel_subset_exact_measure μ mR a ha
    have hRem : (n : ℝ≥0∞)*a≤μ (R\B) := by
      have he : μ (R\B) + a = μ R := by
        rw [← hb,← measure_union disjoint_sdiff_left mB,sdiff_union_of_subset hB]
      have hfin : a≠⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) ha
      apply ENNReal.le_of_add_le_add_right hfin
      rw [he]
      simpa [Nat.cast_succ,add_mul] using h
    obtain ⟨T,hT,hT'⟩ := ih (R\B) (mR.diff mB) hRem
    let S : Fin (n+1) → Set X := Fin.cases B T
    have e₀ : S 0=B := rfl
    have e₁ (i : Fin n) : S i.succ=T i := rfl
    have hD (i : Fin n) : Disjoint (T i) B := disjoint_left.mpr fun x hx hxb =>
      ((hT i).2.1 hx).2 hxb
    refine ⟨S,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨mB,hB,hb⟩
      | succ i => exact ⟨(hT i).1,((hT i).2.1).trans sdiff_subset,(hT i).2.2⟩
    · intro i j hne
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j => exact (hD j).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hD i
        | succ j => exact hT' (fun he => hne (congrArg Fin.succ he))

#print axioms equal_mass_borel_pieces


structure DyadicPhysicalTower (μ : Measure X) (F : Setoid X) (I : Type*) where
  base : Set X
  measurableBase : MeasurableSet base
  column : I → (X ≃ᵐ X)
  pmp : ∀ i : I, MeasurePreserving (column i) μ μ
  orbital : ∀ i x, F.r x (column i x)
  disjoint : Pairwise (fun i j => Disjoint (column i '' base) (column j '' base))
  conull : ∀ᵐ x ∂μ, x∈⋃ i, column i '' base

private theorem equiv_mem_image_iff {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (B : Set X) (x : X) :
    x∈e '' B ↔ e.symm x∈B := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [MeasurableEquiv.symm_apply_apply] using hy
  · intro hx
    exact ⟨e.symm x,hx,e.apply_symm_apply x⟩

private theorem measurePreserving_symm_of_equiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {e : X ≃ᵐ X} (hp : MeasurePreserving e μ ν) :
    MeasurePreserving e.symm ν μ := by
  refine ⟨e.symm.measurable,?_⟩
  rw [← hp.map_eq,Measure.map_map e.symm.measurable e.measurable]
  have h : (e.symm : X → X) ∘ (e : X → X) = id := funext (e.symm_apply_apply)
  rw [h,Measure.map_id]

set_option maxHeartbeats 4200000 in
/-- An exact extension moves a common new column inside every chosen
piece of the old base. The same right composition is used for all old
columns, which is the essential physical prefix-replacement identity. -/
theorem refine_dyadic_tower_by_equal_base_partition {A I K : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Finite I] [Finite K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure A) [SigmaFinite η] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (hErg : ∀ U : Set X, MeasurableSet U →
      (∀ x ∈ U, ∀ y, F.r x y → y∈U) → μ U=0 ∨ μ U=1)
    (T : DyadicPhysicalTower μ F I)
    (P : K → Set X) (mP : ∀ k, MeasurableSet (P k))
    (hP : ∀ k, P k ⊆ T.base) (hpD : Pairwise (fun i j => Disjoint (P i) (P j)))
    (k₀ : K) (hM : ∀ k, μ (P k₀)=μ (P k))
    (hFull : ∀ᵐ x ∂μ.restrict T.base, x∈⋃ k, P k) :
    ∃ T' : DyadicPhysicalTower μ F (I×K), ∃ e : K → (X ≃ᵐ X),
      (∀ i k, T'.column (i,k) = (e k).trans (T.column i)) ∧
      (∀ k, e k '' T'.base ⊆ P k ∧
        ∀ᵐ x ∂μ.restrict (P k), x∈e k '' T'.base) := by
  classical
  have hE (k : K) : ∃ e : X ≃ᵐ X, MeasurePreserving e μ μ ∧
      (∀ x, F.r x (e x)) ∧ MeasurePreserving e (μ.restrict (P k₀)) (μ.restrict (P k)) := by
    by_cases he : k₀=k
    · subst k
      exact ⟨MeasurableEquiv.refl X,MeasurePreserving.id μ,F.refl,MeasurePreserving.id _⟩
    · obtain ⟨t,ht,htI,htO,htPart,_⟩ := ergodic_analytic_equal_mass_exchange μ η Chart F hF
        C hC hFib hErg (P k₀) (P k) (mP k₀) (mP k) (hpD he) (hM k)
      let e : X ≃ᵐ X := ⟨⟨t,t,htI,htI⟩,ht.measurable,ht.measurable⟩
      exact ⟨e,ht,htO,htPart⟩
  choose e heP heO hePart using hE
  let R := P k₀ ∩ ⋂ k, (e k) ⁻¹' P k
  have mR : MeasurableSet R := (mP k₀).inter (MeasurableSet.iInter
    fun k => (e k).measurable (mP k))
  have hR : ∀ᵐ x ∂μ.restrict (P k₀), x∈R := by
    have h (k : K) : ∀ᵐ x ∂μ.restrict (P k₀), e k x∈P k :=
      ae_transport_preserving (P:=fun x => x∈P k) (hePart k) (ae_restrict_mem (mP k))
    filter_upwards [ae_restrict_mem (mP k₀),ae_all_iff.2 h] with x hx hy
    exact ⟨hx,mem_iInter.2 hy⟩
  have hSub (k : K) : e k '' R ⊆ P k := by
    rintro y ⟨x,hx,rfl⟩
    exact mem_iInter.1 hx.2 k
  have hImg (k : K) : ∀ᵐ y ∂μ.restrict (P k), y∈e k '' R := by
    have h := ae_transport_preserving (P:=fun x => x∈R)
      (measurePreserving_symm_of_equiv (hePart k)) hR
    exact h.mono fun y hy => (equiv_mem_image_iff (e k) R y).2 hy
  have hPAll : ∀ᵐ x ∂μ, x∈T.base → x∈⋃ k, e k '' R := by
    have ha (k : K) : ∀ᵐ x ∂μ, x∈P k → x∈e k '' R :=
      (ae_restrict_iff' (mP k)).1 (hImg k)
    have hb := (ae_restrict_iff' T.measurableBase).1 hFull
    filter_upwards [hb,ae_all_iff.2 ha] with x hx hy hz
    obtain ⟨k,hk⟩ := mem_iUnion.1 (hx hz)
    exact mem_iUnion.2 ⟨k,hy k hk⟩
  let g (p : I×K) := (e p.2).trans (T.column p.1)
  have hg (p : I×K) : MeasurePreserving (g p) μ μ := (T.pmp p.1).comp (heP p.2)
  have hOrb (p : I×K) (x : X) : F.r x (g p x) := F.trans (heO p.2 x)
    (T.orbital p.1 (e p.2 x))
  have hCol (p : I×K) : g p '' R ⊆ T.column p.1 '' T.base := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨e p.2 x,hP p.2 (hSub p.2 ⟨x,hx,rfl⟩),rfl⟩
  have hG : Pairwise (fun p q : I×K => Disjoint (g p '' R) (g q '' R)) := by
    intro p q hne
    by_cases he : p.1=q.1
    · have hne₂ : p.2≠q.2 := fun e => hne (Prod.ext he e)
      apply disjoint_left.mpr
      rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
      have eq : e p.2 a=e q.2 b := by
        apply (T.column p.1).injective
        rw [show T.column p.1 (e p.2 a)=x from hax,he]
        exact hbx.symm
      exact disjoint_left.mp (hpD hne₂) (hSub p.2 ⟨a,ha,rfl⟩)
        (eq.symm ▸ hSub q.2 ⟨b,hb,rfl⟩)
    · exact (T.disjoint he).mono (hCol p) (hCol q)
  have hAll : ∀ᵐ x ∂μ, x∈⋃ p, g p '' R := by
    have h (i : I) : ∀ᵐ x ∂μ, (T.column i).symm x∈T.base →
        (T.column i).symm x∈⋃ k, e k '' R :=
      ae_transport_preserving (measurePreserving_symm_of_equiv (T.pmp i)) hPAll
    filter_upwards [T.conull,ae_all_iff.2 h] with x hx he
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    obtain ⟨k,hk⟩ := mem_iUnion.1 (he i ((equiv_mem_image_iff _ _ _).1 hi))
    obtain ⟨y,hy,hyx⟩ := hk
    apply mem_iUnion.2
    refine ⟨(i,k),⟨y,hy,?_⟩⟩
    change T.column i (e k y)=x
    rw [hyx,MeasurableEquiv.apply_symm_apply]
  exact ⟨⟨R,mR,g,hg,hOrb,hG,hAll⟩,e,fun _ _ => rfl,fun k => ⟨hSub k,hImg k⟩⟩

#print axioms refine_dyadic_tower_by_equal_base_partition


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 4600000 in
/-- From a finite Borel partition of R, extract exact equal-mass columns
and round each colour downward. Only the combined residual may cross old
colour boundaries, with error at most one new column per old colour. -/
theorem roundup_equal_columns {I : Type*} [Fintype I] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (R : Set X) (mR : MeasurableSet R) (P : I → Set X)
    (mP : ∀ i, MeasurableSet (P i)) (hFull : (⋃ i,P i)=R)
    (hDisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (N : ℕ) (a : ℝ≥0∞) (ha : a≠0) (haT : a≠⊤) (hMass : μ R=(N : ℝ≥0∞)*a) :
    ∃ D : Fin N → Set X, ∃ lab : Fin N → Option I,
      (∀ i, MeasurableSet (D i) ∧ D i⊆R ∧ μ (D i)=a) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ᵐ x ∂μ.restrict R, x∈⋃ i,D i) ∧
      (∀ i j, lab i=some j → D i⊆P j) ∧
      μ (R \ ⋃ i : {i : Fin N // (lab i).isSome}, D i) ≤ (Fintype.card I : ℝ≥0∞)*a := by
  classical
  have hPR (i : I) : P i⊆R := hFull ▸ subset_iUnion P i
  let Bank (i : I) : Finset ℕ := (Finset.range (N+1)).filter (fun n : ℕ => (n : ℝ≥0∞)*a≤μ (P i))
  have hn (i : I) : (Bank i).Nonempty := ⟨0,by simp [Bank]⟩
  let k (i : I) := (Bank i).max' (hn i)
  have hk (i : I) : k i≤N ∧ (k i : ℝ≥0∞)*a≤μ (P i) := by
    have h := Finset.max'_mem (Bank i) (hn i)
    have hh := Finset.mem_filter.1 h
    exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 hh.1),hh.2⟩
  have hNext (i : I) (h : k i<N) : μ (P i)<((k i+1 : ℕ) : ℝ≥0∞)*a := by
    by_contra! hc
    have hm : k i+1 ∈ Bank i := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by omega),hc⟩
    have hh := Finset.le_max' (Bank i) (k i+1) hm
    change k i+1≤k i at hh
    omega
  choose Cut hCut hD using fun i => equal_mass_borel_pieces μ (P i) (mP i) a (k i) (hk i).2
  let J := Σ i : I, Fin (k i)
  let G (j : J) := Cut j.1 j.2
  have mG (j : J) : MeasurableSet (G j) := (hCut j.1 j.2).1
  have hGR (j : J) : G j⊆R := ((hCut j.1 j.2).2.1).trans (hPR j.1)
  have hGM (j : J) : μ (G j)=a := (hCut j.1 j.2).2.2
  have hGD : Pairwise (fun u v : J => Disjoint (G u) (G v)) := by
    intro u v hne
    by_cases e : u.1=v.1
    · obtain ⟨i,j⟩ := u
      obtain ⟨i',j'⟩ := v
      change i=i' at e
      subst i'
      exact hD i (fun h => hne (by cases h; rfl))
    · exact (hDisj e).mono (hCut u.1 u.2).2.1 (hCut v.1 v.2).2.1
  let Lost := R \ ⋃ j : J, G j
  have mLost : MeasurableSet Lost := mR.diff (MeasurableSet.iUnion mG)
  have heJ : μ (⋃ j : J, G j)=(Fintype.card J : ℝ≥0∞)*a := by
    rw [measure_iUnion hGD mG,tsum_fintype]
    simp [hGM,nsmul_eq_mul]
  have hJN : Fintype.card J ≤ N := by
    have hh : (Fintype.card J : ℝ≥0∞)*a≤(N : ℝ≥0∞)*a :=
      heJ ▸ hMass ▸ measure_mono (iUnion_subset hGR)
    have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) haT) hh
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hl
    exact_mod_cast (le_of_mul_le_mul_right hl (ENNReal.toReal_pos ha haT))
  let L := N-Fintype.card J
  have hl : μ Lost=(L : ℝ≥0∞)*a := by
    have he := measure_sdiff_add_inter (μ:=μ) R (MeasurableSet.iUnion mG)
    rw [inter_eq_right.mpr (iUnion_subset hGR),heJ,hMass] at he
    have hN : N=L+Fintype.card J := (Nat.sub_add_cancel hJN).symm
    have hcmp : μ Lost+(Fintype.card J : ℝ≥0∞)*a=(L : ℝ≥0∞)*a+(Fintype.card J : ℝ≥0∞)*a := by
      rw [he]
      nth_rw 1 [hN]
      push_cast
      exact add_mul _ _ _
    have hfin : ((Fintype.card J : ℝ≥0∞)*a)≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) haT
    exact (ENNReal.add_right_inj hfin).mp (by simpa [add_comm] using hcmp)
  obtain ⟨Bad,hBad,hBadD⟩ := equal_mass_borel_pieces μ Lost mLost a L hl.ge
  let CutAll : J ⊕ Fin L → Set X := Sum.elim G Bad
  let Label : J ⊕ Fin L → Option I := Sum.elim (fun j => some j.1) (fun _ => none)
  have hAll (j : J⊕Fin L) : MeasurableSet (CutAll j) ∧ CutAll j⊆R ∧ μ (CutAll j)=a := by
    cases j with
    | inl j => exact ⟨mG j,hGR j,hGM j⟩
    | inr j => exact ⟨(hBad j).1,((hBad j).2.1).trans sdiff_subset,(hBad j).2.2⟩
  have hDAll : Pairwise (fun u v => Disjoint (CutAll u) (CutAll v)) := by
    intro u v hne
    rcases u with u|u <;> rcases v with v|v
    · exact hGD (fun h => hne (congrArg Sum.inl h))
    · exact (disjoint_left.mpr (fun x hx hy => ((hBad v).2.1 hy).2
        (mem_iUnion.2 ⟨u,hx⟩)))
    · exact (disjoint_left.mpr (fun x hx hy => ((hBad u).2.1 hx).2
        (mem_iUnion.2 ⟨v,hy⟩)))
    · exact hBadD (fun h => hne (congrArg Sum.inr h))
  have hCard : Fintype.card (J ⊕ Fin L)=N := by rw [Fintype.card_sum,Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hCard
  let B (i : Fin N) := CutAll (e.symm i)
  let c (i : Fin N) := Label (e.symm i)
  refine ⟨B,c,(fun i => hAll (e.symm i)),(fun i j h => hDAll (fun h' => h (e.symm.injective h'))),?_,?_,?_⟩
  · have hsub : (⋃ i,B i)⊆R := iUnion_subset (fun i => (hAll (e.symm i)).2.1)
    have hm : MeasurableSet (⋃ i,B i) := MeasurableSet.iUnion (fun i => (hAll (e.symm i)).1)
    have hD : Pairwise (fun i j => Disjoint (B i) (B j)) := fun i j h =>
      hDAll (fun e' => h (e.symm.injective e'))
    have hi : μ (⋃ i, B i)=μ R := by
      rw [measure_iUnion hD (fun i => (hAll (e.symm i)).1),tsum_fintype,hMass]
      simp only [show ∀ i : Fin N, μ (B i)=a from fun i => (hAll (e.symm i)).2.2,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have heq : μ.restrict (⋃ i,B i) = μ.restrict R :=
      Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono hsub le_rfl) (by
        simpa only [Measure.restrict_apply_univ] using hi)
    rw [← heq]
    exact ae_restrict_mem hm
  · intro i j hi
    rcases he : e.symm i with u|v
    · change Label (e.symm i)=some j at hi
      rw [he] at hi
      change some u.1=some j at hi
      have eq := Option.some.inj hi
      change CutAll (e.symm i)⊆P j
      rw [he,← eq]
      exact (hCut u.1 u.2).2.1
    · simp [c,he,Label] at hi
  · have eq : (⋃ i : {i : Fin N // (c i).isSome}, B i) = ⋃ j : J, G j := by
      ext x
      constructor
      · rintro hx
        obtain ⟨⟨i,hi⟩,hx⟩ := mem_iUnion.1 hx
        rcases he : e.symm i with u|v
        · exact mem_iUnion.2 ⟨u,by simpa [B,he,CutAll] using hx⟩
        · simp [c,he,Label] at hi
      · rintro hx
        obtain ⟨u,hu⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨⟨e (.inl u),by simp [c,Label]⟩,by simpa [B,CutAll] using hu⟩
    rw [eq]
    let Lost₁ (i : I) := P i \ ⋃ j : Fin (k i), Cut i j
    have hsub : Lost ⊆ ⋃ i, Lost₁ i := by
      intro x hx
      have hR : x∈⋃ i,P i := hFull ▸ hx.1
      obtain ⟨i,hi⟩ := mem_iUnion.1 hR
      exact mem_iUnion.2 ⟨i,hi,fun h => by
        obtain ⟨j,hj⟩ := mem_iUnion.1 h
        exact hx.2 (mem_iUnion.2 ⟨⟨i,j⟩,hj⟩)⟩
    have hL (i : I) : μ (Lost₁ i) ≤ a := by
      have hG₁ : μ (⋃ j : Fin (k i), Cut i j)=(k i : ℝ≥0∞)*a := by
        rw [measure_iUnion (hD i) (fun j => (hCut i j).1),tsum_fintype]
        simp [(fun j => (hCut i j).2.2),nsmul_eq_mul]
      have hd : μ (Lost₁ i)+(k i : ℝ≥0∞)*a=μ (P i) := by
        have he := measure_sdiff_add_inter (μ:=μ) (P i) (MeasurableSet.iUnion fun j => (hCut i j).1)
        rwa [inter_eq_right.mpr (iUnion_subset fun j => (hCut i j).2.1),hG₁] at he
      have hle : μ (P i) ≤ ((k i : ℝ≥0∞)+1)*a := by
        by_cases hc : k i<N
        · simpa only [Nat.cast_add,Nat.cast_one] using (hNext i hc).le
        · have he : k i=N := le_antisymm (hk i).1 (le_of_not_gt hc)
          calc
            μ (P i)≤μ R := measure_mono (hPR i)
            _ = (k i : ℝ≥0∞)*a := by rw [hMass,he]
            _ ≤ _ := by gcongr; exact le_add_right le_rfl
      have ht : ((k i : ℝ≥0∞)*a)≠⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) haT
      apply ENNReal.le_of_add_le_add_right ht
      rw [hd]
      simpa only [add_mul,one_mul,add_comm a] using hle
    change μ Lost≤_
    calc
      μ Lost ≤ μ (⋃ i,Lost₁ i) := measure_mono hsub
      _ ≤ ∑' i, μ (Lost₁ i) := measure_iUnion_le _
      _ ≤ _ := by
        rw [tsum_fintype]
        have hsum : (∑ i : I, μ (Lost₁ i)) ≤ ∑ _ : I, a := Finset.sum_le_sum (fun i _ => hL i)
        rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum

#print axioms roundup_equal_columns


set_option maxHeartbeats 3500000 in
/-- Once a measurable address is injective on a Borel conull set and
has an actual pmp, orbit-preserving lift of each finite flip, its law is
fair automatically. The inverse turns it into the base sampler on
a single conull Borel domain, with no selection on orbit classes. -/
theorem base_sampler_of_equivariant_tape_address
    (μ : Measure X) [IsProbabilityMeasure μ] (F : Setoid X)
    (address : X → Stream) (ma : Measurable address)
    (D : Set X) (mD : MeasurableSet D) (hD : ∀ᵐ x ∂μ, x∈D)
    (hInj : InjOn address D)
    (lift : Finset ℕ → X → X)
    (hP : ∀ s, MeasurePreserving (lift s) μ μ)
    (hF : ∀ s x, F.r x (lift s x))
    (hCode : ∀ s, ∀ᵐ x ∂μ, address (lift s x)=finiteTapeShift s (address x)) :
    ∃ Y : Stream → X, MeasurePreserving Y (fair ℕ) μ ∧
      ∃ B : Set Stream, MeasurableSet B ∧ (∀ᵐ x ∂fair ℕ, x∈B) ∧
        ∀ x∈B, ∀ y∈B, FiniteTapeChanges x y → F.r (Y x) (Y y) := by
  classical
  let ν := μ.map address
  let _ : IsProbabilityMeasure ν := ⟨by rw [show ν=μ.map address from rfl,
    Measure.map_apply ma MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hShift (s : Finset ℕ) : ν.map (finiteTapeShift s)=ν := by
    have ms : Measurable (finiteTapeShift s) := measurable_shift _
    rw [show ν=μ.map address from rfl,Measure.map_map ms ma]
    have h : Measure.map (finiteTapeShift s ∘ address) μ = Measure.map (address ∘ lift s) μ :=
      Measure.map_congr ((hCode s).mono (fun _ h => h.symm))
    rw [h,← Measure.map_map ma (hP s).measurable,(hP s).map_eq]
  have hν : ν=fair ℕ := by
    have h := finite_flip_invariant_is_fair ν (fun a ha => ?_)
    · simpa only [measure_univ,one_smul] using h
    · let s := ha.toFinset
      have e : (fun i => decide (i∈s))=a := by
        funext i
        have hi : (i∈s) ↔ a i=true := ha.mem_toFinset
        cases hc : a i with
        | false =>
          have hh : i∉s := fun h => Bool.false_ne_true (hc.symm.trans (hi.mp h))
          rw [decide_eq_false hh]
        | true =>
          have hh : i∈s := hi.mpr hc
          rw [decide_eq_true hh]
      exact e ▸ hShift s
  have hp : MeasurePreserving address μ (fair ℕ) := ⟨ma,hν⟩
  let _ : StandardBorelSpace D := mD.standardBorel
  let j : D → Stream := D.domRestrict address
  have hEmb : MeasurableEmbedding j :=
    (ma.comp measurable_subtype_coe).measurableEmbedding hInj.injective
  have hx₀ : Nonempty X := by
    by_contra h
    have hu : (univ : Set X)=∅ := eq_empty_iff_forall_notMem.2 (fun x _ => h ⟨x⟩)
    exact one_ne_zero (show (1 : ℝ≥0∞)=0 by rw [← measure_univ (μ:=μ),hu,measure_empty])
  let Y := Function.extend j Subtype.val (fun _ => Classical.choice hx₀)
  have mY : Measurable Y := hEmb.measurable_extend measurable_subtype_coe measurable_const
  have hLeft : ∀ᵐ x ∂μ, Y (address x)=x := hD.mono
    (fun x h => hEmb.injective.extend_apply _ _ ⟨x,h⟩)
  have hY : MeasurePreserving Y (fair ℕ) μ := ⟨mY,by
    rw [← hp.map_eq,Measure.map_map mY ma]
    exact (Measure.map_congr hLeft).trans Measure.map_id⟩
  have hRight : ∀ᵐ a ∂fair ℕ, address (Y a)=a := by
    have hSet : MeasurableSet {a | address (Y a)=a} :=
      measurableSet_eq_fun (ma.comp mY) measurable_id
    rw [← hp.map_eq]
    exact (ae_map_iff ma.aemeasurable hSet).2
      (hLeft.mono fun x hx => congrArg address hx)
  let B := {a : Stream | address (Y a)=a ∧ ∀ s,
    address (lift s (Y a))=finiteTapeShift s (address (Y a)) ∧
      Y (address (lift s (Y a)))=lift s (Y a)}
  have mB : MeasurableSet B := by
    have e : B = {a | address (Y a)=a} ∩ ⋂ s : Finset ℕ,
      {a | address (lift s (Y a))=finiteTapeShift s (address (Y a)) ∧
        Y (address (lift s (Y a)))=lift s (Y a)} := by ext a; simp [B]
    rw [e]
    refine (measurableSet_eq_fun (ma.comp mY) measurable_id).inter
      (MeasurableSet.iInter (fun s => ?_))
    exact (measurableSet_eq_fun (ma.comp ((hP s).measurable.comp mY))
      ((measurable_shift _).comp (ma.comp mY))).inter
      (measurableSet_eq_fun (mY.comp (ma.comp ((hP s).measurable.comp mY)))
        ((hP s).measurable.comp mY))
  have hB : ∀ᵐ a ∂fair ℕ, a∈B := by
    have ha (s : Finset ℕ) : ∀ᵐ a ∂fair ℕ,
        address (lift s (Y a))=finiteTapeShift s (address (Y a)) :=
      ae_transport_preserving hY (hCode s)
    have hb (s : Finset ℕ) : ∀ᵐ a ∂fair ℕ, Y (address (lift s (Y a)))=lift s (Y a) :=
      ae_transport_preserving ((hP s).comp hY) hLeft
    exact hRight.and (ae_all_iff.2 (fun s => (ha s).and (hb s)))
  refine ⟨Y,hY,B,mB,hB,?_⟩
  intro x hx y _ hxy
  obtain ⟨s,rfl⟩ := (finiteChanges_iff_finite_shift x y).1 hxy
  have hl := (hx.2 s).2
  rw [(hx.2 s).1,hx.1] at hl
  rw [hl]
  exact hF s (Y x)

#print axioms base_sampler_of_equivariant_tape_address


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 2500000 in
/-- Summable measurable readout approximations of one fixed countable
separating barcode make the address injective on a genuine Borel
conull set. No abstract quotient or conditional selector is used. -/
theorem address_injective_of_summable_tests (μ : Measure X)
    (address barcode : X → Stream) (ma : Measurable address) (mb : Measurable barcode)
    (hi : Injective barcode) (read : ℕ → ℕ → Stream → Bool)
    (mRead : ∀ k n, Measurable (read k n))
    (hErr : ∀ k, (∑' n, μ {x | read k n (address x) ≠ barcode x k}) ≠ ∞) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x∈D) ∧ InjOn address D := by
  classical
  let D := {x | ∀ k : ℕ, ∃ N : ℕ, ∀ n≥N, read k n (address x)=barcode x k}
  have heq : D = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N≤n,
      {x | read k n (address x)=barcode x k} := by
    ext x
    simp [D]
  have mD : MeasurableSet D := by
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((mRead k n).comp ma) ((measurable_pi_apply k).comp mb)
  have h₀ (k : ℕ) : ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ n≥N, read k n (address x)=barcode x k := by
    have h := ae_finite_setOfPred_mem (s:=fun n => {x | read k n (address x)≠barcode x k}) (hErr k)
    filter_upwards [h] with x hx
    obtain ⟨N,hN⟩ := hx.bddAbove
    refine ⟨N+1,fun n hn => ?_⟩
    by_contra hh
    have ht : n≤N := hN (show n∈{n | x∈{x | read k n (address x)≠barcode x k}} from hh)
    omega
  have hD : ∀ᵐ x ∂μ, x∈D := ae_all_iff.2 h₀
  refine ⟨D,mD,hD,?_⟩
  intro x hx y hy h
  apply hi
  funext k
  obtain ⟨N,hN⟩ := hx k
  obtain ⟨M,hM⟩ := hy k
  have p := hN (max N M) (le_max_left _ _)
  have q := hM (max N M) (le_max_right _ _)
  rw [h] at p
  exact p.symm.trans q

#print axioms address_injective_of_summable_tests


omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
private theorem tower_base_mass {I : Type*} [Fintype I] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : Setoid X} (T : DyadicPhysicalTower μ F I) :
    (Fintype.card I : ℝ≥0∞)*μ T.base=1 := by
  have hImg (i : I) : μ (T.column i '' T.base)=μ T.base := by
    have hM := measurePreserving_symm_of_equiv (T.pmp i)
    have e : T.column i '' T.base=(T.column i).symm ⁻¹' T.base :=
      ext fun x => equiv_mem_image_iff _ _ _
    rw [e,← Measure.map_apply (T.column i).symm.measurable T.measurableBase,hM.map_eq]
  have mCol (i : I) : MeasurableSet (T.column i '' T.base) :=
    (T.column i).measurableEmbedding.measurableSet_image.mpr T.measurableBase
  have hm : μ (⋃ i,T.column i '' T.base)=1 := by
    have he : (⋃ i,T.column i '' T.base) =ᵐ[μ] univ :=
      T.conull.mono fun x hx => propext ⟨fun _ => mem_univ _,fun _ => hx⟩
    rw [measure_congr he,measure_univ]
  rw [measure_iUnion T.disjoint mCol,tsum_fintype] at hm
  simpa [hImg,nsmul_eq_mul] using hm

set_option maxHeartbeats 4300000 in
/-- One refinement simultaneously records a given physical Borel
observable in all the old columns, with the rounded base error multiplied
only by the actual number of old columns. -/
theorem approximate_observable_tower_extension {A I : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Fintype I] [DecidableEq I]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure A) [SigmaFinite η] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (hErg : ∀ U : Set X, MeasurableSet U →
      (∀ x ∈ U, ∀ y, F.r x y → y∈U) → μ U=0 ∨ μ U=1)
    (T : DyadicPhysicalTower μ F I) (Aobs : Set X) (mObs : MeasurableSet Aobs)
    (N : ℕ) (nPos : 0<N) (a : ℝ≥0∞) (ha : a≠0) (haT : a≠⊤)
    (hMass : μ T.base=(N : ℝ≥0∞)*a) :
    ∃ T' : DyadicPhysicalTower μ F (I × Fin N), ∃ e : Fin N → (X ≃ᵐ X),
      (∀ i k, T'.column (i,k) = (e k).trans (T.column i)) ∧
      (∀ k, e k '' T'.base⊆T.base) ∧
      ∃ read : I×Fin N → Bool, ∃ O : Set X,
        O = (⋃ j : {j : I×Fin N // read j=true}, T'.column j '' T'.base) ∧
        μ ((Aobs\O) ∪ (O\Aobs)) ≤ (Fintype.card I : ℝ≥0∞)*(Fintype.card (I→Bool) : ℝ≥0∞)*a := by
  classical
  let P (d : I→Bool) := T.base ∩ ⋂ i : I, {x | decide (T.column i x∈Aobs)=d i}
  have mP (d : I→Bool) : MeasurableSet (P d) := by
    refine T.measurableBase.inter (MeasurableSet.iInter fun i => ?_)
    cases h : d i
    · have e : {x | decide (T.column i x∈Aobs)=false}=(T.column i ⁻¹' Aobs)ᶜ := by
        ext x; simp
      rw [e]
      exact ((T.column i).measurable mObs).compl
    · have e : {x | decide (T.column i x∈Aobs)=true}=T.column i ⁻¹' Aobs := by
        ext x; simp
      rw [e]
      exact (T.column i).measurable mObs
  have hFull : (⋃ d,P d)=T.base := by
    ext x
    constructor
    · intro hx
      obtain ⟨d, hd⟩ := mem_iUnion.1 hx
      change x∈T.base ∧ x∈(⋂ i : I, {z | decide (T.column i z∈Aobs)=d i}) at hd
      exact hd.1
    · intro hx
      exact mem_iUnion.2 ⟨fun i => decide (T.column i x∈Aobs),hx,mem_iInter.2 fun _ => rfl⟩
  have hDisj : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hne
    apply disjoint_left.mpr
    intro x hx hy
    apply hne
    funext k
    exact (mem_iInter.1 hx.2 k).symm.trans (mem_iInter.1 hy.2 k)
  let _ : NullSingletonClass μ := diffuse_chart_nullSingleton μ η Chart
  obtain ⟨D,lab,hD,hDpair,hDc,hLab,hLost⟩ :=
    roundup_equal_columns μ T.base T.measurableBase P mP hFull hDisj N a ha haT hMass
  let k₀ : Fin N := ⟨0,nPos⟩
  obtain ⟨T',e,hCol,hSub⟩ := refine_dyadic_tower_by_equal_base_partition
    μ η Chart F hF C hC hFib hErg T D (fun k => (hD k).1) (fun k => (hD k).2.1)
    hDpair k₀ (fun k => ((hD k₀).2.2).trans ((hD k).2.2).symm) hDc
  let rd (p : I×Fin N) := (lab p.2).elim false (fun d => d p.1)
  let O := ⋃ j : {j : I×Fin N // rd j=true}, T'.column j '' T'.base
  let Lost := T.base \ ⋃ j : {i : Fin N // (lab i).isSome}, D j
  have mLost : MeasurableSet Lost := T.measurableBase.diff (MeasurableSet.iUnion fun j => (hD j).1)
  refine ⟨T',e,hCol,(fun k => (hSub k).1.trans (hD k).2.1),rd,O,rfl,?_⟩
  have hObs (p : I×Fin N) (z : X) (hz : z∈T'.column p '' T'.base)
      (d : I→Bool) (hd : lab p.2=some d) : (z∈Aobs ↔ rd p=true) := by
    obtain ⟨x,hx,rfl⟩ := hz
    have hx' : e p.2 x∈P d := hLab _ _ hd ((hSub p.2).1 ⟨x,hx,rfl⟩)
    have h := mem_iInter.1 hx'.2 p.1
    change decide (T.column p.1 (e p.2 x)∈Aobs) = d p.1 at h
    rw [hCol p.1 p.2]
    change T.column p.1 (e p.2 x)∈Aobs ↔ rd p=true
    simp only [rd,hd,Option.elim_some]
    rw [← h,decide_eq_true_eq]
  have hOcol (p : I×Fin N) (z : X) (hz : z∈T'.column p '' T'.base) :
      z∈O ↔ rd p=true := by
    constructor
    · intro h
      obtain ⟨⟨j,hj⟩,hz'⟩ := mem_iUnion.1 h
      have he : p=j := by
        by_contra n
        exact disjoint_left.mp (T'.disjoint n) hz hz'
      exact he.symm ▸ hj
    · intro h
      exact mem_iUnion.2 ⟨⟨p,h⟩,hz⟩
  have hBad : ∀ᵐ z ∂μ, z∈(Aobs\O) ∪ (O\Aobs) → z∈⋃ i,T.column i '' Lost := by
    filter_upwards [T'.conull] with z hz h
    obtain ⟨p,hp⟩ := mem_iUnion.1 hz
    cases he : lab p.2 with
    | some d =>
      have heq : z∈Aobs ↔ z∈O := (hObs p z hp d he).trans (hOcol p z hp).symm
      exact (h.elim (fun h => h.2 (heq.1 h.1)) (fun h => h.2 (heq.2 h.1))).elim
    | none =>
      obtain ⟨x,hx,rfl⟩ := hp
      have hm : e p.2 x∈D p.2 := (hSub p.2).1 ⟨x,hx,rfl⟩
      have hh : e p.2 x∈Lost := by
        refine ⟨(hD p.2).2.1 hm,?_⟩
        intro hc
        obtain ⟨⟨j,hj⟩,hc⟩ := mem_iUnion.1 hc
        have e' : p.2=j := by
          by_contra hd
          exact disjoint_left.mp (hDpair hd) hm hc
        simp [← e',he] at hj
      rw [hCol p.1 p.2]
      exact mem_iUnion.2 ⟨p.1,⟨e p.2 x,hh,rfl⟩⟩
  have hImg (i : I) : μ (T.column i '' Lost)=μ Lost := by
    have e : T.column i '' Lost=(T.column i).symm ⁻¹' Lost :=
      ext fun x => equiv_mem_image_iff _ _ _
    have hp := measurePreserving_symm_of_equiv (T.pmp i)
    rw [e,← Measure.map_apply (T.column i).symm.measurable mLost,hp.map_eq]
  change μ ((Aobs\O) ∪ (O\Aobs)) ≤ _
  calc
    _ ≤ μ (⋃ i,T.column i '' Lost) := measure_mono_ae hBad
    _ ≤ ∑' i, μ (T.column i '' Lost) := measure_iUnion_le _
    _ = (Fintype.card I : ℝ≥0∞)*μ Lost := by rw [tsum_fintype]; simp [hImg,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

#print axioms approximate_observable_tower_extension


open scoped BigOperators

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
set_option maxHeartbeats 3300000 in
/-- Any permutation of a finite physical tower's current columns is one
actual pmp Borel map in the original equivalence relation. On each
column it leaves the original base point exactly fixed as an address. -/
theorem permute_physical_tower_columns {I : Type*} [Finite I]
    {μ : Measure X} {F : Setoid X} (T : DyadicPhysicalTower μ F I) (p : I ≃ I) :
    ∃ g : X → X, MeasurePreserving g μ μ ∧ (∀ x, F.r x (g x)) ∧
      ∀ i x, x∈T.base → g (T.column i x)=T.column (p i) x := by
  classical
  let cell (i : I) := T.column i '' T.base
  let mcell (i : I) : MeasurableSet (cell i) :=
    (T.column i).measurableEmbedding.measurableSet_image.mpr T.measurableBase
  let W := ⋃ i, cell i
  let f (i : I) := T.column (p i) ∘ (T.column i).symm
  have mf (i : I) : Measurable (f i) :=
    (T.column (p i)).measurable.comp (T.column i).symm.measurable
  let t (x : X) := if h : ∃ i, x∈cell i then f (Classical.choose h) x else x
  have tCell (i : I) (x : X) (hx : x∈cell i) : t x=f i x := by
    have h : ∃ j, x∈cell j := ⟨i,hx⟩
    change (if h : ∃ j, x∈cell j then f (Classical.choose h) x else x)=_
    rw [dite_eq_left h]
    congr 1
    by_contra hn
    exact disjoint_left.mp (T.disjoint hn) (Classical.choose_spec h) hx
  have tOut (x : X) (hx : x∉W) : t x=x := by
    have h : ¬ ∃ i, x∈cell i := fun ⟨i,h⟩ => hx (mem_iUnion.2 ⟨i,h⟩)
    exact dite_eq_right h
  have mt : Measurable t := by
    intro U hU
    have e : t ⁻¹' U = (Wᶜ∩U) ∪ ⋃ i, (cell i ∩ (f i) ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        by_cases h : x∈W
        · obtain ⟨i,hi⟩ := mem_iUnion.1 h
          have hfU : f i x∈U := by rw [← tCell i x hi]; exact hx
          exact Or.inr (mem_iUnion.2 ⟨i,hi,hfU⟩)
        · exact Or.inl ⟨h,(tOut x h) ▸ hx⟩
      · rintro (⟨hx,h⟩|hx)
        · change t x∈U
          rwa [tOut x hx]
        · obtain ⟨i,hi,hu⟩ := mem_iUnion.1 hx
          change t x∈U
          rwa [tCell i x hi]
    rw [e]
    exact ((MeasurableSet.iUnion mcell).compl.inter hU).union
      (MeasurableSet.iUnion fun i => (mcell i).inter ((mf i) hU))
  have hFO (x : X) : F.r x (t x) := by
    by_cases h : x∈W
    · obtain ⟨i,hi⟩ := mem_iUnion.1 h
      rw [tCell i x hi]
      have he := F.trans (F.symm (T.orbital i ((T.column i).symm x)))
        (T.orbital (p i) ((T.column i).symm x))
      rw [(T.column i).apply_symm_apply] at he
      exact he
    · rw [tOut x h]
  have hCellμ (i : I) : (μ.restrict T.base).map (T.column i) = μ.restrict (cell i) := by
    have he : (T.column i) ⁻¹' cell i=T.base := by
      ext x
      simp only [mem_preimage,cell,equiv_mem_image_iff,MeasurableEquiv.symm_apply_apply]
    conv_rhs => rw [← (T.pmp i).map_eq,Measure.restrict_map (T.column i).measurable (mcell i),he]
  have htPiece (i : I) : (μ.restrict (cell i)).map t=μ.restrict (cell (p i)) := by
    have heq : t =ᵐ[μ.restrict (cell i)] f i :=
      (ae_restrict_mem (mcell i)).mono (fun x hx => tCell i x hx)
    rw [Measure.map_congr heq,← hCellμ i,Measure.map_map (mf i) (T.column i).measurable,
      ← hCellμ (p i)]
    have e : f i ∘ T.column i = (T.column (p i) : X→X) := by funext x; simp [f,comp_def]
    rw [e]
  have hμ : μ = Measure.sum (fun i => μ.restrict (cell i)) := by
    rw [← Measure.restrict_iUnion T.disjoint mcell]
    exact (Measure.restrict_eq_self_of_ae_mem T.conull).symm
  have htP : MeasurePreserving t μ μ := ⟨mt,by
    conv_lhs => rw [hμ,Measure.map_sum mt.aemeasurable]
    simp_rw [htPiece]
    exact (Measure.sum_comp_equiv p (fun i => μ.restrict (cell i))).trans hμ.symm⟩
  refine ⟨t,htP,hFO,?_⟩
  intro i x hx
  rw [tCell i _ ⟨x,hx,rfl⟩]
  simp [f,comp_def]

#print axioms permute_physical_tower_columns


abbrev PrefixWord (n : ℕ) := Fin n → Bool

def wordPrefix {m n : ℕ} (w : PrefixWord (m+n)) : PrefixWord m :=
  fun i => w (Fin.castAdd n i)

def wordSuffix {m n : ℕ} (w : PrefixWord (m+n)) : PrefixWord n :=
  fun i => w (Fin.natAdd m i)

def wordSplit (m n : ℕ) : PrefixWord (m+n) ≃ PrefixWord m × PrefixWord n where
  toFun w := (wordPrefix w,wordSuffix w)
  invFun p := Fin.addCases p.1 p.2
  left_inv w := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [wordPrefix]
    | right i => simp [wordSuffix]
  right_inv p := by
    apply Prod.ext <;> funext i
    · change (Fin.addCases p.1 p.2 : PrefixWord (m+n)) (Fin.castAdd n i) = p.1 i
      simp
    · change (Fin.addCases p.1 p.2 : PrefixWord (m+n)) (Fin.natAdd m i) = p.2 i
      simp

def wordFlip {n : ℕ} (s : Finset ℕ) (w : PrefixWord n) : PrefixWord n :=
  fun i => Bool.xor (decide (i.val∈s)) (w i)

theorem wordFlip_involutive {n : ℕ} (s : Finset ℕ) : Involutive (wordFlip (n:=n) s) := by
  intro w
  funext i
  change Bool.xor (decide (i.val∈s)) (Bool.xor (decide (i.val∈s)) (w i))=w i
  cases decide (i.val∈s) <;> cases w i <;> rfl

def wordFlipEquiv (n : ℕ) (s : Finset ℕ) : PrefixWord n ≃ PrefixWord n :=
  ⟨wordFlip s,wordFlip s,wordFlip_involutive s,wordFlip_involutive s⟩

theorem wordPrefix_flip {m n : ℕ} (s : Finset ℕ) (w : PrefixWord (m+n)) :
    wordPrefix (m:=m) (n:=n) (wordFlip s w) = wordFlip s (wordPrefix (m:=m) (n:=n) w) := by
  funext i
  change Bool.xor (decide ((Fin.castAdd n i).val ∈ s)) (w (Fin.castAdd n i)) =
    Bool.xor (decide (i.val ∈ s)) (w (Fin.castAdd n i))
  rfl

theorem wordSuffix_flip_eq {m n : ℕ} (s : Finset ℕ) (w : PrefixWord (m+n))
    (h : ∀ i∈s, i<m) : wordSuffix (m:=m) (n:=n) (wordFlip s w) = wordSuffix (m:=m) (n:=n) w := by
  funext i
  have hne : (Fin.natAdd m i).val ∉ s := by
    intro hn
    have ht := h _ hn
    change m + i.val < m at ht
    omega
  change Bool.xor (decide ((Fin.natAdd m i).val∈s)) (w (Fin.natAdd m i))=w (Fin.natAdd m i)
  rw [decide_eq_false hne]
  simp

abbrev prefixDepth (steps : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun n d => d+steps n) k

theorem prefixDepth_mono (steps : ℕ → ℕ) : Monotone (prefixDepth steps) :=
  monotone_nat_of_le_succ (fun _n => Nat.le_add_right _ _)

theorem prefixDepth_ge (steps : ℕ → ℕ) (h : ∀ n, 0 < steps n) (n : ℕ) :
    n≤prefixDepth steps n := by
  induction n with
  | zero => exact zero_le
  | succ n ih => have hn := h n; change n+1≤prefixDepth steps n+steps n; omega

#print axioms wordSplit
#print axioms wordFlip_involutive


/-- A coherent sequence keeps actual old columns, by right composition
with a suffix map independent of the old prefix. -/
structure CoherentPrefixTowers (μ : Measure X) (F : Setoid X) (steps : ℕ → ℕ) where
  tower : (n : ℕ) → DyadicPhysicalTower μ F (PrefixWord (prefixDepth steps n))
  suffix : (n : ℕ) → PrefixWord (steps n) → X ≃ᵐ X
  connect : ∀ (n : ℕ) (w : PrefixWord (prefixDepth steps n + steps n)),
    (tower (n+1)).column w = (suffix n (wordSuffix (m:=prefixDepth steps n) (n:=steps n) w)).trans
      ((tower n).column (wordPrefix (m:=prefixDepth steps n) (n:=steps n) w))
  baseConnect : ∀ n v, suffix n v '' (tower (n+1)).base ⊆ (tower n).base

namespace CoherentPrefixTowers
set_option linter.unusedSectionVars false
variable {μ : Measure X} {F : Setoid X} {steps : ℕ → ℕ} (P : CoherentPrefixTowers μ F steps)

def columnSet (n : ℕ) (w : PrefixWord (prefixDepth steps n)) : Set X :=
  (P.tower n).column w '' (P.tower n).base

theorem measurable_columnSet (n : ℕ) (w : PrefixWord (prefixDepth steps n)) :
    MeasurableSet (P.columnSet n w) :=
  ((P.tower n).column w).measurableEmbedding.measurableSet_image.mpr (P.tower n).measurableBase

def towerSupport (n : ℕ) : Set X := ⋃ w, P.columnSet n w

theorem measurable_towerSupport (n : ℕ) : MeasurableSet (P.towerSupport n) :=
  MeasurableSet.iUnion (P.measurable_columnSet n)

noncomputable def owner (n : ℕ) (x : X) : PrefixWord (prefixDepth steps n) := by
  classical
  exact if h : ∃ w, x∈P.columnSet n w then Classical.choose h else fun _ => false

theorem owner_of_mem (n : ℕ) (w : PrefixWord (prefixDepth steps n)) {x : X}
    (hx : x∈P.columnSet n w) : P.owner n x=w := by
  have h : ∃ w, x∈P.columnSet n w := ⟨w,hx⟩
  rw [owner,dite_eq_left h]
  by_contra hne
  exact disjoint_left.mp ((P.tower n).disjoint hne) (Classical.choose_spec h) hx

theorem owner_cell_of_memSupport (n : ℕ) {x : X} (hx : x∈P.towerSupport n) :
    x∈P.columnSet n (P.owner n x) := by
  obtain ⟨w,hw⟩ := mem_iUnion.1 hx
  rwa [P.owner_of_mem n w hw]

theorem measurable_owner (n : ℕ) : Measurable (P.owner n) := by
  classical
  intro V mV
  let default : PrefixWord (prefixDepth steps n) := fun _ => false
  have e : P.owner n ⁻¹' V =
      ((if default∈V then (P.towerSupport n)ᶜ else ∅) ∪
        ⋃ w : ↥V, P.columnSet n w.val) := by
    ext x
    by_cases hx : x∈P.towerSupport n
    · obtain ⟨w,hw⟩ := mem_iUnion.1 hx
      change P.owner n x∈V ↔ _
      rw [P.owner_of_mem n w hw]
      constructor
      · intro h
        exact Or.inr (mem_iUnion.2 ⟨⟨w,h⟩,hw⟩)
      · intro h
        rcases h with h|h
        · split at h
          · exact (h hx).elim
          · exact h.elim
        · obtain ⟨⟨w',hw'⟩,hy⟩ := mem_iUnion.1 h
          have e' := (P.owner_of_mem n w hw).symm.trans (P.owner_of_mem n w' hy)
          exact e'.symm ▸ hw'
    · have he : P.owner n x=default := dite_eq_right (fun ⟨w,hw⟩ => hx (mem_iUnion.2 ⟨w,hw⟩))
      change P.owner n x∈V ↔ _
      rw [he]
      constructor
      · intro h
        exact Or.inl (by rw [ite_eq_left h]; exact hx)
      · intro h
        rcases h with h|h
        · by_contra hn
          rw [ite_eq_right hn] at h
          exact h.elim
        · obtain ⟨w,hw⟩ := mem_iUnion.1 h
          exact (hx (mem_iUnion.2 ⟨w.val,hw⟩)).elim
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun w => P.measurable_columnSet n w)
  split
  · exact (P.measurable_towerSupport n).compl
  · exact MeasurableSet.empty

theorem child_column_subset (n : ℕ) (w : PrefixWord (prefixDepth steps (n+1))) :
    P.columnSet (n+1) w ⊆ P.columnSet n (wordPrefix (m:=prefixDepth steps n) (n:=steps n) w) := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨P.suffix n (wordSuffix (m:=prefixDepth steps n) (n:=steps n) w) y,P.baseConnect n _ ⟨y,hy,rfl⟩,by
    rw [P.connect]; rfl⟩

theorem support_antitone : Antitone P.towerSupport := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨w,hw⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨wordPrefix (m:=prefixDepth steps n) (n:=steps n) w,P.child_column_subset n w hw⟩

theorem owner_prefix_succ (n : ℕ) {x : X} (hx : x∈P.towerSupport (n+1)) :
    P.owner n x = wordPrefix (m:=prefixDepth steps n) (n:=steps n) (P.owner (n+1) x) :=
  P.owner_of_mem n _ (P.child_column_subset n _ (P.owner_cell_of_memSupport (n+1) hx))

noncomputable def readStage (n i : ℕ) (x : X) : Bool :=
  if h : i<prefixDepth steps n then P.owner n x ⟨i,h⟩ else false

theorem measurable_readStage (n i : ℕ) : Measurable (P.readStage n i) := by
  classical
  by_cases h : i<prefixDepth steps n
  · have he : P.readStage n i = fun x => P.owner n x ⟨i,h⟩ :=
      funext (fun _ => dite_eq_left h)
    rw [he]
    exact (measurable_pi_apply _).comp (P.measurable_owner n)
  · have he : P.readStage n i = fun _ => false := funext (fun _ => dite_eq_right h)
    rw [he]
    exact measurable_const

theorem readStage_agrees (i n m : ℕ) (hn : i<prefixDepth steps n) (hnm : n≤m)
    {x : X} (hx : x∈P.towerSupport m) :
    P.readStage n i x=P.readStage m i x := by
  induction m with
  | zero =>
    have he : n=0 := Nat.eq_zero_of_le_zero hnm
    subst n
    rfl
  | succ m ih =>
    by_cases he : n=m+1
    · subst n
      rfl
    · have hn' : n≤m := by omega
      have hs : x∈P.towerSupport m := P.support_antitone (Nat.le_succ m) hx
      have hm : i<prefixDepth steps m := hn.trans_le (prefixDepth_mono steps hn')
      have hm' : i<prefixDepth steps (m+1) := hm.trans_le (prefixDepth_mono steps (Nat.le_succ m))
      rw [ih hn' hs,readStage,readStage,dite_eq_left hm,dite_eq_left hm',P.owner_prefix_succ m hx]
      rfl

noncomputable def address (x : X) : Stream := fun i => P.readStage (i+1) i x

theorem measurable_address : Measurable P.address :=
  measurable_pi_iff.2 fun i => P.measurable_readStage (i+1) i

theorem address_stage_eq (hPos : ∀ n, 0<steps n) (n : ℕ) {x : X}
    (hx : ∀ m, x∈P.towerSupport m) (i : Fin (prefixDepth steps n)) :
    P.address x i.val = P.owner n x i := by
  have hI : i.val<prefixDepth steps (i.val+1) :=
    (Nat.lt_succ_self i.val).trans_le (prefixDepth_ge steps hPos _)
  let m := max n (i.val+1)
  have hA := P.readStage_agrees i.val (i.val+1) m hI (le_max_right _ _) (hx m)
  have hB := P.readStage_agrees i.val n m i.isLt (le_max_left _ _) (hx m)
  rw [show P.address x i.val=P.readStage (i.val+1) i.val x from rfl,hA,← hB,readStage,
    dite_eq_left i.isLt]

end CoherentPrefixTowers

#print axioms CoherentPrefixTowers.measurable_owner
#print axioms CoherentPrefixTowers.address_stage_eq


namespace CoherentPrefixTowers
variable {μ : Measure X} {F : Setoid X} {steps : ℕ → ℕ} (P : CoherentPrefixTowers μ F steps)

set_option maxHeartbeats 4300000 in
theorem finite_flip_physical_lift (hPos : ∀ n, 0<steps n) (s : Finset ℕ) :
    ∃ t : X → X, MeasurePreserving t μ μ ∧ (∀ x, F.r x (t x)) ∧
      ∀ᵐ x ∂μ, P.address (t x)=finiteTapeShift s (P.address x) := by
  classical
  let N := s.sup id + 1
  have hBound (i : ℕ) (hi : i∈s) : i < prefixDepth steps N := by
    have h' : i ≤ s.sup id := Finset.le_sup (f:=id) hi
    exact (Nat.lt_succ_of_le h').trans_le (prefixDepth_ge steps hPos N)
  obtain ⟨t,ht,htF,hMove⟩ := permute_physical_tower_columns (P.tower N)
    (wordFlipEquiv (prefixDepth steps N) s)
  have hLift (m : ℕ) : N≤m → ∀ w : PrefixWord (prefixDepth steps m), ∀ x∈(P.tower m).base,
      t ((P.tower m).column w x)=(P.tower m).column (wordFlip s w) x := by
    induction m with
    | zero =>
      intro h
      have eq : N=0 := Nat.eq_zero_of_le_zero h
      rw [← eq]
      exact hMove
    | succ m ih =>
      intro h w x hx
      by_cases he : N=m+1
      · revert w x hx
        rw [← he]
        exact hMove
      · have h' : N≤m := by omega
        have hS (i : ℕ) (hi : i∈s) : i<prefixDepth steps m :=
          (hBound i hi).trans_le (prefixDepth_mono steps h')
        rw [P.connect m w,P.connect m (wordFlip s w),wordPrefix_flip,wordSuffix_flip_eq s w hS]
        change t ((P.tower m).column (wordPrefix w) (P.suffix m (wordSuffix w) x)) =
          (P.tower m).column (wordFlip s (wordPrefix w)) (P.suffix m (wordSuffix w) x)
        exact ih h' _ _ (P.baseConnect m _ ⟨x,hx,rfl⟩)
  have hConull : ∀ᵐ x ∂μ, ∀ m, x∈P.towerSupport m :=
    ae_all_iff.2 fun m => (P.tower m).conull
  have hPair (m : ℕ) (hm : N≤m) {x : X} (hx : ∀ n, x∈P.towerSupport n) :
      t x∈P.columnSet m (wordFlip s (P.owner m x)) := by
    obtain ⟨y,hy,he⟩ := P.owner_cell_of_memSupport m (hx m)
    exact ⟨y,hy,(hLift m hm _ y hy).symm.trans (congrArg t he)⟩
  refine ⟨t,ht,htF,?_⟩
  filter_upwards [hConull] with x hx
  have htx (m : ℕ) : t x∈P.towerSupport m := by
    let z := max m N
    exact P.support_antitone (le_max_left m N) (mem_iUnion.2 ⟨_,hPair z (le_max_right m N) hx⟩)
  funext i
  let m := max (i+1) N
  have hi : i<prefixDepth steps m := (Nat.lt_succ_self i).trans_le
    ((le_max_left (i+1) N).trans (prefixDepth_ge steps hPos m))
  let w : Fin (prefixDepth steps m) := ⟨i,hi⟩
  have hx' := P.address_stage_eq hPos m hx w
  have hy' := P.address_stage_eq hPos m htx w
  have ho := P.owner_of_mem m _ (hPair m (le_max_right (i+1) N) hx)
  change P.address (t x) w.val=finiteTapeShift s (P.address x) w.val
  rw [hy',ho]
  change Bool.xor (decide (w.val∈s)) (P.owner m x w) =
    Bool.xor (decide (w.val∈s)) (P.address x w.val)
  rw [hx']

end CoherentPrefixTowers

#print axioms CoherentPrefixTowers.finite_flip_physical_lift



namespace DyadicPhysicalTower
set_option linter.unusedSectionVars false

def reindex {μ : Measure X} {F : Setoid X} {I J : Type*}
    (T : DyadicPhysicalTower μ F I) (e : J ≃ I) : DyadicPhysicalTower μ F J where
  base := T.base
  measurableBase := T.measurableBase
  column j := T.column (e j)
  pmp j := T.pmp (e j)
  orbital j := T.orbital (e j)
  disjoint := fun _ _ h => T.disjoint (e.injective.ne h)
  conull := T.conull.mono fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩

def zero (μ : Measure X) (F : Setoid X) : DyadicPhysicalTower μ F (PrefixWord 0) where
  base := univ
  measurableBase := MeasurableSet.univ
  column _ := MeasurableEquiv.refl _
  pmp _ := MeasurePreserving.id μ
  orbital _ _ := F.refl _
  disjoint := fun i j hn => (hn (Subsingleton.elim i j)).elim
  conull := ae_of_all _ fun x => mem_iUnion.2 ⟨default, x, mem_univ _, rfl⟩

end DyadicPhysicalTower

abbrev samplingDepth (k : ℕ) : ℕ :=
  Nat.rec 0 (fun n d => d+(2^d + (Nat.unpair n).2+1)) k

abbrev samplingStep (n : ℕ) : ℕ := 2^(samplingDepth n) + (Nat.unpair n).2+1

private theorem samplingStep_pos (n : ℕ) : 0<samplingStep n := Nat.zero_lt_succ _

private theorem samplingDepth_prefix (n : ℕ) : prefixDepth samplingStep n = samplingDepth n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prefixDepth samplingStep n + samplingStep n = samplingDepth n + samplingStep n
    rw [ih]

private theorem pow_summable_prefix_word_bound (d k : ℕ) (v : ℝ≥0∞) (hd : (2:ℝ≥0∞)^d * v=1) :
    (2:ℝ≥0∞)^d * (2:ℝ≥0∞)^(2^d : ℕ) * (v / (2:ℝ≥0∞)^(2^d+k+1)) =
      ((2:ℝ≥0∞)⁻¹)^(k+1) := by
  let X := (2:ℝ≥0∞)^d
  let Y := (2:ℝ≥0∞)^(2^d : ℕ)
  let Z := (2:ℝ≥0∞)^(k+1)
  have hy0 : Y≠0 := pow_ne_zero _ (by norm_num)
  have hyT : Y≠⊤ := ENNReal.pow_ne_top (by norm_num)
  have hZ : (2:ℝ≥0∞)^(2^d+k+1)=Y*Z := by
    rw [Nat.add_assoc,pow_add]
  rw [hZ,← ENNReal.inv_pow]
  change X * Y * (v / (Y*Z)) = Z⁻¹
  rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hy0) (Or.inl hyT)]
  calc
    _ = (X*v)*(Y*Y⁻¹)*Z⁻¹ := by ac_rfl
    _ = Z⁻¹ := by rw [show X*v=1 from hd,ENNReal.mul_inv_cancel hy0 hyT,one_mul,one_mul]

private theorem card_prefix_word (n : ℕ) : Fintype.card (PrefixWord n)=2^n := by
  classical
  simp

structure ObservableTowerStep (μ : Measure X) (F : Setoid X)
    (n : ℕ) (T : DyadicPhysicalTower μ F (PrefixWord (prefixDepth samplingStep n))) (Aobs : Set X) where
  next : DyadicPhysicalTower μ F (PrefixWord (prefixDepth samplingStep (n+1)))
  suffix : PrefixWord (samplingStep n) → X ≃ᵐ X
  connect : ∀ w : PrefixWord (prefixDepth samplingStep (n+1)),
    next.column w = (suffix (wordSuffix (m:=prefixDepth samplingStep n) (n:=samplingStep n) w)).trans
      (T.column (wordPrefix (m:=prefixDepth samplingStep n) (n:=samplingStep n) w))
  baseConnect : ∀ v, suffix v '' next.base⊆T.base
  read : PrefixWord (prefixDepth samplingStep (n+1)) → Bool
  errorBound : μ ((Aobs \ (⋃ j : {w // read w=true},next.column j '' next.base)) ∪
       ((⋃ j : {w // read w=true},next.column j '' next.base) \ Aobs)) ≤ ((2:ℝ≥0∞)⁻¹)^((Nat.unpair n).2+1)

set_option maxHeartbeats 4300000 in
noncomputable def chooseObservableTowerStep {A : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure A) [SigmaFinite η] (Chart : TransferIso (η.prod (fair ℕ)) μ)
    (F : Setoid X) (hF : AnalyticSet (graphOf F))
    (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
    (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
    (hErg : ∀ U : Set X, MeasurableSet U →
      (∀ x ∈ U, ∀ y, F.r x y → y∈U) → μ U=0 ∨ μ U=1)
    (n : ℕ) (T : DyadicPhysicalTower μ F (PrefixWord (prefixDepth samplingStep n)))
    (Aobs : Set X) (mObs : MeasurableSet Aobs) : ObservableTowerStep μ F n T Aobs := by
  classical
  apply Classical.choice
  let d := prefixDepth samplingStep n
  let k := samplingStep n
  let N := 2^k
  let a := μ T.base / (N : ℝ≥0∞)
  have hN : 0<N := Nat.pow_pos (by decide)
  have hNm0 : (N : ℝ≥0∞)≠0 := by exact_mod_cast hN.ne'
  have hNmT : (N : ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top N
  have hv0 : μ T.base ≠ 0 := by
    intro hz
    have ht := tower_base_mass T
    rw [hz,mul_zero] at ht
    exact zero_ne_one ht
  have hvT : μ T.base ≠ ⊤ := measure_ne_top μ _
  have ha : a ≠ 0 := (ENNReal.div_ne_zero).2 ⟨hv0,hNmT⟩
  have haT : a ≠ ⊤ := (ENNReal.div_lt_top hvT hNm0).ne
  have hMass : μ T.base=(N : ℝ≥0∞)*a := (ENNReal.mul_div_cancel hNm0 hNmT).symm
  obtain ⟨U,e,hcol,hsub,rd,O,hO,hErr⟩ :=
    approximate_observable_tower_extension μ η Chart F hF C hC hFib hErg T Aobs mObs N hN a ha haT hMass
  let ix : PrefixWord k ≃ Fin N := Fintype.equivFinOfCardEq (card_prefix_word k)
  let jx := (wordSplit d k).trans (Equiv.prodCongr (Equiv.refl (PrefixWord d)) ix)
  let T' : DyadicPhysicalTower μ F (PrefixWord (prefixDepth samplingStep (n+1))) := U.reindex jx
  let read : PrefixWord (prefixDepth samplingStep (n+1)) → Bool := rd ∘ jx
  refine ⟨⟨T',e ∘ ix,?_,?_,read,?_⟩⟩
  · intro w
    exact hcol (wordPrefix (m:=d) (n:=k) w) (ix (wordSuffix (m:=d) (n:=k) w))
  · intro v
    exact hsub (ix v)
  · have eO : O = ⋃ j : {w // read w=true},T'.column j '' T'.base := by
      rw [hO]
      ext x
      constructor
      · intro hx
        obtain ⟨p,hp⟩ := mem_iUnion.1 hx
        have hread : read (jx.symm p.val)=true := by change rd (jx (jx.symm p.val))=true; rw [jx.apply_symm_apply]; exact p.prop
        have hx' : x∈T'.column (jx.symm p.val) '' T'.base := by
          change x∈U.column (jx (jx.symm p.val)) '' U.base
          rw [jx.apply_symm_apply]
          exact hp
        exact mem_iUnion.2 ⟨⟨jx.symm p.val,hread⟩,hx'⟩
      · intro hx
        obtain ⟨p,hp⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨⟨jx p.val,p.prop⟩,hp⟩
    rw [← eO]
    refine hErr.trans_eq ?_
    have hFirst : (Fintype.card (PrefixWord d) : ℝ≥0∞) = (2:ℝ≥0∞)^d := by
      rw [card_prefix_word]; norm_cast
    have hSecond : (Fintype.card (PrefixWord d → Bool) : ℝ≥0∞) = (2:ℝ≥0∞)^(2^d : ℕ) := by
      rw [Fintype.card_fun, card_prefix_word, Fintype.card_bool]; norm_cast
    have hThird : (N : ℝ≥0∞) = (2:ℝ≥0∞)^(2^d + (Nat.unpair n).2+1) := by
      change ((2^k : ℕ) : ℝ≥0∞) = _
      rw [Nat.cast_pow,show k = 2^d+(Nat.unpair n).2+1 from by
        change 2^(samplingDepth n)+(Nat.unpair n).2+1=2^(prefixDepth samplingStep n)+(Nat.unpair n).2+1
        rw [samplingDepth_prefix]]
      norm_num
    have hFirstV := tower_base_mass T
    change (Fintype.card (PrefixWord d) : ℝ≥0∞)*μ T.base=1 at hFirstV
    rw [hFirst] at hFirstV
    change (Fintype.card (PrefixWord d) : ℝ≥0∞)*(Fintype.card (PrefixWord d → Bool) : ℝ≥0∞)*
      (μ T.base / (N : ℝ≥0∞)) = _
    rw [hFirst,hSecond,hThird]
    exact pow_summable_prefix_word_bound d (Nat.unpair n).2 (μ T.base) hFirstV

#print axioms chooseObservableTowerStep


section PhysicalAddress

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
variable (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure A) [SigmaFinite η]
variable (Chart : TransferIso (η.prod (fair ℕ)) μ) (F : Setoid X)
variable (hF : AnalyticSet (graphOf F))
variable (C : Set (A×Stream)) (hC : ∀ᵐ z ∂η.prod (fair ℕ), z∈C)
variable (hFib : ∀ z z' : A×Stream, z∈C → z'∈C → z.1=z'.1 → F.r (Chart.toFun z) (Chart.toFun z'))
variable (hErg : ∀ U : Set X, MeasurableSet U →
  (∀ x ∈ U, ∀ y, F.r x y → y∈U) → μ U=0 ∨ μ U=1)
variable (barcode : X → Stream) (mb : Measurable barcode)

private def barcodeCell (n : ℕ) : Set X := {x | barcode x (Nat.unpair n).1 = true}

include mb in
omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
private theorem measurable_barcodeCell (n : ℕ) : MeasurableSet (barcodeCell barcode n) :=
  measurableSet_eq_fun ((measurable_pi_apply _).comp mb) measurable_const

private noncomputable def observableTowers :
    (n : ℕ) → DyadicPhysicalTower μ F (PrefixWord (prefixDepth samplingStep n)) :=
  Nat.rec (DyadicPhysicalTower.zero μ F) (fun n T =>
    (chooseObservableTowerStep μ η Chart F hF C hC hFib hErg n T
      (barcodeCell barcode n) (measurable_barcodeCell barcode mb n)).next)

private noncomputable def actualObservableStep (n : ℕ) :
    ObservableTowerStep μ F n (observableTowers μ η Chart F hF C hC hFib hErg barcode mb n)
      (barcodeCell barcode n) :=
  chooseObservableTowerStep μ η Chart F hF C hC hFib hErg n
    (observableTowers μ η Chart F hF C hC hFib hErg barcode mb n)
    (barcodeCell barcode n) (measurable_barcodeCell barcode mb n)

private noncomputable def actualCoherentTowers : CoherentPrefixTowers μ F samplingStep where
  tower := observableTowers μ η Chart F hF C hC hFib hErg barcode mb
  suffix := fun n => (actualObservableStep μ η Chart F hF C hC hFib hErg barcode mb n).suffix
  connect := fun n => (actualObservableStep μ η Chart F hF C hC hFib hErg barcode mb n).connect
  baseConnect := fun n => (actualObservableStep μ η Chart F hF C hC hFib hErg barcode mb n).baseConnect

include hF hC hFib hErg mb in
set_option maxHeartbeats 4200000 in
theorem generating_physical_tower_sampler
    (inj : Injective barcode) :
    ∃ Y : Stream → X, MeasurePreserving Y (fair ℕ) μ ∧
      ∃ B : Set Stream, MeasurableSet B ∧ (∀ᵐ x ∂fair ℕ, x∈B) ∧
        ∀ x∈B, ∀ y∈B, FiniteTapeChanges x y → F.r (Y x) (Y y) := by
  classical
  let P := actualCoherentTowers μ η Chart F hF C hC hFib hErg barcode mb
  let step := actualObservableStep μ η Chart F hF C hC hFib hErg barcode mb
  let rd (i j : ℕ) (y : Stream) : Bool :=
    (step (Nat.pair i j)).read (fun w => y w.val)
  have mrd (i j : ℕ) : Measurable (rd i j) := by
    let n := Nat.pair i j
    exact (measurable_of_finite (step n).read).comp (measurable_pi_iff.2 fun w => measurable_pi_apply w.val)
  have ha : Measurable P.address := P.measurable_address
  have hc : ∀ᵐ x ∂μ, ∀ n, x∈P.towerSupport n :=
    ae_all_iff.2 fun n => (P.tower n).conull
  have hErr (i j : ℕ) : μ {x | rd i j (P.address x) ≠ barcode x i} ≤ ((2:ℝ≥0∞)⁻¹)^(j+1) := by
    let n := Nat.pair i j
    let O := ⋃ q : {w // (step n).read w=true},(step n).next.column q '' (step n).next.base
    let B := barcodeCell barcode n
    have hCol : ∀ᵐ x ∂μ, (rd i j (P.address x) = true ↔ x∈O) := by
      filter_upwards [hc] with x hx
      have hAddress : (fun w => P.address x w.val) = P.owner (n+1) x :=
        funext fun w => P.address_stage_eq samplingStep_pos (n+1) hx w
      have hr : rd i j (P.address x) = (step n).read (P.owner (n+1) x) := congrArg (step n).read hAddress
      rw [hr]
      constructor
      · intro h
        exact mem_iUnion.2 ⟨⟨P.owner (n+1) x,h⟩,P.owner_cell_of_memSupport (n+1) (hx (n+1))⟩
      · intro h
        obtain ⟨w,hw⟩ := mem_iUnion.1 h
        rw [P.owner_of_mem (n+1) w.val hw]
        exact w.prop
    have hB (x : X) : (x∈B ↔ barcode x i=true) := by
      change barcode x (Nat.unpair (Nat.pair i j)).1=true ↔ _
      rw [Nat.unpair_pair]
    have he : {x | rd i j (P.address x) ≠ barcode x i} =ᵐ[μ] (B\O) ∪ (O\B) := by
      filter_upwards [hCol] with x hx
      apply propext
      change rd i j (P.address x) ≠ barcode x i ↔ (x∈B ∧ x∉O) ∨ (x∈O ∧ x∉B)
      rw [← hx,hB]
      cases rd i j (P.address x) <;> cases barcode x i <;> decide
    rw [measure_congr he]
    have h := (step n).errorBound
    change μ ((B\O) ∪ (O\B)) ≤ ((2:ℝ≥0∞)⁻¹)^((Nat.unpair (Nat.pair i j)).2+1) at h
    rw [Nat.unpair_pair] at h
    exact h
  have hSum (i : ℕ) : (∑' j, μ {x | rd i j (P.address x)≠barcode x i})<⊤ := by
    refine (ENNReal.tsum_le_tsum (hErr i)).trans_lt ?_
    let a : ℝ≥0∞ := 2⁻¹
    have ha1 : a<1 := by norm_num [a]
    refine (ENNReal.tsum_le_tsum (g:=fun j => a^j) (fun j => ?_)).trans_lt ?_
    · change a^(j+1) ≤ a^j
      rw [pow_succ]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left ha1.le (show 0 ≤ a^j from bot_le))
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ha1)
  obtain ⟨D,mD,hD,hInj⟩ := address_injective_of_summable_tests μ P.address barcode ha mb inj rd mrd (fun i => (hSum i).ne)
  choose lift hP hL hCode using P.finite_flip_physical_lift samplingStep_pos
  exact base_sampler_of_equivariant_tape_address μ F P.address ha D mD hD hInj lift hP hL hCode

include hF hC hFib hErg in
set_option maxHeartbeats 4200000 in
/-- Corollary 14.2.2 on the original analytic relation and diffuse
chart. One invariant conull fair-tape domain serves every forbidden
relation on every distinct finite-change pair. -/
theorem printed_invertible_diffuse_sampler
    (mC : MeasurableSet C)
    (O : ℕ → Set (X × X)) (mO : ∀ n, MeasurableSet (O n))
    (Ret : Set A) (mRet : MeasurableSet Ret) (hRet : ∀ᵐ a ∂η, a∈Ret)
    (hO : ∀ n a b, a∈Ret → b∈Ret →
      (((fair ℕ).map (fun u => Chart.toFun (a,u))).prod
        ((fair ℕ).map (fun u => Chart.toFun (b,u)))) (O n) = 0) :
    ∃ T : Stream → X, IsPhysicalConullIso (fair ℕ) μ T ∧
      ∃ D : Set Stream, MeasurableSet D ∧ (∀ᵐ x ∂fair ℕ, x∈D) ∧
        InjOn T D ∧ (∀ a ∈ D, ∀ b, FiniteTapeChanges a b → b∈D) ∧
        (∀ a ∈ D, ∀ b, FiniteTapeChanges a b → F.r (T a) (T b)) ∧
        (∀ a ∈ D, ∀ b, a≠b → FiniteTapeChanges a b → ∀ i, (T a,T b) ∉ O i) := by
  obtain ⟨barcode,mb,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨Y,hY,B,mB,hB,hYF⟩ := generating_physical_tower_sampler μ η Chart F hF C hC hFib hErg barcode mb hi
  exact upgrade_fair_readout_to_orbit_isomorphism μ η Chart F C mC hC hFib Y hY B mB hB hYF O mO Ret mRet hRet hO

#print axioms printed_invertible_diffuse_sampler

end PhysicalAddress

end InvariantsUniversality.Transport.InvertibleSampler
