module

public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
import Mathlib.Tactic.Linarith

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology Classical
noncomputable section

namespace InvariantsUniversality.InvariantChoice.PredictionChange
open InvariantsUniversality.Transport.ConditionalRead

variable {A : Type*} [MeasurableSpace A]

theorem quantile_monotone_on_open (ρ : Measure (A×ℝ)) (a : A) :
    MonotoneOn (fun r=>quantile (cdf ρ) (a,r)) (Ioo 0 1) := by
  intro r hr s hs hrs
  apply (quantile_le_iff _ a hr (cdf_top _ _) (cdf_bot _ _) _).2
  exact hrs.trans ((quantile_le_iff _ a hs (cdf_top _ _) (cdf_bot _ _) _).1 le_rfl)

theorem atom_is_rational_quantile (ρ : Measure (A×ℝ)) (a : A) {r : ℝ}
    (hr : conditionalReal ρ a {r}≠0) : ∃ q : ℚ,quantile (cdf ρ) (a,q)=r := by
  let Q : ℝ→ℝ := fun u=>quantile (cdf ρ) (a,u)
  have hQ : Measurable Q := (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  have hPos : uniformReal (Q ⁻¹' {r})≠0 := by
    rw [←Measure.map_apply hQ (measurableSet_singleton r),uniformReal_map_quantile]
    exact hr
  have hPart : uniformReal ((Q ⁻¹' {r})∩Ioo 0 1)≠0 := by
    rw [measure_congr]
    · exact hPos
    · filter_upwards [ae_uniformReal_between] with u hu
      exact propext (and_iff_left hu)
  have hne : ((Q ⁻¹' {r})∩Ioo 0 1).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hPart
    exact hPart rfl
  obtain ⟨u,hu⟩ := hne
  have hOther : (((Q ⁻¹' {r})∩Ioo 0 1)\{u}).Nonempty := by
    by_contra h
    have hh : (Q ⁻¹' {r})∩Ioo 0 1⊆{u} := by
      intro v hv
      by_contra hvu
      exact h ⟨v,hv,hvu⟩
    exact hPart (measure_mono_null hh (show uniformReal {u}=0 by simp [uniformReal]))
  obtain ⟨v,hv⟩ := hOther
  have hun : u≠v := fun h=>hv.2 (by simp [h])
  have main {x y : ℝ} (hxy : x<y) (hx : x∈(Q ⁻¹' {r})∩Ioo 0 1)
      (hy : y∈(Q ⁻¹' {r})∩Ioo 0 1) : ∃ q : ℚ,Q q=r := by
    obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
    have hq : (q:ℝ)∈Ioo 0 1 := ⟨hx.2.1.trans hxq,hqy.trans hy.2.2⟩
    have hL := quantile_monotone_on_open ρ a hx.2 hq hxq.le
    have hU := quantile_monotone_on_open ρ a hq hy.2 hqy.le
    have ex : Q x=r := hx.1
    have ey : Q y=r := hy.1
    exact ⟨q,le_antisymm (hU.trans_eq ey) (ex.symm.trans_le hL)⟩
  exact (lt_or_gt_of_ne hun).elim (fun e=>main e hu hv.1) (fun e=>main e hv.1 hu)

def rationalQuantileGraph (ρ : Measure (A×ℝ)) : Set (A×ℝ) :=
  {z | ∃ q : ℚ,quantile (cdf ρ) (z.1,q)=z.2}

theorem rationalQuantileGraph_measurable (ρ : Measure (A×ℝ)) :
    MeasurableSet (rationalQuantileGraph ρ) := by
  have e : rationalQuantileGraph ρ=(⋃ q : ℚ,{z : A×ℝ | quantile (cdf ρ) (z.1,q)=z.2}) := by
    ext z
    simp [rationalQuantileGraph]
  rw [e]
  exact MeasurableSet.iUnion fun q=>measurableSet_eq_fun
    ((measurable_cdf_quantile ρ).comp (measurable_fst.prodMk measurable_const)) measurable_snd

theorem replay_measure_section (ρ : Measure (A×ℝ)) [IsFiniteMeasure ρ]
    {B : Set (A×ℝ)} (hB : MeasurableSet B) :
    ρ B=∫⁻ a,conditionalReal ρ a (Prod.mk a ⁻¹' B) ∂ρ.fst := by
  let J : A×ℝ→A×ℝ := fun z=>(z.1,quantile (cdf ρ) z)
  have hJ : Measurable J := measurable_fst.prodMk (measurable_cdf_quantile _)
  calc ρ B = ((ρ.fst.prod uniformReal).map J) B := by rw [show (ρ.fst.prod uniformReal).map J=ρ from exact_real_replay ρ]
       _ = _ := ?_
  rw [Measure.map_apply hJ hB,Measure.prod_apply (hJ hB)]
  apply lintegral_congr
  intro a
  have hQ : Measurable (fun u : ℝ=>quantile (cdf ρ) (a,u)) :=
    (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  rw [←uniformReal_map_quantile,Measure.map_apply hQ (measurable_prodMk_left hB)]
  rfl

theorem countable_sections_rational_quantile_carrier (ρ : Measure (A×ℝ)) [IsFiniteMeasure ρ]
    {B : Set (A×ℝ)} (hB : MeasurableSet B) (hCnt : ∀ a, (Prod.mk a ⁻¹' B).Countable)
    (hFull : ρ Bᶜ=0) : ρ (rationalQuantileGraph ρ)ᶜ=0 := by
  have hM : Measurable (fun a=>conditionalReal ρ a (Prod.mk a ⁻¹' Bᶜ)) := by
    let J : A×ℝ→A×ℝ := fun z=>(z.1,quantile (cdf ρ) z)
    have e : (fun a=>conditionalReal ρ a (Prod.mk a ⁻¹' Bᶜ))=
        (fun a=>uniformReal (Prod.mk a ⁻¹' (J ⁻¹' Bᶜ))) := by
      funext a
      have hQ : Measurable (fun u : ℝ=>quantile (cdf ρ) (a,u)) :=
        (measurable_cdf_quantile ρ).comp measurable_prodMk_left
      rw [←uniformReal_map_quantile,Measure.map_apply hQ (measurable_prodMk_left hB.compl)]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left
      ((measurable_fst.prodMk (measurable_cdf_quantile ρ)) hB.compl)
  have hNull : ∀ᵐ a ∂ρ.fst,conditionalReal ρ a (Prod.mk a ⁻¹' Bᶜ)=0 :=
    (lintegral_eq_zero_iff hM).1 ((replay_measure_section ρ hB.compl).symm.trans hFull)
  rw [replay_measure_section ρ (rationalQuantileGraph_measurable ρ).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hNull] with a ha
  let N := Prod.mk a ⁻¹' (rationalQuantileGraph ρ)ᶜ
  have hN : (conditionalReal ρ a) (N∩(Prod.mk a ⁻¹' B))=0 := by
    have hNC : (N∩(Prod.mk a ⁻¹' B)).Countable :=
      (hCnt a).mono inter_subset_right
    rw [←biUnion_of_singleton (N∩(Prod.mk a ⁻¹' B)),measure_biUnion_null_iff hNC]
    intro r hr
    by_contra hn
    obtain ⟨q,hq⟩ := atom_is_rational_quantile ρ a hn
    exact hr.1 ⟨q,hq⟩
  change conditionalReal ρ a N=0
  refine measure_mono_null (t:=(N∩(Prod.mk a ⁻¹' B)) ∪ (Prod.mk a ⁻¹' Bᶜ)) ?_
    (measure_union_null hN ha)
  intro r hr
  by_cases h : r∈Prod.mk a ⁻¹' B
  · exact Or.inl ⟨hr,h⟩
  · exact Or.inr h


theorem countable_borel_observation_cover {W Z : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure W} [IsFiniteMeasure μ] {F : W→A} {G : W→Z}
    (hF : Measurable F) (hG : Measurable G)
    {R : Set (A×Z)} (hR : MeasurableSet R) (hCnt : ∀ a,(Prod.mk a ⁻¹' R).Countable)
    (hAE : ∀ᵐ w ∂μ,(F w,G w)∈R) :
    ∃ g : ℚ→A→Z,(∀ q,Measurable (g q)) ∧ ∀ᵐ w ∂μ,∃ q,G w=g q (F w) := by
  let e := embeddingReal Z
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Z
  let K : A×Z→A×ℝ := fun z=>(z.1,e z.2)
  have hK : MeasurableEmbedding K := MeasurableEmbedding.id.prodMap he
  let J : W→A×ℝ := fun w=>(F w,e (G w))
  have hJ : Measurable J := hF.prodMk (he.measurable.comp hG)
  let ρ := μ.map J
  let B := K '' R
  have hB : MeasurableSet B := hK.measurableSet_image' hR
  have hBC (a : A) : (Prod.mk a ⁻¹' B).Countable := by
    apply ((hCnt a).image e).mono
    rintro r ⟨⟨x,z⟩,hz,hr⟩
    have hx : x=a := congrArg Prod.fst hr
    have hy : e z=r := congrArg Prod.snd hr
    exact ⟨z,hx ▸ hz,hy⟩
  have hBF : ρ Bᶜ=0 := (ae_iff (μ:=ρ) (p:=fun z=>z∈B)).1
    ((ae_map_iff hJ.aemeasurable hB).2 (hAE.mono (fun w h=>⟨(F w,G w),h,rfl⟩)))
  have he₂ := (ae_iff (μ:=ρ) (p:=fun z=>z∈rationalQuantileGraph ρ)).2
    (countable_sections_rational_quantile_carrier ρ hB hBC hBF)
  have hh := (ae_map_iff hJ.aemeasurable (rationalQuantileGraph_measurable ρ)).1 he₂
  let g (q : ℚ) (a : A) := he.invFun (quantile (cdf ρ) (a,q))
  refine ⟨g,fun q=>he.measurable_invFun.comp ((measurable_cdf_quantile ρ).comp
    (measurable_id.prodMk measurable_const)),?_⟩
  filter_upwards [hh] with w hw
  obtain ⟨q,hq⟩ := hw
  have hq' : quantile (cdf ρ) (F w,q)=e (G w) := hq
  exact ⟨q,(he.leftInverse_invFun (G w)).symm.trans (congrArg he.invFun hq').symm⟩

end InvariantsUniversality.InvariantChoice.PredictionChange
end
#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.countable_sections_rational_quantile_carrier

#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.countable_borel_observation_cover
