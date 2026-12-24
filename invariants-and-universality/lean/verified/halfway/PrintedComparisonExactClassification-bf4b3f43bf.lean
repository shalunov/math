module
public import PrintedComparisonExactEqualType
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y} {μ : Measure Y}

theorem surjective_split_is_full_marked_isometry [∀ i,IsFiniteMeasure (G i)]
    (S : ActualMarkedPositiveSplit G H p q) (hS : Function.Surjective S.insert)
    (mp : Measurable p) (mq : Measurable q)
    (hm : ∀ i,(G i).map p=μ) (hFull : GeneratedCompleteLiftFamily G p μ) :
    ∃ T : I→Measure W, MarkedIsometricLawFamily G H p q μ T ∧ Set.range T=actualLiftSet H q μ := by
  let A := S.toMarkedBandLatticeArrow
  let T (i : I) := A.arrow.map (G i)
  have mem (i : I) := CountablyGeneratedAC.generator G i
  have hi (i : I) : T i∈actualLiftSet H q μ :=
    ⟨A.arrow.finite _ (mem i),A.arrow.mem _ (mem i),(A.mark _ (mem i)).trans (hm i)⟩
  refine ⟨T,⟨hi,?_,?_⟩,?_⟩
  · intro E hE i j k ek
    change A.arrow.map (G k)=(A.arrow.map (G i)).restrict (q⁻¹' E)+
      (A.arrow.map (G j)).restrict (q⁻¹' Eᶜ)
    rw [finiteDecoder_congr (D:=A.arrow.map) _ _ ek,A.arrow.add,
      A.base_cut mp mq _ (mem i) hE,A.base_cut mp mq _ (mem j) hE.compl]
  · intro i j
    have ac := (mem i).mono (inf_le_left : G i⊓G j≤G i)
    change (T i univ).toReal-((A.arrow.map (G i)⊓A.arrow.map (G j)) univ).toReal=_
    rw [← A.inf _ _ (mem i) (mem j),A.mass mp mq _ ac]
    unfold T overlapDistance
    rw [A.mass mp mq _ (mem i)]
  · apply le_antisymm
    · rintro _ ⟨i,rfl⟩
      exact hi i
    · intro y hy
      obtain ⟨x,eq⟩ := hS ⟨y,hy.1,hy.2.1⟩
      let _ := x.2.1
      have eu : (S.insert x).1=y := congrArg Subtype.val eq
      have ex : x.1.map p=μ := (S.insert_mark x).symm.trans (eu ▸ hy.2.2)
      obtain ⟨i,ei⟩ := hFull x.1 x.2.2 ex
      have ef : A.arrow.map x.1=(S.insert x).1 :=
        extendMarkedConeMap_on S.insert S.insert_add S.insert_smul _ x.2.2
      exact ⟨i,(finiteDecoder_congr (D:=A.arrow.map) _ _ ei).trans (ef.trans eu)⟩

theorem reversed_full_marked_isometry [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    (mp : Measurable p) [IsFiniteMeasure μ] (T : I→Measure W)
    (hm : ∀ i,(G i).map p=μ) (ht : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ) (hFullH : GeneratedCompleteLiftFamily H q μ)
    (M : MarkedIsometricLawFamily G H p q μ T) (hR : Set.range T=actualLiftSet H q μ) :
    ∃ U : J→Measure X,MarkedIsometricLawFamily H G q p μ U ∧ Set.range U=actualLiftSet G p μ := by
  classical
  let _ : ∀ i,IsFiniteMeasure (T i) := fun i=>(M.1 i).1
  have ex (j : J) : H j∈Set.range T := hR.symm ▸
    (show H j∈actualLiftSet H q μ from ⟨inferInstance,CountablyGeneratedAC.generator H j,ht j⟩)
  let i (j : J) := (ex j).choose
  have ei (j : J) : T (i j)=H j := (ex j).choose_spec
  let U (j : J) := G (i j)
  have swap {v w : I} (e : T v=T w) : G v=G w := by
    refine markedImages_eq_of_source_eq T G (fun x y=>(M.2.2 x y).symm) ?_ e
    exact (finite_map_univ mp (hm v)).trans (finite_map_univ mp (hm w)).symm
  refine ⟨U,⟨fun j=>⟨inferInstance,CountablyGeneratedAC.generator G (i j),hm (i j)⟩,?_,?_⟩,?_⟩
  · intro E hE j k l ep
    obtain ⟨s,hs⟩ := generatedComplete_implies_paste G mp μ hm hFull (p⁻¹' E) ⟨E,hE,rfl⟩ (i j) (i k)
    have hs' : G s= (G (i j)).restrict (p⁻¹' E)+(G (i k)).restrict (p⁻¹' Eᶜ) := by
      simpa only [preimage_compl] using hs
    have hs'' := M.2.1 E hE (i j) (i k) s hs'
    rw [ei,ei,← ep,← ei] at hs''
    exact (swap hs''.symm).trans hs'
  · intro j k
    change overlapDistance (G (i j)) (G (i k))=_
    rw [← M.2.2,ei,ei]
  · apply le_antisymm
    · rintro y ⟨j,rfl⟩
      exact ⟨inferInstanceAs (IsFiniteMeasure (G (i j))),CountablyGeneratedAC.generator G (i j),hm (i j)⟩
    · intro y hy
      let _ := hy.1
      obtain ⟨v,hv⟩ := hFull y hy.2.1 hy.2.2
      have target := M.1 v
      let _ := target.1
      obtain ⟨j,hj⟩ := hFullH (T v) target.2.1 target.2.2
      exact ⟨j,(swap ((ei j).trans hj)).trans hv⟩

theorem printed_11_4_2_b_classifies_marked_isometry [Nonempty I] [Nonempty J]
    [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (ht : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ) (hFullH : GeneratedCompleteLiftFamily H q μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u})
    (hG : PrintedExactTypeFields p G μ bG) (hH : PrintedExactTypeFields q H μ bH) :
    (∀ τ,bG τ=ᵐ[μ] bH τ)↔
      ∃ T : I→Measure W,MarkedIsometricLawFamily G H p q μ T ∧ Set.range T=actualLiftSet H q μ := by
  refine ⟨?_,?_⟩
  · intro eq
    obtain ⟨D,hs⟩ := printed_11_4_2_equal_b_gives_bijective_split mp mq μ hm ht bG bH hG hH eq
    exact surjective_split_is_full_marked_isometry D hs mp mq hm hFull
  · rintro ⟨T,M,hR⟩
    obtain ⟨U,N,hU⟩ := reversed_full_marked_isometry mp T hm ht hFull hFullH M hR
    have le₁ := (printed_11_4_2_b_iff_face mp mq μ hm ht hFull bG bH hG hH).mpr
      ⟨T,M,hR.symm ▸ subband_lifts_are_face H mq (CountablyGeneratedAC.generator H)⟩
    have le₂ := (printed_11_4_2_b_iff_face mq mp μ ht hm hFullH bH bG hH hG).mpr
      ⟨U,N,hU.symm ▸ subband_lifts_are_face G mp (CountablyGeneratedAC.generator G)⟩
    intro τ
    filter_upwards [le₁ τ,le₂ τ] with x h₁ h₂ using le_antisymm h₁ h₂

#print axioms printed_11_4_2_b_classifies_marked_isometry
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
