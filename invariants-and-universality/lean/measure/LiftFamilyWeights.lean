
module
public import CompactSmallReadouts
import all CompactSmallReadouts
public import Mathlib.SetTheory.Cardinal.Arithmetic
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

section NetworkAndWeight
universe u
open Cardinal
open scoped Cardinal

def TopologicalBasisSizes (Z : Type u) [TopologicalSpace Z] : Set Cardinal.{u} :=
  {c | ∃ B : Set (Set Z), IsTopologicalBasis B ∧ #(↑B)=c}

def TopologicalIndexedNetwork (Z : Type u) [TopologicalSpace Z] (N : Set (Set Z)) : Prop :=
  ∀ x : Z, ∀ U : Set Z, IsOpen U → x∈U → ∃ A∈N,x∈A ∧ A⊆U

def TopologicalNetworkSizes (Z : Type u) [TopologicalSpace Z] : Set Cardinal.{u} :=
  {c | ∃ N : Set (Set Z), TopologicalIndexedNetwork Z N ∧ #(↑N)=c}

def exactTopologicalWeight (Z : Type u) [TopologicalSpace Z] : Cardinal.{u} :=
  sInf (TopologicalBasisSizes Z)

def exactTopologicalNetworkWeight (Z : Type u) [TopologicalSpace Z] : Cardinal.{u} :=
  sInf (TopologicalNetworkSizes Z)

theorem topological_basis_is_network {Z : Type u} [TopologicalSpace Z] {N : Set (Set Z)}
    (hN : IsTopologicalBasis N) : TopologicalIndexedNetwork Z N :=
  fun _ _ ho hx => hN.exists_subset_of_mem_open hx ho

theorem exactTopologicalWeight_minimum (Z : Type u) [TopologicalSpace Z] :
    ∃ B : Set (Set Z), IsTopologicalBasis B ∧ #(↑B)=exactTopologicalWeight Z := by
  let S := TopologicalBasisSizes Z
  have hS : S.Nonempty := ⟨#({U : Set Z | IsOpen U} : Set (Set Z)),_,isTopologicalBasis_opens,rfl⟩
  obtain ⟨c,hc,hMin⟩ := wellFounded_lt.has_min S hS
  have he : sInf S=c := IsLeast.csInf_eq ⟨hc,fun x hx => le_of_not_gt (hMin x hx)⟩
  obtain ⟨B,hB,hBC⟩ := hc
  exact ⟨B,hB,hBC.trans he.symm⟩

theorem exactTopologicalNetworkWeight_minimum (Z : Type u) [TopologicalSpace Z] :
    ∃ N : Set (Set Z), TopologicalIndexedNetwork Z N ∧ #(↑N)=exactTopologicalNetworkWeight Z := by
  let S := TopologicalNetworkSizes Z
  have hS : S.Nonempty := ⟨#({U : Set Z | IsOpen U} : Set (Set Z)),_,
    topological_basis_is_network isTopologicalBasis_opens,rfl⟩
  obtain ⟨c,hc,hMin⟩ := wellFounded_lt.has_min S hS
  have he : sInf S=c := IsLeast.csInf_eq ⟨hc,fun x hx => le_of_not_gt (hMin x hx)⟩
  obtain ⟨N,hN,hNC⟩ := hc
  exact ⟨N,hN,hNC.trans he.symm⟩

theorem exactTopologicalWeight_le_basis {Z : Type u} [TopologicalSpace Z] {B : Set (Set Z)}
    (hB : IsTopologicalBasis B) : exactTopologicalWeight Z≤ #(↑B) :=
  csInf_le (OrderBot.bddBelow _) ⟨B,hB,rfl⟩

theorem exactTopologicalNetworkWeight_le_network {Z : Type u} [TopologicalSpace Z] {N : Set (Set Z)}
    (hN : TopologicalIndexedNetwork Z N) : exactTopologicalNetworkWeight Z≤ #(↑N) :=
  csInf_le (OrderBot.bddBelow _) ⟨N,hN,rfl⟩

theorem exactTopologicalWeight_mono_of_embedding {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {f : Z→W} (hf : IsEmbedding f) : exactTopologicalWeight Z≤exactTopologicalWeight W := by
  obtain ⟨B,hB,he⟩ := exactTopologicalWeight_minimum W
  exact (exactTopologicalWeight_le_basis (hf.isInducing.isTopologicalBasis hB)).trans
    (Cardinal.mk_image_le.trans_eq he)

theorem network_membership_is_injective {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    (N : Set (Set Z)) (hN : TopologicalIndexedNetwork Z N) :
    Injective (fun z : Z => {A : N | z∈A.1}) := by
  intro a b hab
  by_contra hn
  obtain ⟨A,hA,ha,hB⟩ := hN a {b}ᶜ isClosed_singleton.isOpen_compl (by simpa using hn)
  have hx : (⟨A,hA⟩ : N)∈{A : N | a∈A.1} := ha
  change {A : N | a∈A.1}={A : N | b∈A.1} at hab
  rw [hab] at hx
  exact (hB hx) (mem_singleton _)

theorem exactTopologicalNetworkWeight_le_card (Z : Type u) [TopologicalSpace Z] :
    exactTopologicalNetworkWeight Z≤ #Z := by
  let N := range (fun z : Z => ({z}:Set Z))
  refine (exactTopologicalNetworkWeight_le_network (N:=N) ?_).trans Cardinal.mk_range_le
  exact fun x U _ hx => ⟨{x},mem_range_self _,mem_singleton _,singleton_subset_iff.mpr hx⟩

theorem infinite_aleph0_le_exactNetworkWeight (Z : Type u) [TopologicalSpace Z] [T1Space Z]
    [Infinite Z] : ℵ₀≤exactTopologicalNetworkWeight Z := by
  obtain ⟨N,hN,hEq⟩ := exactTopologicalNetworkWeight_minimum Z
  rw [← hEq,Cardinal.aleph0_le_mk_iff]
  by_contra h
  letI : Finite N := not_infinite_iff_finite.mp h
  letI : Finite Z := Finite.of_injective _ (network_membership_is_injective N hN)
  exact not_finite Z

theorem card_le_two_power_exactWeight (Z : Type u) [TopologicalSpace Z] [T1Space Z] :
    #Z ≤ 2^(exactTopologicalWeight Z) := by
  obtain ⟨B,hB,he⟩ := exactTopologicalWeight_minimum Z
  rw [← he,← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective (network_membership_is_injective B (topological_basis_is_network hB))

theorem finite_cylinder_basis_card (J : Type u) :
    ∃ B : Set (Set (J→ℝ)), IsTopologicalBasis B ∧ #(↑B)≤max ℵ₀ #J := by
  classical
  let R := TopologicalSpace.countableBasis ℝ
  let c (L : List (J×R)) : Set (J→ℝ) := {x | ∀ t ∈ L, x t.1∈t.2.1}
  have ho (L : List (J×R)) : IsOpen (c L) := by
    have he : c L=⋂ t∈L.toFinset, (fun x : J→ℝ => x t.1) ⁻¹' t.2.1 := by
      ext x
      simp only [c,Set.mem_ofPred_eq,Set.mem_iInter,List.mem_toFinset,mem_preimage]
    rw [he]
    exact isOpen_biInter_finset fun t _ =>
      ((isBasis_countableBasis ℝ).isOpen t.2.2).preimage (continuous_apply t.1)
  have hB := isTopologicalBasis_pi (fun _ : J => isBasis_countableBasis ℝ)
  have hA : IsTopologicalBasis (range c) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨l,rfl⟩; exact ho l) ?_
    intro x U hx hU
    obtain ⟨_,⟨g,F,hg,rfl⟩,hxF,hFU⟩ := hB.exists_subset_of_mem_open hx hU
    let M : List (J×R) := F.toList.attach.map fun j => ⟨j.1,⟨g j.1,hg j.1 (Finset.mem_toList.mp j.2)⟩⟩
    have he : c M=(F : Set J).pi g := by
      ext z
      constructor
      · intro hz i hi
        let j : {x // x∈F.toList} := ⟨i,Finset.mem_toList.mpr hi⟩
        have hm : (⟨j.1,⟨g j.1,hg j.1 (Finset.mem_toList.mp j.2)⟩⟩ : J×R)∈M :=
          List.mem_map.mpr ⟨j,List.mem_attach _ _,rfl⟩
        exact hz _ hm
      · intro hz t ht
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact hz j.1 (Finset.mem_toList.mp j.2)
    exact ⟨c M,mem_range_self _,he.symm ▸ hxF,he.symm ▸ hFU⟩
  let K := max ℵ₀ #J
  have hK : ℵ₀≤K := le_max_left _ _
  have hR : #R≤ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (countable_countableBasis ℝ).to_subtype
  have hR' : Cardinal.lift.{u} #R≤K := by
    exact (show Cardinal.lift.{u} #R≤ℵ₀ from by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hR).trans hK
  have hProd : #(J×R)≤K := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero]
    exact (mul_le_mul' (le_max_right ℵ₀ #J) hR').trans_eq
      ((Cardinal.mul_eq_max hK hK).trans (max_self _))
  exact ⟨range c,hA,Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max _).trans (max_le hK hProd))⟩

theorem weight_le_of_real_coordinates {W J : Type u} [TopologicalSpace W] {f : W→(J→ℝ)}
    (hf : IsEmbedding f) :
    exactTopologicalWeight W ≤ max ℵ₀ #J := by
  obtain ⟨B,hB,hC⟩ := finite_cylinder_basis_card J
  exact (exactTopologicalWeight_le_basis (hf.isInducing.isTopologicalBasis hB)).trans (Cardinal.mk_image_le.trans hC)

theorem small_feature_coordinate_card_le (I : Type u) :
    #(I×ℕ×List (I×I))≤max ℵ₀ #I := by
  let K := max ℵ₀ #I
  have hK : ℵ₀≤K := le_max_left _ _
  have hI : #I≤K := le_max_right _ _
  have hKmul : K*K=K := (Cardinal.mul_eq_max hK hK).trans (max_self _)
  have hII : #(I×I)≤K := by
    rw [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hI hI).trans_eq hKmul
  have hL : #(List (I×I))≤K := (Cardinal.mk_list_le_max _).trans (max_le hK hII)
  have hNL : #(ℕ×List (I×I))≤K := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact (mul_le_mul' hK hL).trans_eq hKmul
  rw [Cardinal.mk_prod I (ℕ×List (I×I)),Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hI hNL).trans_eq hKmul

#print axioms weight_le_of_real_coordinates
end NetworkAndWeight

section ExactCompactLiftWeight
universe u v w
open Cardinal
open scoped Cardinal
variable {S : Type u} {X : Type v} {Y : Type w}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (P : Y→ActualNarrowRadonLaw S) (p : C(S,X))
variable (μ : Measure X) [IsFiniteMeasure μ]
variable (hP : ∀ i,(actualNarrowFamily P i).map p=μ) (hFull : GeneratedCompleteLiftFamily (actualNarrowFamily P) p μ)

include hP hFull in
/-- Chapter 11.8.2, with both the full Radon family and the extreme
boundary carrying their actual weak-star (narrow) topologies. -/
theorem printed_weights_of_lift_families (hC : IsCompact (range P)) (i₀ : Y) :
    let κ : Cardinal.{u} := ℵ₀+exactTopologicalNetworkWeight (actualBoundary P)
    exactTopologicalWeight (range P)≤κ ∧
    #(↑(range P))≤(2:Cardinal.{u})^κ ∧ (2:Cardinal.{u})^κ≤(2:Cardinal.{u})^(ℵ₀*#(↑(actualBoundary P))) ∧
    (Infinite (actualBoundary P) →
      exactTopologicalWeight (range P)=exactTopologicalWeight (actualBoundary P) ∧
      exactTopologicalWeight (actualBoundary P)=exactTopologicalNetworkWeight (actualBoundary P)) := by
  classical
  let D := actualBoundary P
  let F := range P
  let κ : Cardinal.{u} := ℵ₀+exactTopologicalNetworkWeight D
  have hReg : μ.Regular := by
    let R := actualNarrowPush p (P i₀)
    have h := R.regular
    change ((P i₀).law.map p).Regular at h
    exact (hP i₀) ▸ h
  letI := hReg
  obtain ⟨N,hN,hNC⟩ := exactTopologicalNetworkWeight_minimum D
  let NB (i : N) := Subtype.val '' i.1
  have hNB : IsRelativeIndexedNetwork D NB := by
    intro z hz U hU hzU
    let z' : D := ⟨z,hz⟩
    obtain ⟨A,hA,hzA,hAU⟩ := hN z' (Subtype.val⁻¹'U) (hU.preimage continuous_subtype_val) hzU
    exact ⟨⟨A,hA⟩,⟨z',hzA,rfl⟩,fun x ⟨u,hu,he⟩ => he ▸ hAU hu⟩
  obtain ⟨read,hRead⟩ := compact_small_readout_embedding P p μ hP hFull hC i₀ NB hNB
  have hκ : κ=max ℵ₀ (#N) := by
    dsimp only [κ]
    rw [← hNC,Cardinal.add_eq_max le_rfl]
  have hF : exactTopologicalWeight F≤κ := by
    rw [hκ]
    exact (weight_le_of_real_coordinates hRead).trans
      (max_le (le_max_left _ _) (small_feature_coordinate_card_le N))
  have hSub : D⊆F := by
    intro z hz
    obtain ⟨i,hi⟩ := hz.1
    exact ⟨i,actualNarrowLaw_ext hi⟩
  let f (z : D) : F := ⟨z.1,hSub z.2⟩
  have hf : IsEmbedding f := by
    have hV : IsInducing (Subtype.val : F→ActualNarrowRadonLaw S) := IsInducing.subtypeVal
    have he : IsInducing ((Subtype.val : F→ActualNarrowRadonLaw S)∘f) := IsInducing.subtypeVal
    exact ⟨hV.of_comp_iff.mp he,fun _ _ h => Subtype.ext (congrArg (fun z : F => z.1) h)⟩
  have hW : exactTopologicalWeight D≤exactTopologicalWeight F :=
    exactTopologicalWeight_mono_of_embedding hf
  have hNW : exactTopologicalNetworkWeight D≤exactTopologicalWeight D := by
    obtain ⟨B,hB,hb⟩ := exactTopologicalWeight_minimum D
    exact (exactTopologicalNetworkWeight_le_network (topological_basis_is_network hB)).trans_eq hb
  have hNe : (#D)≠0 := by
    obtain ⟨e,-⟩ := actual_compact_extreme_max_cut P p μ hP hFull hC i₀ univ MeasurableSet.univ 0
    have he : P e.1∈D :=
      (liftRangeMidpointExtreme_iff_trace p.continuous.measurable hP hFull e.1).mpr e.2
    exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨P e.1,he⟩⟩
  have hκD : κ≤ℵ₀*#D := by
    rw [hκ,Cardinal.mul_eq_max_of_aleph0_le_left le_rfl hNe]
    refine max_le (le_max_left _ _) ?_
    exact (hNC.trans_le (exactTopologicalNetworkWeight_le_card D)).trans (le_max_right _ _)
  refine ⟨hF,(card_le_two_power_exactWeight F).trans (Cardinal.power_le_power_left (by simp) hF),
    Cardinal.power_le_power_left (by simp) hκD,fun hInf => ?_⟩
  letI : Infinite D := hInf
  have hInfN := infinite_aleph0_le_exactNetworkWeight D
  have hEqκ : κ=exactTopologicalNetworkWeight D := by
    dsimp only [κ]
    rw [Cardinal.add_eq_max le_rfl,max_eq_right hInfN]
  have hw : exactTopologicalWeight F≤exactTopologicalNetworkWeight D := hF.trans_eq hEqκ
  exact ⟨le_antisymm (hw.trans hNW) hW,le_antisymm (hW.trans hw) hNW⟩

#print axioms printed_weights_of_lift_families
end ExactCompactLiftWeight

end
end InvariantsAndUniversality.MeasureGeometry
