module
public import PrintedCompactRadonKernel
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Topology.Bases

public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
section FiniteCoordinateNeighborhood
universe uj ua
variable {I : Type uj} {A : I→Type ua} [∀i,TopologicalSpace (A i)]

/-- A compact subset of an arbitrary product and any ambient open neighborhood
have an intermediate finite-coordinate open set. -/
theorem compact_pi_finite_coordinate_envelope {F U : Set (∀ i,A i)}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F⊆U) :
    ∃ (V : Set (∀ i,A i)) (s : Finset I), IsOpen V ∧ F⊆V ∧ V⊆U ∧
      ∀ x y : ∀ i,A i, (∀ i∈s,x i=y i)→(x∈V ↔ y∈V) := by
  classical
  have hBase := isTopologicalBasis_pi (fun i=>TopologicalSpace.isTopologicalBasis_opens (α:=A i))
  have hLoc (x : F) : ∃ (V : Set (∀ i,A i)) (s : Finset I),
      (x:∀ i,A i)∈V ∧ IsOpen V ∧ V⊆U ∧
      ∀ x y : ∀ i,A i,(∀ i∈s,x i=y i)→(x∈V ↔ y∈V) := by
    obtain ⟨V,hV,hx,hVU⟩ := hBase.exists_subset_of_mem_open (hFU x.prop) hU
    have ho := hBase.isOpen hV
    obtain ⟨B,s,_,rfl⟩ := hV
    exact ⟨_,s,hx,ho,hVU,fun a b hab=>by
      simp only [Set.mem_pi]
      constructor
      · intro ha i hi
        rw [←hab i hi]; exact ha i hi
      · intro hb i hi
        rw [hab i hi]; exact hb i hi⟩
  choose V s hx ho hu hs using hLoc
  obtain ⟨l,hl⟩ := hF.elim_finite_subcover V ho
    (fun x hxF=>mem_iUnion.mpr ⟨⟨x,hxF⟩,hx ⟨x,hxF⟩⟩)
  refine ⟨⋃ j∈l,V j,l.biUnion s,isOpen_biUnion (fun j _=>ho j),hl,
    iUnion₂_subset (fun j _=>hu j),fun x y hxy=>?_⟩
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j,hj,hxV⟩
    refine ⟨j,hj,(hs j x y (fun i hi=>hxy i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩))).mp hxV⟩
  · rintro ⟨j,hj,hyV⟩
    refine ⟨j,hj,(hs j x y (fun i hi=>hxy i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩))).mpr hyV⟩

#print axioms compact_pi_finite_coordinate_envelope
end FiniteCoordinateNeighborhood
section PositiveCompactProductTail
universe uj ua
variable {I : Type uj} {A : I→Type ua}
variable [∀ i,TopologicalSpace (A i)] [∀ i,CompactSpace (A i)] [∀ i,T2Space (A i)]
variable [∀ i,AddGroup (A i)] [∀ i,IsTopologicalAddGroup (A i)]

local instance (priority := 10000) productCubeBorel : MeasurableSpace (∀ i,A i) := borel _
local instance (priority := 10000) productCubeBorelSpace : BorelSpace (∀ i,A i) := ⟨rfl⟩

theorem positive_compact_product_contains_tail (μ : Measure (∀ i,A i))
    [IsFiniteMeasure μ] [μ.Regular] [μ.IsAddLeftInvariant] {F : Set (∀ i,A i)}
    (hF : IsCompact F) (hPos : 0<μ F) :
    ∃ J : Set I, J.Countable ∧ ∃ x : ∀ i,A i,
      ∀ y : ∀ i,A i, (∀ i∈J,y i=x i)→y∈F := by
  classical
  let Q := {q : ℚ // 0<(q:ℝ)}
  let ε (q : Q) := ENNReal.ofReal (q.val:ℝ)
  have hε (q : Q) : 0<ε q := ENNReal.ofReal_pos.mpr q.prop
  have hAp (q : Q) : ∃ (V : Set (∀ i,A i)) (s : Finset I),
      IsOpen V ∧ F⊆V ∧ μ (V \ F)<ε q ∧
      ∀ x y : ∀ i,A i,(∀ i∈s,x i=y i)→(x∈V ↔ y∈V) := by
    obtain ⟨U,hFU,hU,hSmall⟩ := hF.exists_isOpen_lt_add (μ:=μ) (hε q).ne'
    obtain ⟨V,s,hV,hFV,hVU,hSlot⟩ := compact_pi_finite_coordinate_envelope hF hU hFU
    exact ⟨V,s,hV,hFV,(measure_mono (sdiff_subset_sdiff_left hVU)).trans_lt
      (measure_sdiff_lt_of_lt_add hF.nullMeasurableSet hFU (measure_ne_top μ _) hSmall),hSlot⟩
  choose V s hV hFV hD hSlot using hAp
  let E := ⋂ q,V q
  let J : Set I := ⋃ q,(s q:Set I)
  have hJ : J.Countable := Set.countable_iUnion (fun q=>(s q).countable_toSet)
  have hFE : F⊆E := subset_iInter hFV
  have hE : MeasurableSet E := MeasurableSet.iInter (fun q=>(hV q).measurableSet)
  have hNull : μ (E \ F)=0 := by
    apply le_antisymm ?_ zero_le
    by_contra! h
    obtain ⟨r,_,hr₀,hr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    let q : Q := ⟨r,Real.toNNReal_pos.mp (ENNReal.coe_pos.mp hr₀)⟩
    have hu : E \ F⊆V q \ F := sdiff_subset_sdiff_left (iInter_subset V q)
    exact ((measure_mono hu).trans_lt (hD q)).not_ge hr.le
  let ν := μ.restrict E
  letI : ν.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hNu : 0<ν univ := by
    change 0<μ.restrict E univ
    rw [Measure.restrict_apply_univ]
    exact hPos.trans_le (measure_mono hFE)
  have hConull : ν Fᶜ=0 := by
    change μ.restrict E Fᶜ=0
    rw [Measure.restrict_apply hF.isClosed.isOpen_compl.measurableSet,inter_comm]
    exact hNull
  have hSupp : ∃ x : ∀ i,A i,∀ O : Set (∀ i,A i),IsOpen O→x∈O→0<ν O := by
    by_contra! hNo
    choose O hO hx hMass using hNo
    have hWhole : (⋃ i,O i)=univ := eq_univ_of_forall (fun x=>mem_iUnion.mpr ⟨x,hx x⟩)
    have hNone := radon_arbitrary_open_union_null ν O hO (fun x=>le_antisymm (hMass x) zero_le)
    exact hNu.ne' (hWhole ▸ hNone)
  obtain ⟨x,hx⟩ := hSupp
  refine ⟨J,hJ,x,fun y hxy=>?_⟩
  let t := y-x
  let T (z : ∀ i,A i) := t+z
  have hTx : T x=y := sub_add_cancel y x
  have ht : Continuous T := continuous_const.add continuous_id
  have hTsec : T ⁻¹' E=E := by
    ext z
    simp only [mem_preimage,E,mem_iInter]
    apply forall_congr'
    intro q
    exact hSlot q (T z) z (fun i hi=>by
      have hiJ : i∈J := mem_iUnion.mpr ⟨q,hi⟩
      change (y i-x i)+z i=z i
      rw [hxy i hiJ,sub_self,zero_add])
  have hInv : ν.map T=ν := calc
    _ = (μ.restrict (T ⁻¹' E)).map T := by rw [hTsec]
    _ = (μ.map T).restrict E := (Measure.restrict_map ht.measurable hE).symm
    _ = _ := by rw [Measure.IsAddLeftInvariant.map_add_left_eq_self]
  by_contra hOut
  have hOpen : IsOpen (T ⁻¹' Fᶜ) := hF.isClosed.isOpen_compl.preimage ht
  have hBig := hx _ hOpen (show T x∈Fᶜ by rwa [hTx])
  have hZero : ν (T ⁻¹' Fᶜ)=0 := by
    rw [←Measure.map_apply ht.measurable hF.isClosed.isOpen_compl.measurableSet,hInv]
    exact hConull
  exact hBig.ne' hZero

#print axioms positive_compact_product_contains_tail
end PositiveCompactProductTail
section ActualFairCoinCube

local instance : IsTopologicalAddGroup (Fin 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

local instance (priority := 10000) coinCubeBorel (I : Type*) : MeasurableSpace (I→Fin 2) := borel _
local instance (priority := 10000) coinCubeBorelSpace (I : Type*) : BorelSpace (I→Fin 2) := ⟨rfl⟩

def fairCoinCubePositiveCompacts (I : Type*) : TopologicalSpace.PositiveCompacts (I→Fin 2) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def fairCoinCubeHaar (I : Type*) : Measure (I→Fin 2) :=
  Measure.addHaarMeasure (fairCoinCubePositiveCompacts I)

instance fairCoinCubeHaar_prob (I : Type*) : IsProbabilityMeasure (fairCoinCubeHaar I) :=
  ⟨Measure.addHaarMeasure_self (K₀:=fairCoinCubePositiveCompacts I)⟩

instance fairCoinCubeHaar_regular (I : Type*) : (fairCoinCubeHaar I).Regular := by
  unfold fairCoinCubeHaar
  infer_instance

instance fairCoinCubeHaar_inv (I : Type*) : (fairCoinCubeHaar I).IsAddLeftInvariant := by
  unfold fairCoinCubeHaar
  infer_instance

/-- Lemma 11.9.5, with actual normalized fair Haar on the original product
topology, an arbitrary index set, and a single countable-coordinate word. -/
theorem printed_positive_compact_subset_coin_contains_tail {I : Type*} {F : Set (I→Fin 2)}
    (hF : IsCompact F) (hPos : 0<fairCoinCubeHaar I F) :
    ∃ J : Set I,J.Countable ∧ ∃ u : J→Fin 2,
      {x : I→Fin 2 | ∀ j : J,x j.val=u j}⊆F := by
  obtain ⟨J,hJ,x,hx⟩ := positive_compact_product_contains_tail (fairCoinCubeHaar I) hF hPos
  exact ⟨J,hJ,fun j=>x j.val,fun y hy=>hx y (fun i hi=>hy ⟨i,hi⟩)⟩

#print axioms printed_positive_compact_subset_coin_contains_tail
end ActualFairCoinCube
end
end InvariantsAndUniversality.MeasureGeometry
