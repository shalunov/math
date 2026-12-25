import Native
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Finset.Lattice.Fold

/- Compact restriction and instruction-table lemmas from §8.5.5,
Git 486b7300cb54306d2348e71d16f06974ff18e928, lines 14363–14500.
The prefix neighbourhood uses the cylinder basis directly. -/
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.JPCube (Cantor)

/-- A countable-discrete instruction field continuous on a compact
carrier is an exact finite-prefix table on that carrier. The displayed
table is defined on every finite input, with arbitrary defaults only
where no point of the compact carrier has that prefix. -/
theorem discrete_instruction_finite_prefix_on_compact
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    {K : Set Cantor} (hK : IsCompact K) (f : Cantor→Y) (hf : ContinuousOn f K) :
    ∃ (N : ℕ) (table : (Fin N→Bool)→Y),∀ x∈K,table (fun i=>x i.1)=f x := by
  have hLocal (x : Cantor) (hx : x∈K) :
      ∃ n,∀ y∈K,y∈PiNat.cylinder x n→f y=f x := by
    have hopen : IsOpen ({f x} : Set Y) := isOpen_discrete _
    have hT : Tendsto f (𝓝[K] x) (𝓝 (f x)) := hf x hx
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (hT (hopen.mem_nhds (mem_singleton _)))
    obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
    obtain ⟨_,⟨z,n,rfl⟩,hz,hn⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hxU hU
    rw [← PiNat.mem_cylinder_iff_eq.mp hz] at hn
    exact ⟨n,fun y hy hyC=>hsub ⟨hUV (hn hyC),hy⟩⟩
  choose! n hN using hLocal
  obtain ⟨t,htK,htCover⟩ := hK.elim_nhds_subcover (fun x=>PiNat.cylinder x (n x))
    (fun x _=>(PiNat.isOpen_cylinder (E:=fun _ : ℕ=>Bool) x (n x)).mem_nhds (PiNat.self_mem_cylinder _ _))
  let N := t.sup n
  have hConst {x y : Cantor} (hx : x∈K) (hy : y∈K)
      (he : (fun i : Fin N=>x i.1)=(fun i : Fin N=>y i.1)) : f x=f y := by
    obtain ⟨z,hzt,hxz⟩:=mem_iUnion₂.mp (htCover hx)
    have hBounds : n z≤N := Finset.le_sup hzt
    have hyz : y∈PiNat.cylinder z (n z) := by
      refine PiNat.mem_cylinder_iff.mpr (fun i hi=>?_ )
      have he' := congrFun he.symm (⟨i,hi.trans_le hBounds⟩ : Fin N)
      exact he'.trans (PiNat.mem_cylinder_iff.mp hxz i hi)
    exact (hN z (htK z hzt) x hx hxz).trans (hN z (htK z hzt) y hy hyz).symm
  let table (p : Fin N→Bool) : Y :=
    if h : ∃ x∈K,(fun i : Fin N=>x i.1)=p then f h.choose else Classical.arbitrary Y
  refine ⟨N,table,?_⟩
  intro x hx
  have h : ∃ y∈K,(fun i : Fin N=>y i.1)=(fun i=>x i.1) := ⟨x,hx,rfl⟩
  change (if h : ∃ y∈K,(fun i : Fin N=>y i.1)=(fun i=>x i.1)
      then f h.choose else Classical.arbitrary Y)=f x
  rw [dite_eq_left h]
  exact hConst h.choose_spec.1 hx h.choose_spec.2

/-- The law is the actual pushed record law: no product or diffuseness
hypothesis occurs in the finite-prefix approximation. -/
theorem instruction_table_error_of_compact_lusin_carrier
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (μ : Measure Cantor) (f : Cantor→Y) {K : Set Cantor} (hK : IsCompact K)
    (hf : ContinuousOn f K) (ε : ℝ≥0∞) (hKsmall : μ Kᶜ<ε) :
    ∃ (N : ℕ) (table : (Fin N→Bool)→Y),
      μ {x | table (fun i=>x i.1)≠f x}<ε := by
  obtain ⟨N,T,hT⟩:=discrete_instruction_finite_prefix_on_compact hK f hf
  have hSub : {x | T (fun i=>x i.1)≠f x}⊆Kᶜ := by
    intro x hx hxK
    exact (show T (fun i=>x i.1)≠f x from hx) (hT x hxK)
  exact ⟨N,T,(measure_mono hSub).trans_lt hKsmall⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices

end

open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory TopologicalSpace Metric
namespace InvariantsUniversality.Transport.OrbitalComposition
namespace LusinRead
variable {Z W : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Pointwise Lusin restriction for a measurable map: there is a compact
set of arbitrarily small complementary measure, without a boundedness
assumption or altering the map on any null set. -/
theorem exists_compact_continuousOn_measure_compl_lt
    (μ : Measure Z) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : Z → W) (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Z, IsCompact K ∧ ContinuousOn f K ∧ μ Kᶜ < ε := by
  let A : Set (Set W) := insert univ (countableBasis W)
  let B := ↥A
  have : Countable B := ((countable_countableBasis W).insert _).to_subtype
  let b₀ : B := ⟨univ,mem_insert univ (countableBasis W)⟩
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε (B × Bool)
  let E (j : B × Bool) : Set Z :=
    if j.2 then f ⁻¹' j.1.val else (f ⁻¹' j.1.val)ᶜ
  have hE (j : B × Bool) : MeasurableSet (E j) := by
    have ho : IsOpen j.1.val := by
      rcases mem_insert_iff.mp j.1.property with h | h
      · rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis W).isOpen h
    have hm : MeasurableSet (f ⁻¹' j.1.val) := hf ho.measurableSet
    dsimp [E]
    split <;> first | exact hm | exact hm.compl
  have hL (j : B × Bool) :
      ∃ L : Set Z, L ⊆ E j ∧ IsCompact L ∧ μ (E j \ L) < e j :=
    (hE j).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ne_of_gt (he j))
  choose L hsub hLc hmass using hL
  let U (j : B) := L (j,true) ∪ L (j,false)
  have hU (j : B) : IsCompact (U j) := (hLc (j,true)).union (hLc (j,false))
  let K : Set Z := ⋂ j, U j
  have hKc : IsCompact K :=
    (hU b₀).of_isClosed_subset (isClosed_iInter fun j => (hU j).isClosed) (iInter_subset U b₀)
  have hKmass : μ Kᶜ < ε := by
    have hcov : Kᶜ ⊆ ⋃ j : B × Bool, E j \ L j := by
      intro x hx
      have hn : ¬ ∀ j, x ∈ U j := fun H => hx (mem_iInter.mpr H)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      by_cases h : x ∈ f ⁻¹' j.val
      · refine mem_iUnion.mpr ⟨(j,true),?_,fun ha => hj (Or.inl ha)⟩
        simpa [E] using h
      · refine mem_iUnion.mpr ⟨(j,false),?_,fun ha => hj (Or.inr ha)⟩
        simpa [E] using h
    exact ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => (hmass j).le))).trans_lt hes
  refine ⟨K,hKc,(isBasis_countableBasis W).continuousOn_iff.mpr ?_,hKmass⟩
  intro C hC
  let j : B := ⟨C,mem_insert_of_mem _ hC⟩
  have ht : L (j,true) ⊆ f ⁻¹' C := by
    simpa [E,j] using hsub (j,true)
  have hh : L (j,false) ⊆ (f ⁻¹' C)ᶜ := by
    simpa [E,j] using hsub (j,false)
  refine ⟨(L (j,false))ᶜ,(hLc (j,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hh h hx.1,hx.2⟩
  · intro hx
    rcases mem_iInter.mp hx.2 j with hx' | hx'
    · exact ⟨ht hx',hx.2⟩
    · exact (hx.1 hx').elim

end LusinRead

end InvariantsUniversality.Transport.OrbitalComposition

open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Transport.OrbitalComposition.LusinRead

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def actualFinitePrefix (n : ℕ) (x : Tape) (i : Fin n) := x i.val

theorem steiferActualNumericPrefixTable_for_arbitraryBorel
    (ν : Measure Tape) [IsFiniteMeasure ν] (H : Tape → ℕ)
    (mH : Measurable H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (T : (Fin n → Bool) → ℕ), ν.real {x | T (actualFinitePrefix n x) ≠ H x} < ε := by
  obtain ⟨K,hK,hC,hL⟩ := exists_compact_continuousOn_measure_compl_lt ν H mH
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨n,T,hT⟩ := instruction_table_error_of_compact_lusin_carrier ν H hK hC _ hL
  exact ⟨n,T,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hT⟩

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.steiferActualNumericPrefixTable_for_arbitraryBorel
