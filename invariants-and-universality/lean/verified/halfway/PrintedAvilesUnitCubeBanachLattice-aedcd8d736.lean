module
public import PrintedCompactRadonKernel
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

public import PrintedPositiveCompactCoinTail
import all PrintedPositiveCompactCoinTail
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.SetTheory.Cardinal.Arithmetic

public import PrintedCorsonBanachEmbeddingExclusion
import all PrintedCorsonBanachEmbeddingExclusion

public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
section BinaryReadings
/-- Ordinary binary expansion, including the all-ones representation of 1. -/
def coinBitsToUnitInterval : C((ℕ→Fin 2),unitInterval) :=
  ⟨fun b=>⟨Real.ofDigits b,Real.ofDigits_nonneg b,Real.ofDigits_le_one b⟩,
    Real.continuous_ofDigits.subtype_mk _⟩

theorem coinBitsToUnitInterval_surjective : Surjective coinBitsToUnitInterval := by
  intro x
  obtain ⟨b,_,hb⟩ := Real.ofDigits_SurjOn (b:=2) (by decide) x.prop
  exact ⟨b,Subtype.ext hb⟩

def binaryBitEquiv : Fin 2 ≃ Bool :=
  ⟨fun k=>k=1,fun t=>if t then 1 else 0,by decide,by decide⟩

def coinBitsAsBool : C((ℕ→Fin 2),(ℕ→Bool)) :=
  ⟨fun b k=>binaryBitEquiv (b k),continuous_pi (fun k=>
    (continuous_of_discreteTopology : Continuous binaryBitEquiv).comp (continuous_apply k))⟩

theorem coinBitsAsBool_injective : Injective coinBitsAsBool := by
  intro a b h
  exact funext (fun n=>binaryBitEquiv.injective (congrFun h n))

def coinBitsCantorIntoInterval : C((ℕ→Fin 2),unitInterval) :=
  let h := cantorSetHomeomorphNatToBool.symm
  ⟨fun x=>⟨(h (coinBitsAsBool x)).val,cantorSet_subset_unitInterval (h (coinBitsAsBool x)).prop⟩,
    (continuous_subtype_val.comp (h.continuous.comp coinBitsAsBool.continuous)).subtype_mk _⟩

theorem coinBitsCantorIntoInterval_injective : Injective coinBitsCantorIntoInterval := by
  intro a b h
  apply coinBitsAsBool_injective
  apply cantorSetHomeomorphNatToBool.symm.injective
  exact Subtype.ext (congrArg (fun z : unitInterval=>z.val) h)

universe uΓ
variable (Γ : Type uΓ)

def coinDomainReading (j : Γ) : C((Γ×ℕ→Fin 2),(ℕ→Fin 2)) :=
  ⟨fun a n=>a (j,n),continuous_pi (fun n=>continuous_apply (j,n))⟩

def coinCompactIntoUnitCube : C((Γ×ℕ→Fin 2),(Γ→unitInterval)) :=
  ⟨fun a j=>coinBitsCantorIntoInterval (coinDomainReading Γ j a),
    continuous_pi (fun j=>coinBitsCantorIntoInterval.continuous.comp
      (coinDomainReading Γ j).continuous)⟩

theorem coinCompactIntoUnitCube_injective : Injective (coinCompactIntoUnitCube Γ) := by
  intro a b h
  funext j
  rcases j with ⟨j,n⟩
  exact congrFun (coinBitsCantorIntoInterval_injective (congrFun h j)) n

def unitCubeBinaryExpansion : C((Γ×ℕ→Fin 2),(Γ→unitInterval)) :=
  ⟨fun a j=>coinBitsToUnitInterval (coinDomainReading Γ j a),
    continuous_pi (fun j=>coinBitsToUnitInterval.continuous.comp (coinDomainReading Γ j).continuous)⟩

theorem unitCubeBinaryExpansion_surjective : Surjective (unitCubeBinaryExpansion Γ) := by
  intro x
  choose b hb using fun j=>coinBitsToUnitInterval_surjective (x j)
  exact ⟨fun k=>b k.1 k.2,funext hb⟩

#print axioms coinCompactIntoUnitCube_injective
#print axioms unitCubeBinaryExpansion_surjective
end BinaryReadings
section FairCoinCompactPolish
universe ui
variable {I : Type ui}

local instance : IsTopologicalAddGroup (Fin 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

local instance (priority := 10000) : MeasurableSpace (I→Fin 2) := borel _
local instance (priority := 10000) : BorelSpace (I→Fin 2) := ⟨rfl⟩

theorem fairCoinCubeHaar_singleton_eq_zero [Infinite I] (x : I→Fin 2) :
    fairCoinCubeHaar I {x}=0 := by
  classical
  let μ := fairCoinCubeHaar I
  let e := Infinite.natEmbedding I
  let z (n : ℕ) (i : I) : Fin 2 := if i=e n then 1 else 0
  have hz : Injective z := by
    intro n k h
    by_contra hne
    have hnk : e n≠e k := fun h=>hne (e.injective h)
    have c := congrFun h (e n)
    simp [z,hnk] at c
  have hMass (y : I→Fin 2) : μ {y}=μ {x} := by
    let a := y-x
    let A (u : I→Fin 2) := a+u
    have hA : Continuous A := (continuous_const : Continuous (fun _ : I→Fin 2=>a)).add continuous_id
    have hmap : μ.map A=μ := Measure.IsAddLeftInvariant.map_add_left_eq_self a
    have hpre : A ⁻¹' {y}={x} := by
      ext u
      change y-x+u=y ↔ u=x
      exact ⟨fun h=>add_left_cancel (h.trans (sub_add_cancel y x).symm),fun h=>h ▸ sub_add_cancel _ _⟩
    calc
      μ {y}=μ.map A {y} := congrArg (fun ν : Measure (I→Fin 2)=>ν {y}) hmap.symm
      _=μ (A ⁻¹' {y}) := Measure.map_apply hA.measurable (measurableSet_singleton _)
      _=μ {x} := by rw [hpre]
  by_contra h
  have h' : μ {x}≠0 := h
  have hsum : μ (⋃ n : ℕ,{z n})=∞ := by
    rw [measure_iUnion (fun n k hnk=>Set.disjoint_singleton.mpr (fun he=>hnk (hz he)))
      (fun _=>measurableSet_singleton _)]
    simp only [hMass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h'
  exact (measure_ne_top _ _) hsum

theorem positive_fair_coin_compact_uncountable [Infinite I] {F : Set (I→Fin 2)}
    (hF : 0<fairCoinCubeHaar I F) : ¬ F.Countable := by
  intro hf
  exact hF.ne' ((measure_null_iff_singleton hf).mpr (fun x _=>fairCoinCubeHaar_singleton_eq_zero x))

#print axioms positive_fair_coin_compact_uncountable
end FairCoinCompactPolish
section UnitCubeImagesFromCoinSheets
universe uΓ uL
variable {Γ : Type uΓ} {L : Type uL} [TopologicalSpace L] [CompactSpace L] [T2Space L]

/-- Coordinatewise Tietze here is real Tietze followed by clipping. -/
local instance unitIntervalTietzeFromReal : TietzeExtension unitInterval := by
  let i : C(unitInterval,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : C(ℝ,unitInterval) :=
    ⟨fun x=>⟨max 0 (min 1 x),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _⟩
  apply TietzeExtension.of_retract i r
  ext x
  change max 0 (min 1 x.val)=x.val
  rw [min_eq_right x.prop.2,max_eq_right x.prop.1]

theorem unitCube_closed_subspace_onto_extends {S : Set L} (hS : IsCompact S)
    (f : C(S,Γ→unitInterval)) (hf : Surjective f) :
    ∃ g : C(L,Γ→unitInterval),Surjective g := by
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hS.isClosed
  refine ⟨g,fun y=>?_⟩
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x.val,congrArg (fun k : C(S,Γ→unitInterval)=>k x) hg⟩

theorem boolCantor_onto_countable_unitCube [Countable (Γ×ℕ)] [Nonempty Γ] :
    ∃ f : C((ℕ→Bool),(Γ→unitInterval)),Surjective f := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Γ×ℕ)
  let f : C((ℕ→Bool),(Γ×ℕ→Fin 2)) :=
    ⟨fun x j=>binaryBitEquiv.symm (x (e j)),continuous_pi (fun j=>
      (continuous_of_discreteTopology : Continuous binaryBitEquiv.symm).comp (continuous_apply (e j)))⟩
  have hf : Surjective f := by
    intro x
    let b (n : ℕ) : Bool := binaryBitEquiv (x (Function.invFun e n))
    exact ⟨b,funext (fun j=>by
      change binaryBitEquiv.symm (binaryBitEquiv (x (Function.invFun e (e j))))=x j
      rw [Function.leftInverse_invFun he j,binaryBitEquiv.symm_apply_apply])⟩
  exact ⟨(unitCubeBinaryExpansion Γ).comp f,(unitCubeBinaryExpansion_surjective Γ).comp hf⟩

theorem compact_countable_coin_sheet_onto_unit_cube [Nonempty Γ] [Countable (Γ×ℕ)]
    {A : Set ((Γ×ℕ→Fin 2)×L)} (hA : IsCompact A) (hAi : InjOn Prod.snd A)
    (hPos : 0<fairCoinCubeHaar (Γ×ℕ) (Prod.fst '' A)) :
    ∃ G : C(L,Γ→unitInterval),Surjective G := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let q : A→L := fun a=>a.val.2
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hqi : Injective q := fun x y h=>Subtype.ext (hAi x.prop y.prop h)
  let S := range q
  let e : A ≃ₜ S := (hq.isClosedEmbedding hqi).isEmbedding.toHomeomorph
  let F := Prod.fst '' A
  have hF : IsCompact F := hA.image continuous_fst
  let s : C(S,F) :=
    ⟨fun x=>⟨(e.symm x).val.1,mem_image_of_mem Prod.fst (e.symm x).prop⟩,
      (continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous)).subtype_mk _⟩
  have hs : Surjective s := by
    rintro ⟨u,hu⟩
    obtain ⟨x,hx,rfl⟩ := hu
    refine ⟨e ⟨x,hx⟩,Subtype.ext ?_⟩
    change (e.symm (e ⟨x,hx⟩)).val.1=x.1
    rw [e.symm_apply_apply]
  have hUnc : ¬F.Countable := positive_fair_coin_compact_uncountable hPos
  letI : PolishSpace (Γ×ℕ→Fin 2) := by
    letI : SecondCountableTopology (Γ×ℕ→Fin 2) := inferInstance
    letI : TopologicalSpace.IsCompletelyMetrizableSpace (Γ×ℕ→Fin 2) := inferInstance
    exact ⟨⟩
  obtain ⟨j,hj,hjc,hji⟩ := hF.isClosed.exists_nat_bool_injection_of_not_countable hUnc
  let j' (x : ℕ→Bool) : F := ⟨j x,hj (mem_range_self x)⟩
  have hj' : Continuous j' := hjc.subtype_mk _
  have hji' : Injective j' := fun _ _ h=>hji (congrArg (fun w : F=>w.val) h)
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF
  obtain ⟨b,hb⟩ := boolCantor_onto_countable_unitCube (Γ:=Γ)
  obtain ⟨G,hG⟩ := b.exists_extension (hj'.isClosedEmbedding hji')
  have hGs : Surjective G := by
    intro y
    obtain ⟨z,hz⟩ := hb y
    exact ⟨j' z,(congrArg (fun g : C((ℕ→Bool),(Γ→unitInterval))=>g z) hG).trans hz⟩
  exact unitCube_closed_subspace_onto_extends (isCompact_range hq) (G.comp s) (hGs.comp hs)

theorem compact_positive_coin_sheet_onto_unit_cube [Nonempty Γ]
    {A : Set ((Γ×ℕ→Fin 2)×L)} (hA : IsCompact A) (hAi : InjOn Prod.snd A)
    (hPos : 0<fairCoinCubeHaar (Γ×ℕ) (Prod.fst '' A)) :
    ∃ G : C(L,Γ→unitInterval),Surjective G := by
  classical
  by_cases h : Countable (Γ×ℕ)
  · letI := h
    exact compact_countable_coin_sheet_onto_unit_cube hA hAi hPos
  · letI : Uncountable (Γ×ℕ) := ⟨h⟩
    obtain ⟨S,hS,f,hf⟩ := compact_haar_sheet_surjects_onto_equinumerous_coin hA hAi hPos
    exact unitCube_closed_subspace_onto_extends hS ((unitCubeBinaryExpansion Γ).comp f)
      ((unitCubeBinaryExpansion_surjective Γ).comp hf)

#print axioms compact_positive_coin_sheet_onto_unit_cube
end UnitCubeImagesFromCoinSheets
section ActualUnitCubeBanachEmbedding
universe uΓ uL
variable {Γ : Type uΓ} {L : Type uL} [TopologicalSpace L] [CompactSpace L] [T2Space L]

@[expose] def UnitCubeBanachEmbeds (Γ : Type*) (L : Type*) [TopologicalSpace L] [CompactSpace L] : Prop :=
  ∃ T : C((Γ→unitInterval),ℝ) →L[ℝ] C(L,ℝ),∃ b : ℝ≥0,
    ∀ f,‖f‖≤(b:ℝ)*‖T f‖

/-- Convert the genuine Banach embedding to a genuine topological
surjection using the measured compact sheet, not a measurable selector. -/
theorem unit_cube_banach_embedding_implies_actual_surjection
    (h : UnitCubeBanachEmbeds Γ L) : ∃ g : C(L,Γ→unitInterval),Surjective g := by
  classical
  obtain ⟨T,b,hb⟩ := h
  have hT : Injective T := by
    intro f g hfg
    have H := hb (f-g)
    rw [map_sub,hfg,sub_self,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  have hL : Nonempty L := by
    by_contra H
    letI : IsEmpty L := not_nonempty_iff.mp H
    have h1 : T 1= T 0 := by ext x; exact isEmptyElim x
    have hneq := congrArg (fun f : C((Γ→unitInterval),ℝ)=>f (fun _=>0))
      (hT h1)
    exact one_ne_zero hneq
  by_cases hΓ : Nonempty Γ
  · letI := hΓ
    let I := Γ×ℕ
    let X := Γ→unitInterval
    letI : MeasurableSpace (I→Fin 2) := borel _
    letI : BorelSpace (I→Fin 2) := ⟨rfl⟩
    letI : MeasurableSpace X := borel _
    letI : BorelSpace X := ⟨rfl⟩
    let i : C((I→Fin 2),X) := coinCompactIntoUnitCube Γ
    let ν := fairCoinCubeHaar I
    let μ := ν.map i
    letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
      i.continuous.measurable.aemeasurable).mpr inferInstance
    letI : μ.InnerRegular := Measure.InnerRegular.map_of_continuous i.continuous
    letI : μ.Regular := inferInstance
    obtain ⟨A,hA,hP,hQ⟩ := compact_banach_embedding_has_positive_source_sheet T μ b hT hb
    let E : C(((I→Fin 2)×L),(X×L)) := ⟨fun z=>(i z.1,z.2),
      (i.continuous.comp continuous_fst).prodMk continuous_snd⟩
    let B := E ⁻¹' A
    have hB : IsCompact B := (hA.isClosed.preimage E.continuous).isCompact
    have hQi : InjOn Prod.snd B := by
      intro x hx y hy hxy
      have h := hQ hx hy hxy
      exact Prod.ext ((coinCompactIntoUnitCube_injective Γ) (congrArg Prod.fst h)) hxy
    have hF : Prod.fst '' B=i ⁻¹' (Prod.fst '' A) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨E w,hw,rfl⟩
      · rintro ⟨w,hw,he⟩
        have hh : (i z,w.2)=w := Prod.ext he.symm rfl
        exact ⟨(z,w.2),show (i z,w.2)∈A from hh.symm ▸ hw,rfl⟩
    have hPos : 0<ν (Prod.fst '' B) := by
      rw [hF,←Measure.map_apply i.continuous.measurable (hA.image continuous_fst).measurableSet]
      exact hP
    exact compact_positive_coin_sheet_onto_unit_cube hB hQi hPos
  · letI : IsEmpty Γ := not_nonempty_iff.mp hΓ
    let g : C(L,Γ→unitInterval) := ContinuousMap.const _ (fun j=>isEmptyElim j)
    exact ⟨g,fun y=>⟨Classical.choice hL,funext (fun j=>isEmptyElim j)⟩⟩

@[expose] def UnitCubeIsometricLatticeEmbeds (Γ : Type*) (L : Type*) [TopologicalSpace L] [CompactSpace L] : Prop :=
  ∃ E : C((Γ→unitInterval),ℝ) →L[ℝ] C(L,ℝ),
    Isometry E ∧ (∀ f g,E (f⊔g)=E f⊔E g) ∧ (∀ f g,E (f⊓g)=E f⊓E g)

def compactUnitCubeContinuousPullback (g : C(L,Γ→unitInterval)) :
    C((Γ→unitInterval),ℝ) →L[ℝ] C(L,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f=>f.comp g
      map_add' := by intro f h; ext x; rfl
      map_smul' := by intro r f; ext x; rfl }
    1 (fun f=>by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x=>f.norm_coe_le_norm (g x)))

theorem actual_unit_cube_surjection_isometric_lattice_embedding {g : C(L,Γ→unitInterval)}
    (hg : Surjective g) : UnitCubeIsometricLatticeEmbeds Γ L := by
  let E := compactUnitCubeContinuousPullback g
  have hNorm (f : C((Γ→unitInterval),ℝ)) : ‖E f‖=‖f‖ := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x=>f.norm_coe_le_norm (g x))
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
      intro x
      obtain ⟨y,rfl⟩ := hg x
      exact (E f).norm_coe_le_norm y
  refine ⟨E,AddMonoidHomClass.isometry_of_norm E hNorm,?_ ,?_⟩ <;>
    intro f h <;> ext x <;> rfl

theorem unit_cube_isometric_lattice_embedding_to_banach
    (h : UnitCubeIsometricLatticeEmbeds Γ L) : UnitCubeBanachEmbeds Γ L := by
  obtain ⟨E,hE,_,_⟩ := h
  refine ⟨E,1,fun f=>?_⟩
  have H := hE.dist_eq f 0
  rw [map_zero,dist_zero_right,dist_zero_right] at H
  simpa only [NNReal.coe_one,one_mul] using H.ge

/-- Corollary 11.9.7, all finite and infinite coordinate sets, including the
empty product: actual Banach embedding, actual continuous surjection, and
actual real isometric lattice embedding are equivalent. -/
theorem printed_aviles_problem_3_4 :
    (UnitCubeBanachEmbeds Γ L ↔ ∃ g : C(L,Γ→unitInterval),Surjective g) ∧
    (UnitCubeBanachEmbeds Γ L ↔ UnitCubeIsometricLatticeEmbeds Γ L) := by
  have h₁ : UnitCubeBanachEmbeds Γ L → ∃ g : C(L,(Γ→unitInterval)),Surjective g :=
    unit_cube_banach_embedding_implies_actual_surjection
  have h₂ : (∃ g : C(L,(Γ→unitInterval)),Surjective g) → UnitCubeIsometricLatticeEmbeds Γ L :=
    fun ⟨_,hg⟩=>actual_unit_cube_surjection_isometric_lattice_embedding hg
  have h₃ : UnitCubeIsometricLatticeEmbeds Γ L → UnitCubeBanachEmbeds Γ L :=
    unit_cube_isometric_lattice_embedding_to_banach
  exact ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₂ ∘ h₁,h₃⟩⟩

#print axioms unit_cube_banach_embedding_implies_actual_surjection
#print axioms actual_unit_cube_surjection_isometric_lattice_embedding
#print axioms printed_aviles_problem_3_4
end ActualUnitCubeBanachEmbedding
end
end InvariantsAndUniversality.MeasureGeometry
