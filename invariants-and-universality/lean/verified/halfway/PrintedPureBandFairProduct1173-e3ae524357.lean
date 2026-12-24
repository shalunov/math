import MeasureSigmaJoin
import Mathlib.Probability.ProductMeasure

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section CompactFullBorel
variable {X : Type*} [TopologicalSpace X]

/-- The concrete algebra of all actual clopen subsets. -/
def rawPureClopenAlgebra (X : Type*) [TopologicalSpace X] : ConcreteSetAlgebra X where
  events := {C | IsClopen C}
  empty_mem := isClopen_empty
  compl_mem := fun _ h=>h.compl
  union_mem := fun _ _ h₁ h₂=>h₁.union h₂

private theorem rawPureClopenPoint_continuous :
    Continuous (rawStoneEval (rawPureClopenAlgebra X)) := by
  refine continuous_pi (fun c=>?_ )
  classical
  change Continuous (fun x => if x ∈ c.1 then true else false)
  exact (continuous_boolIndicator_iff_isClopen c.1).mpr c.2

variable [T2Space X] [CompactSpace X]

/-- The clopen Stone space of a compact Hausdorff space with a clopen
basis is the original full topological space, not a smaller readout. -/
noncomputable def rawPureClopenStoneHomeo
    (hB : IsTopologicalBasis {C : Set X | IsClopen C}) :
    X ≃ₜ RawStoneSpace (rawPureClopenAlgebra X) := by
  let A := rawPureClopenAlgebra X
  have hcont : Continuous (rawStonePoint A) :=
    rawPureClopenPoint_continuous.subtype_mk _
  have hinj : Injective (rawStonePoint A) := by
    intro x y hxy
    by_contra hne
    have hy₀ : x ∈ ({y} : Set X)ᶜ := by simpa only [mem_compl_iff,mem_singleton_iff] using hne
    obtain ⟨C,hC,hxC,hCy⟩ := hB.exists_subset_of_mem_open hy₀ isClosed_singleton.isOpen_compl
    let u : A.Event := ⟨C,hC⟩
    have hx' : rawStonePoint A x ∈ rawStoneHat A u := (rawStoneHat_at_point A u x).mpr hxC
    have hy' : y ∈ C := (rawStoneHat_at_point A u y).mp (hxy ▸ hx')
    exact (hCy hy') (Set.mem_singleton y)
  have hsurj : Surjective (rawStonePoint A) := by
    intro z
    have hz : z.1 ∈ closure (range (rawStoneEval A)) := z.2
    have hc : IsClosed (range (rawStoneEval A)) := (isCompact_range rawPureClopenPoint_continuous).isClosed
    have hz' : z.1 ∈ range (rawStoneEval A) := by simpa only [hc.closure_eq] using hz
    obtain ⟨x,hx⟩ := hz'
    exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (rawStonePoint A) ⟨hinj,hsurj⟩) hcont

theorem rawPureClopenStoneHomeo_apply (hB : IsTopologicalBasis {C : Set X | IsClopen C}) (x : X) :
    rawPureClopenStoneHomeo hB x = rawStonePoint (rawPureClopenAlgebra X) x := rfl

structure RawPureMeasureOn (X : Type*) where
  sigma : MeasurableSpace X
  law : @Measure X sigma
  finite : @IsFiniteMeasure X sigma law

variable [MeasurableSpace X] [BorelSpace X]
local instance rawPureClopenStoneBorel : MeasurableSpace (RawStoneSpace (rawPureClopenAlgebra X)) := borel _
local instance rawPureClopenStoneBorelSpace : BorelSpace (RawStoneSpace (rawPureClopenAlgebra X)) := ⟨rfl⟩

/-- A finite measure on a smaller sigma-field containing every clopen
has a regular full-Borel Radon realization of its clopen readings.
The smaller sigma-field need not already be the entire Borel field. -/
theorem exists_rawPureRegularRadonize_clopenReadings
    (hB : IsTopologicalBasis {C : Set X | IsClopen C})
    (ρ : RawPureMeasureOn X)
    (hMeas : ∀ C : Set X,IsClopen C → RawMS ρ.sigma C) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧ ∀ C : Set X,IsClopen C → ν C = ρ.law C := by
  let : @IsFiniteMeasure X ρ.sigma ρ.law := ρ.finite
  let A := rawPureClopenAlgebra X
  let d : FinitePositiveEventCharge A := {
    value := fun C=>ρ.law C.1
    empty := measure_empty
    finite_univ := measure_ne_top _ _
    add_disjoint := fun C D hdisj =>
      @measure_union X ρ.sigma ρ.law C.1 D.1 hdisj (hMeas D.1 D.2) }
  let h := rawPureClopenStoneHomeo hB
  let eta := (rawChargeRadon d).1.val
  let : eta.Regular := (rawChargeRadon d).2
  let ν := eta.map h.symm
  let : ν.InnerRegular := Measure.InnerRegular.map_of_continuous h.symm.continuous
  refine ⟨ν,inferInstance,regular_of_finite_innerRegular ν,fun C hC=>?_⟩
  let u : A.Event := ⟨C,hC⟩
  have he : h.symm ⁻¹' C = rawStoneHat A u := by
    ext z
    have e : rawStonePoint A (h.symm z) = z := h.apply_symm_apply z
    have w := rawStoneHat_at_point A u (h.symm z)
    rw [e] at w
    exact w.symm
  change Measure.map h.symm eta C = ρ.law C
  rw [Measure.map_apply h.symm.continuous.measurable hC.isClosed.measurableSet,he]
  exact rawChargeRadon_hat d u

#print axioms exists_rawPureRegularRadonize_clopenReadings

end CompactFullBorel
section CompactCoinProduct
variable {Y I : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y]

/-- The ordinary cylinder sigma-field on the cube; it is not silently
identified with the full Borel sigma-field of the cube topology. -/
def RawPureFiniteCylinders (I : Type*) : Set (Set (I → Bool)) :=
  {S | ∃ (W : I → Set Bool) (F : Finset I), S = (F : Set I).pi W}

theorem rawPureFiniteCylinders_basis (I : Type*) :
    IsTopologicalBasis (RawPureFiniteCylinders I) := by
  have B : IsTopologicalBasis (univ : Set (Set Bool)) := by
    have h : {s : Set Bool | IsOpen s} = univ := eq_univ_of_forall fun s=>isOpen_discrete s
    exact h ▸ isTopologicalBasis_opens
  simpa only [RawPureFiniteCylinders,mem_univ,implies_true,true_and] using
    (isTopologicalBasis_pi (X := fun _ : I=>Bool) (T := fun _=>univ) (fun _=>B))

theorem rawPureFiniteCylinder_clopen (F : Finset I) (W : I → Set Bool) :
    IsClopen ((F : Set I).pi W) := by
  rw [Set.pi_def]
  exact isClopen_biInter_finset (s := F) (fun i _ =>
    (isClopen_discrete (W i)).preimage (continuous_apply i))

/-- This is the literal tensor product of the base measurable space
and the coordinate-generated measurable space of the coin bank. -/
abbrev rawPureProductSigma (Y I : Type*) [MeasurableSpace Y] : MeasurableSpace (Y × (I → Bool)) :=
  MeasurableSpace.prod inferInstance inferInstance

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem rawPureCompactCoinProduct_clopen_basis
    (hB : IsTopologicalBasis {C : Set Y | IsClopen C}) :
    IsTopologicalBasis {C : Set (Y × (I → Bool)) | IsClopen C} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen) ?_
  intro x U hx hU
  obtain ⟨_,⟨A,hA,Z,⟨W,F,rfl⟩,rfl⟩,hx',hSub⟩ :=
    (hB.prod (rawPureFiniteCylinders_basis I)).exists_subset_of_mem_open hx hU
  exact ⟨_,hA.prod (rawPureFiniteCylinder_clopen F W),hx',hSub⟩

omit [T2Space Y] in
theorem rawPureCompactCoinProduct_clopen_small_measurable
    (hB : IsTopologicalBasis {C : Set Y | IsClopen C})
    (C : Set (Y × (I → Bool))) (hC : IsClopen C) : RawMS (rawPureProductSigma Y I) C := by
  classical
  let p := hB.prod (rawPureFiniteCylinders_basis I)
  let V := image2 (· ×ˢ ·) {A : Set Y | IsClopen A} (RawPureFiniteCylinders I)
  have hh (x : C) : ∃ W ∈ V, x.1 ∈ W ∧ W ⊆ C :=
    p.exists_subset_of_mem_open x.2 hC.isOpen
  choose W hW hxW hSub using hh
  obtain ⟨G,hG⟩ := hC.isClosed.isCompact.elim_finite_subcover W
    (fun x=>p.isOpen (hW x))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩)
  have hEq : C = ⋃ i ∈ G, W i := le_antisymm hG (iUnion₂_subset fun i _=>hSub i)
  have hm (i : C) : RawMS (rawPureProductSigma Y I) (W i) := by
    obtain ⟨A,hA,Z,⟨T,F,rfl⟩,hZ⟩ := hW i
    rw [←hZ]
    exact hA.isClosed.measurableSet.prod
      (MeasurableSet.pi F.countable_toSet (fun _ _=>trivial))
  rw [hEq]
  exact @MeasurableSet.biUnion _ _ (rawPureProductSigma Y I) _ _ G.countable_toSet (fun i _=>hm i)

def rawPureFairBit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance rawPureFairBit_probability : IsProbabilityMeasure rawPureFairBit := by
  constructor
  simp [rawPureFairBit,Measure.add_apply,Measure.smul_apply]
  exact ENNReal.inv_two_add_inv_two

theorem rawPureFairBit_singleton (b : Bool) : rawPureFairBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [rawPureFairBit,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply']

noncomputable def rawPureFairCoinLaw (I : Type*) : Measure (I → Bool) :=
  Measure.infinitePi (fun _ : I=>rawPureFairBit)

instance rawPureFairCoinLaw_probability (I : Type*) : IsProbabilityMeasure (rawPureFairCoinLaw I) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : I=>rawPureFairBit)))

theorem rawPureFairCoinLaw_cylinder (F : Finset I) (b : I → Bool) :
    rawPureFairCoinLaw I ((F : Set I).pi (fun i=>{b i})) = ((2:ℝ≥0∞)⁻¹)^F.card := by
  rw [rawPureFairCoinLaw,Measure.infinitePi_pi (fun _ : I=>rawPureFairBit) (fun _ _=>trivial)]
  simp only [rawPureFairBit_singleton,Finset.prod_const]

noncomputable def rawPureFairProduct (β : Measure Y) [IsFiniteMeasure β] (I : Type*) :
    RawPureMeasureOn (Y × (I → Bool)) :=
  ⟨rawPureProductSigma Y I, β.prod (rawPureFairCoinLaw I),
    Measure.prod.instIsFiniteMeasure β (rawPureFairCoinLaw I)⟩

/-- A genuine Radon law on the full, possibly nonmetrizable product.
All clopen readings agree with the actual probability tensor product. -/
theorem exists_rawPureCompactFairProduct (hB : IsTopologicalBasis {C : Set Y | IsClopen C})
    (β : Measure Y) [IsFiniteMeasure β] :
    let _ : MeasurableSpace (Y × (I → Bool)) := borel _
    ∃ ν : Measure (Y × (I → Bool)),
      IsFiniteMeasure ν ∧ ν.Regular ∧ ∀ C : Set (Y × (I → Bool)), IsClopen C →
        ν C = (rawPureFairProduct β I).law C := by
  let : MeasurableSpace (Y × (I → Bool)) := borel _
  let : BorelSpace (Y × (I → Bool)) := ⟨rfl⟩
  exact exists_rawPureRegularRadonize_clopenReadings (rawPureCompactCoinProduct_clopen_basis (I:=I) hB)
    (rawPureFairProduct β I) (rawPureCompactCoinProduct_clopen_small_measurable hB)

#print axioms rawPureFairCoinLaw_cylinder
#print axioms exists_rawPureCompactFairProduct

/-- Rectangular tests can include every Borel base event even though
only clopen comparisons were used to build the full-Borel Radon law. -/
theorem rawPureCompactFairProduct_base_cylinder (hB : IsTopologicalBasis {C : Set Y | IsClopen C})
    (β : Measure Y) [IsFiniteMeasure β] [β.Regular]
    (C : Set Y) (hC : MeasurableSet C) (F : Finset I) (W : I → Set Bool) :
    let _ : MeasurableSpace (Y × (I → Bool)) := borel _
    ∀ (ν : Measure (Y × (I → Bool))) [IsFiniteMeasure ν] [ν.Regular],
      (∀ D : Set (Y × (I → Bool)), IsClopen D → ν D = (rawPureFairProduct β I).law D) →
      ν (C ×ˢ (F : Set I).pi W) = β C * rawPureFairCoinLaw I ((F : Set I).pi W) := by
  let : MeasurableSpace (Y × (I → Bool)) := borel _
  let : BorelSpace (Y × (I → Bool)) := ⟨rfl⟩
  intro _ ν hfin hreg hEq
  let K := (F : Set I).pi W
  let T := (univ : Set Y) ×ˢ K
  let w := rawPureFairCoinLaw I K
  let ρ := ν.restrict T
  let : ρ.Regular := regular_of_le_finite_regular (σ:=ρ) Measure.restrict_le_self
  let θ := ρ.map Prod.fst
  let : θ.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_fst
  let : θ.Regular := regular_of_finite_innerRegular θ
  let η := w • β
  have hw : w ≠ ∞ := measure_ne_top _ _
  let : IsFiniteMeasure η := ⟨by rw [show η univ = w * β univ from rfl]; exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hw (measure_ne_top β univ))⟩
  let : η.Regular := Measure.Regular.smul hw
  have hread (D : Set Y) (hD : MeasurableSet D) : θ D = ν (D ×ˢ K) := by
    rw [show θ D = Measure.map Prod.fst ρ D from rfl,Measure.map_apply continuous_fst.measurable hD,
      show ρ (Prod.fst ⁻¹' D) = ν.restrict T (Prod.fst ⁻¹' D) from rfl,
      Measure.restrict_apply (continuous_fst.measurable hD)]
    exact congrArg ν (by ext q; simp [T,Set.mem_prod])
  have hη : θ = η := by
    apply finiteRegular_eq_of_clopen_basis θ η hB
    intro D hD
    rw [hread D hD.isClosed.measurableSet,hEq _ (hD.prod (rawPureFiniteCylinder_clopen F W))]
    change (β.prod (rawPureFairCoinLaw I)) (D ×ˢ K) = w * β D
    rw [Measure.prod_prod,mul_comm]
  have he : ν (C ×ˢ K) = w * β C := (hread C hC).symm.trans
    (congrArg (fun τ : Measure Y=>τ C) hη)
  exact he.trans (mul_comm ..)

#print axioms rawPureCompactFairProduct_base_cylinder

omit [T2Space Y] [CompactSpace Y] in
theorem rawPureProductSigma_le_borel (Y I : Type*) [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    rawPureProductSigma Y I ≤ borel (Y × (I → Bool)) := by
  let : MeasurableSpace (Y × (I → Bool)) := borel _
  let : BorelSpace (Y × (I → Bool)) := ⟨rfl⟩
  have hs : Measurable (Prod.snd : Y × (I → Bool) → I → Bool) := measurable_pi_iff.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).measurable
  have h : @Measurable _ _ (borel (Y × (I → Bool))) (rawPureProductSigma Y I) id :=
    (continuous_fst.measurable).prodMk hs
  exact fun D hD=>h hD

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y] in
/-- Finite cylinder rectangles with all original base events
determine the actual tensor law on the smaller sigma-field. -/
theorem rawPureProduct_determine (β : Measure Y) [IsFiniteMeasure β]
    (θ : @Measure (Y × (I → Bool)) (rawPureProductSigma Y I))
    [@IsFiniteMeasure _ (rawPureProductSigma Y I) θ]
    (h : ∀ C : Set Y, MeasurableSet C → ∀ (F : Finset I) (W : I → Set Bool),
      θ (C ×ˢ (F : Set I).pi W) = β C * rawPureFairCoinLaw I ((F : Set I).pi W)) :
    θ = (rawPureFairProduct β I).law := by
  apply Measure.ext_prod
  intro C D hC hD
  let ρ := (θ.restrict (C ×ˢ (univ : Set (I → Bool)))).map Prod.snd
  let η := β C • rawPureFairCoinLaw I
  have he (E : Set (I → Bool)) (hE : MeasurableSet E) : ρ E = θ (C ×ˢ E) := by
    change Measure.map Prod.snd _ E = _
    rw [Measure.map_apply measurable_snd hE,Measure.restrict_apply (measurable_snd hE)]
    exact congrArg θ (by ext p; simp [Set.mem_prod, and_comm])
  have hc (F : Finset I) (W : I → Set Bool) : ρ ((F : Set I).pi W) = η ((F : Set I).pi W) :=
    (he _ (MeasurableSet.pi F.countable_toSet (fun _ _=>trivial))).trans (h C hC F W)
  let fam : I → Set (Set Bool) := fun _=>{s | MeasurableSet s}
  have hEq : ρ = η := by
    refine ext_of_generate_finite (squareCylinders fam) generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _=>by
        intro A hA B hB _
        exact (show MeasurableSet A from hA).inter (show MeasurableSet B from hB))
        (fun _=>show MeasurableSet (univ : Set Bool) from MeasurableSet.univ)) ?_ ?_
    · rintro S ⟨F,W,_,rfl⟩
      exact hc F W
    · have hEmpty : ((∅ : Finset I) : Set I).pi (fun _=>(univ : Set Bool)) = univ := by ext v; simp
      simpa only [hEmpty] using hc (∅ : Finset I) (fun _=>univ)
  calc
    θ (C ×ˢ D) = ρ D := (he D hD).symm
    _ = η D := congrArg (fun τ : Measure (I→Bool)=>τ D) hEq
    _ = (rawPureFairProduct β I).law (C ×ˢ D) := (Measure.prod_prod (μ:=β) C D).symm

theorem rawPureCompactFairProduct_trim (hB : IsTopologicalBasis {C : Set Y | IsClopen C})
    (β : Measure Y) [IsFiniteMeasure β] [β.Regular] :
    let _ : MeasurableSpace (Y × (I → Bool)) := borel _
    ∀ (ν : Measure (Y × (I → Bool))) [IsFiniteMeasure ν] [ν.Regular],
      (∀ D : Set (Y × (I → Bool)), IsClopen D → ν D = (rawPureFairProduct β I).law D) →
      ν.trim (rawPureProductSigma_le_borel Y I) = (rawPureFairProduct β I).law := by
  intro _ ν _ _ hν
  apply rawPureProduct_determine (β:=β)
  intro C hC F W
  have hm := hC.prod (MeasurableSet.pi (t:=W) F.countable_toSet (fun _ _=>trivial))
  rw [trim_measurableSet_eq (rawPureProductSigma_le_borel Y I) hm]
  exact rawPureCompactFairProduct_base_cylinder hB β C hC F W ν hν

#print axioms rawPureCompactFairProduct_trim

end CompactCoinProduct

section CompleteSmallField
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable [large : MeasurableSpace X] [hBorel : BorelSpace X]

omit [T2Space X] in
/-- On a compact-basis Radon space the smaller sigma-field containing
all clopens already represents every Borel event modulo this actual
law. This is not countable generation of the full Borel sigma-field. -/
theorem rawPureCompleteClopenTrace (ν : @Measure X large)
    [@IsFiniteMeasure X large ν] [ν.Regular]
    (hB : IsTopologicalBasis {C : Set X | IsClopen C})
    (small : MeasurableSpace X) (hSmall : ∀ C : Set X, IsClopen C → RawMS small C)
    (E : Set X) (hE : RawMS large E) :
    ∃ D : Set X, RawMS small D ∧ E =ᵐ[ν] D := by
  classical
  let : MeasurableSpace X := large
  have openTrace (U : Set X) (hU : IsOpen U) :
      ∃ D : Set X, RawMS small D ∧ U =ᵐ[ν] D := by
    let values : Set ℝ≥0∞ := {t | ∃ K : Set X, K ⊆ U ∧ IsCompact K ∧ t = ν K}
    have hne : values.Nonempty := ⟨0,∅,empty_subset U,isCompact_empty,measure_empty.symm⟩
    have hb : BddAbove values := ⟨ν U,by
      rintro t ⟨K,hKU,_,rfl⟩
      exact measure_mono hKU⟩
    have hs : sSup values = ν U := by
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨K,hKU,_,rfl⟩
        exact measure_mono hKU
      · rw [hU.measure_eq_iSup_isCompact ν]
        exact iSup_le fun K=>iSup_le fun hKU=>iSup_le fun hK=>le_sSup ⟨K,hKU,hK,rfl⟩
    obtain ⟨f,_,hf,hfm⟩ := exists_seq_tendsto_sSup hne hb
    choose K hKU hK hfK using hfm
    choose C hKC hCU using fun j=>compact_has_clopen_neighborhood (hK j) hU (hKU j) hB
    let D := ⋃ j : ℕ, (C j : Set X)
    have hD : RawMS small D := @MeasurableSet.iUnion X ℕ small _ _
      (fun j=>hSmall _ (C j).isClopen)
    have hDb : RawMS large D := @MeasurableSet.iUnion X ℕ large _ _
      (fun j=>(C j).isClopen.isClosed.measurableSet)
    have hSub : D ⊆ U := iUnion_subset hCU
    have hMass : ν U ≤ ν D := by
      rw [←hs]
      exact le_of_tendsto' hf (fun j=>
        (hfK j).trans_le (measure_mono ((hKC j).trans (subset_iUnion (fun j=>(C j : Set X)) j))))
    exact ⟨D,hD,(ae_eq_of_subset_of_measure_ge hSub hMass hDb.nullMeasurableSet
      (measure_ne_top ν _)).symm⟩
  let T : MeasurableSpace X :=
    { MeasurableSet' := fun U=>∃ D : Set X, RawMS small D ∧ U =ᵐ[ν] D
      measurableSet_empty := ⟨∅,@MeasurableSet.empty X small,Filter.EventuallyEq.rfl⟩
      measurableSet_compl := fun _ ⟨D,hm,he⟩ =>
        ⟨Dᶜ,hm.compl,he.mono (fun _ h=>congrArg Not h)⟩
      measurableSet_iUnion := by
        intro U hU
        choose D hm he using hU
        refine ⟨⋃ i,D i,@MeasurableSet.iUnion X ℕ small _ _ hm,?_⟩
        filter_upwards [ae_all_iff.mpr he] with x hx
        exact propext (by
          simp only [Set.mem_iUnion]
          exact exists_congr fun i=>Iff.of_eq (hx i)) }
  have hT : large ≤ T := by
    rw [show large = borel X from hBorel.measurable_eq]
    exact MeasurableSpace.generateFrom_le (fun U hU=>openTrace U hU)
  exact hT E hE

#print axioms rawPureCompleteClopenTrace

end CompleteSmallField

section FullFairPayload
variable {Y I : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y]

/-- The full-Borel Radon product preserves the ordinary product law
and has exactly its completed event information. The index type and the
clopen-basis compact base are both allowed to be nonmetrizable. -/
theorem exists_rawPureCompactFairProduct_full (hB : IsTopologicalBasis {C : Set Y | IsClopen C})
    (β : Measure Y) [IsFiniteMeasure β] [β.Regular] :
    let _ : MeasurableSpace (Y × (I → Bool)) := borel _
    ∃ ν : Measure (Y × (I → Bool)), IsFiniteMeasure ν ∧ ν.Regular ∧
      ν.trim (rawPureProductSigma_le_borel Y I) = (rawPureFairProduct β I).law ∧
      ∀ E : Set (Y × (I → Bool)), MeasurableSet E →
        ∃ D : Set (Y × (I → Bool)), RawMS (rawPureProductSigma Y I) D ∧ E =ᵐ[ν] D := by
  let : MeasurableSpace (Y × (I → Bool)) := borel _
  let : BorelSpace (Y × (I → Bool)) := ⟨rfl⟩
  obtain ⟨ν,hν,hReg,hEq⟩ := exists_rawPureCompactFairProduct (I:=I) hB β
  refine ⟨ν,hν,hReg, rawPureCompactFairProduct_trim hB β ν hEq,fun E hE=>?_⟩
  exact rawPureCompleteClopenTrace ν (rawPureCompactCoinProduct_clopen_basis hB)
    (rawPureProductSigma Y I) (rawPureCompactCoinProduct_clopen_small_measurable hB) E hE

#print axioms exists_rawPureCompactFairProduct_full
end FullFairPayload


end
end InvariantsAndUniversality.MeasureGeometry
