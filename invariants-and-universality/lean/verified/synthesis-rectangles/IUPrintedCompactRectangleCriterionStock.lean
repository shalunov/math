import IUIndependentPairTests
import IUOrdinalConditionalSpine
import Mathlib.Topology.Sets.VietorisTopology

namespace InvariantsUniversality.Chapter4.CompactRectangles
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Chapter4.Interval
open scoped Classical Topology
noncomputable section
universe w

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Precisely the nonmeager Borel restriction condition in the local
criterion, with genuine compact subspaces and class reductions. -/
def CompactCarriersNonmeagerOf (good : Set X→Prop) : Prop :=
  ∀ A : Set X,MeasurableSet A → ¬IsMeagre A →
    ∃ K : Set X,IsCompact K ∧ K⊆A ∧ good K

/-- The exact compact rectangle property, with arbitrary Polish parameter
and a comeager set of parameters working for the entire compact carrier. -/
def CompactRectanglePropertyOf (good : Set X→Prop) : Prop :=
  ∀ (W : Type w) [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W] [Nonempty W]
    (V : Set X),IsOpen V → V.Nonempty →
    ∀ D : Set (W×V),MeasurableSet D → D∈residual (W×V) →
    ∃ K : Set X,IsCompact K ∧ K⊆V ∧ good K ∧
      ∀ᵇ z : W,∀ y : V,y.val∈K → (z,y)∈D

abbrev CompactCarriersNonmeager (E : Chapter1.Relation X) : Prop :=
  CompactCarriersNonmeagerOf (fun K=>Chapter1.Reduces E (Chapter1.restrictRel E K))

abbrev CompactRectangleProperty (E : Chapter1.Relation X) : Prop :=
  CompactRectanglePropertyOf.{w} (fun K=>Chapter1.Reduces E (Chapter1.restrictRel E K))

private theorem nonmeager_mem_residual {Z : Type*} [TopologicalSpace Z] [BaireSpace Z] [Nonempty Z]
    {A : Set Z} (rA : A∈residual Z) : ¬IsMeagre A := by
  intro hn
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (inter_mem rA hn)).nonempty
  exact hx.2 hx.1

omit [PolishSpace X] in
theorem nonmeager_borel_local_comeager (A : Set X) (mA : MeasurableSet A) (hA : ¬IsMeagre A) :
    ∃ V : Set X,IsOpen V ∧ V.Nonempty ∧ ((Subtype.val : V→X) ⁻¹' A)∈residual V := by
  obtain ⟨V,oV,hEq⟩ := mA.baireMeasurableSet.residualEq_isOpen
  have nV : V.Nonempty := by
    by_contra h
    have he : V=∅ := Set.not_nonempty_iff_eq_empty.mp h
    subst V
    exact hA (by
      change Aᶜ ∈ residual X
      change ∀ᵇ x : X,x∈Aᶜ
      exact (eventuallyEqSet_iff.mp hEq).mono fun _ hx ha=>hx.mp ha)
  refine ⟨V,oV,nV,?_⟩
  have hE := (tendsto_residual_of_isOpenMap continuous_subtype_val
    oV.isOpenMap_subtype_val).eventually (eventuallyEqSet_iff.mp hEq)
  exact hE.mono fun p hp=>hp.mpr p.property

/-- The set of all parameters whose section contains one fixed compact
set is open; no witness in the compact set is chosen pointwise. -/
theorem isOpen_containsCompact_section {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
    {D : Set (W×V)} (hD : IsOpen D) {K : Set V} (hK : IsCompact K) :
    IsOpen {z : W | ∀ y∈K,(z,y)∈D} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  have hsub : {z} ×ˢ K ⊆ D := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t∈{z} at ht
    rcases mem_singleton_iff.mp ht with rfl
    exact hz y hy
  obtain ⟨U,V,oU,_,hU,hV,hP⟩ := generalized_tube_lemma isCompact_singleton hK hD hsub
  exact ⟨U,fun x hx y hy=>hP ⟨hx,hV hy⟩,oU,hU (mem_singleton z)⟩

theorem compactRectanglePropertyOf_iff_nonmeager (good : Set X→Prop) :
    CompactRectanglePropertyOf.{w} good ↔ CompactCarriersNonmeagerOf good := by
  constructor
  · intro h A mA nA
    obtain ⟨V,oV,vV,hAV⟩ := nonmeager_borel_local_comeager A mA nA
    let D : Set (ULift.{w} Unit×V) := {p | p.2.val∈A}
    have mD : MeasurableSet D := (measurable_subtype_coe.comp measurable_snd) mA
    have rD : D∈residual (ULift.{w} Unit×V) :=
      tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd hAV
    obtain ⟨K,cK,kV,hRed,hSec⟩ := h (ULift.{w} Unit) V oV vV D mD rD
    obtain ⟨z,hz⟩ := (dense_of_mem_residual hSec).nonempty
    exact ⟨K,cK,fun y hy=>hz ⟨y,kV hy⟩ hy,hRed⟩
  · intro h W _ _ _ _ _ V oV vV D _ rD
    let _ : PolishSpace V := oV.polishSpace
    let _ : Nonempty V := vV.to_subtype
    obtain ⟨S,oS,dS,cS,hS⟩ := mem_residual_iff.mp rD
    let _ : Countable S := cS.to_subtype
    have rG : {z : W | ∀ U : S,Dense {y : V | (z,y)∈(U.val : Set (W×V))}} ∈ residual W :=
      eventually_countable_forall.mpr fun U =>
        (eventually_denseOpen_sections (oS U.val U.property) (dS U.val U.property)).mono
          (fun _ hx=>hx.2)
    obtain ⟨Z,hZ,cZ,dZ⟩ := (dense_of_mem_residual rG).exists_countable_dense_subset
    let _ : Countable Z := cZ.to_subtype
    let M : Set V := {y | ∀ z : Z,∀ U : S,(z.val,y)∈(U.val : Set (W×V))}
    have oSec (z : Z) (U : S) : IsOpen {y : V | (z.val,y)∈(U.val : Set (W×V))} :=
      (oS U.val U.property).preimage (continuous_const.prodMk continuous_id)
    have rM : M∈residual V := eventually_countable_forall.mpr fun z : Z =>
      eventually_countable_forall.mpr fun U : S => residual_of_dense_open (oSec z U) (hZ z.property U)
    have mM : MeasurableSet M := by
      have he : M = ⋂ z : Z,⋂ U : S,{y : V | (z.val,y)∈(U.val : Set (W×V))} := by
        ext y
        simp [M]
      rw [he]
      exact MeasurableSet.iInter fun z : Z=>MeasurableSet.iInter fun U : S=>(oSec z U).measurableSet
    let A : Set X := Subtype.val '' M
    have mA : MeasurableSet A := (MeasurableEmbedding.subtype_coe oV.measurableSet).measurableSet_image' mM
    have nA : ¬IsMeagre A := by
      intro hn
      have hp := hn.preimage_of_isOpenMap continuous_subtype_val oV.isOpenMap_subtype_val
      exact nonmeager_mem_residual rM (by simpa only [A,Subtype.val_injective.preimage_image] using hp)
    obtain ⟨K,cK,kA,hRed⟩ := h A mA nA
    have kV : K⊆V := kA.trans (Subtype.coe_image_subset _ _)
    let j : K→V := Set.inclusion kV
    let K' : Set V := range j
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp cK
    have cK' : IsCompact K' :=
      isCompact_range (f:=j) (continuous_subtype_val.subtype_mk (fun x=>kV x.property))
    have kChar (y : V) : y∈K' ↔ y.val∈K := by
      constructor
      · rintro ⟨x,rfl⟩
        exact x.property
      · intro hy
        exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
    have hK (z : Z) (U : S) (y : V) (hy : y∈K') : (z.val,y)∈U.val := by
      obtain ⟨y',hy',eq⟩ := kA ((kChar y).mp hy)
      exact (Subtype.ext eq : y'=y) ▸ hy' z U
    let C (U : S) : Set W := {z | ∀ y∈K',(z,y)∈U.val}
    have hC (U : S) : C U∈residual W :=
      residual_of_dense_open (isOpen_containsCompact_section (oS U.val U.property) cK')
        (dZ.mono fun z hz y hy=>hK ⟨z,hz⟩ U y hy)
    refine ⟨K,cK,kV,hRed,?_⟩
    have hAll : ∀ᵇ z : W, ∀ U : S,z∈C U := eventually_countable_forall.mpr hC
    refine hAll.mono fun z hz y hy=>hS (mem_sInter.mpr fun U hU=>hz ⟨U,hU⟩ y ((kChar y).mpr hy))

theorem compactRectangleProperty_iff_nonmeager (E : Chapter1.Relation X) :
    CompactRectangleProperty.{w} E ↔ CompactCarriersNonmeager E :=
  compactRectanglePropertyOf_iff_nonmeager _

/-- Printed Proposition 4.6.7. The analytic family is in the actual
Vietoris space of nonempty compact subsets, not an assumed selector on
parameters. The categorical proof only needs its stated cofinality. -/
theorem printed_analytic_families_compact_4_6_7 (E : Chapter1.Relation X)
    (h : ∀ (V : Set X),IsOpen V → V.Nonempty →
      ∃ A : Set (NonemptyCompacts X),AnalyticSet A ∧
        (∀ K∈A,(K : Set X)⊆V ∧ Chapter1.Reduces E (Chapter1.restrictRel E (K : Set X))) ∧
        ∀ B : Set V,MeasurableSet B → B∈residual V →
          ∃ K∈A,(K : Set X)⊆Subtype.val '' B) :
    CompactRectangleProperty.{w} E := by
  apply (compactRectangleProperty_iff_nonmeager E).mpr
  intro B mB nB
  obtain ⟨V,oV,vV,hV⟩ := nonmeager_borel_local_comeager B mB nB
  obtain ⟨A,_,hA,hMeet⟩ := h V oV vV
  obtain ⟨K,hK,hKB⟩ := hMeet ((Subtype.val : V→X) ⁻¹' B) (measurable_subtype_coe mB) hV
  exact ⟨K,K.isCompact,hKB.trans (image_preimage_subset _ _),(hA K hK).2⟩

#print axioms compactRectanglePropertyOf_iff_nonmeager
#print axioms compactRectangleProperty_iff_nonmeager
#print axioms printed_analytic_families_compact_4_6_7
end
end InvariantsUniversality.Chapter4.CompactRectangles
