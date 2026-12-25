import IU941Compact
import IUMarkedPositiveIdealTypesStock
import Mathlib.Basic.Denumerable

/-! The two product assertions in 9.4.1(i), Source/marked-roster.tex, line 49. -/
namespace InvariantsUniversality.MarkedFreeze.Compact941

open Set Function Filter TopologicalSpace MeasureTheory
open MarkedRoster (Base Row sameBase)
open CompactRectangles
open scoped Topology

noncomputable section
universe u v

local instance : PolishSpace Row := polishRoster
local instance : SecondCountableTopology Row := secondCountableRow

section Blocks
variable {K : Type u} [Countable K] [Nonempty K]

/-- An ideal member is small in each disjoint block, using the ideal for that block. -/
def joined (J : K → BorelNatIdeal) (e : K × ℕ ≃ ℕ) : BorelNatIdeal where
  small S := ∀ i, (J i).small ((fun n => e (i,n)) ⁻¹' S)
  finite S hS i := (J i).finite _ (hS.preimage
    (show Injective (fun n => e (i,n)) from fun _ _ h => (Prod.mk.inj (e.injective h)).2).injOn)
  mono _ _ h hS i := (J i).mono _ _ (preimage_mono h) (hS i)
  union _ _ hA hB i := (J i).union _ _ (hA i) (hB i)
  proper h := (J (Classical.arbitrary K)).proper (h (Classical.arbitrary K))
  borel := by
    let cut (i : K) (x : JPCube.Cantor) : JPCube.Cantor := fun n => x (e (i,n))
    have hm (i) : Measurable (cut i) := measurable_pi_iff.mpr fun n => measurable_pi_apply _
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (J i).borel.preimage (hm i)

def family (J : K → BorelNatIdeal) (x y : K → Base) : Prop :=
  ∀ i, IdealHead (J i) (x i) (y i)

/-- The roster spaces themselves are homeomorphic by unflattening. -/
def unflatten (e : K × ℕ ≃ ℕ) : Base ≃ₜ (K → Base) where
  toFun := readBlocks e
  invFun := writeBlocks e
  left_inv a := by
    funext n
    simp [readBlocks,writeBlocks]
  right_inv := read_writeBlocks e
  continuous_toFun := continuous_pi fun i => continuous_pi fun n => continuous_apply (e (i,n))
  continuous_invFun := continuous_pi fun n =>
    (continuous_apply (e.symm n).2).comp (continuous_apply (e.symm n).1)

theorem unflatten_iff (J : K → BorelNatIdeal) (e : K × ℕ ≃ ℕ) (a b : Base) :
    IdealHead (joined J e) a b ↔ family J (unflatten e a) (unflatten e b) := by
  constructor
  · exact fun h i => ⟨fun n => h.1 (e (i,n)),h.2 i⟩
  · intro h
    refine ⟨fun n => ?_,fun i => (h i).2⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective n
    exact (h i).1 j

end Blocks

/-- The single arbitrary spectrum factor serves as the parameter space in
the compact rectangle argument, restricted to the open patch where the test
is comeager. The argument uses only its retention property. -/
theorem extra_factor {Z : Type v} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (E : Z → Z → Prop) (hE : Retains E)
    (I : BorelNatIdeal) :
    Retains (fun x y : Z × Base => E x.1 y.1 ∧ IdealHead I x.2 y.2) := by
  intro A hA hn
  obtain ⟨U,hU,hAU⟩ := hA.residualEq_isOpen
  have hnU : U.Nonempty := by
    by_contra h
    apply hn
    exact (eventuallyEqSet_iff.mp hAU).mono fun x hx ha => h ⟨x,hx.mp ha⟩
  obtain ⟨⟨z,y⟩,hzy⟩ := hnU
  obtain ⟨W,V,hW,hV,hz,hy,hbox⟩ := isOpen_prod_iff.mp hU z y hzy
  let : PolishSpace W := hW.polishSpace
  let : PolishSpace V := hV.polishSpace
  let : Nonempty W := ⟨⟨z,hz⟩⟩
  let p : W × V → Z × Base := Prod.map Subtype.val Subtype.val
  have cp : Continuous p := continuous_subtype_val.prodMap continuous_subtype_val
  have op : IsOpenMap p := hW.isOpenMap_subtype_val.prodMap hV.isOpenMap_subtype_val
  have d : p ⁻¹' A ∈ residual (W × V) :=
    ((tendsto_residual_of_isOpenMap cp op).eventually (eventuallyEqSet_iff.mp hAU)).mono
      fun q hq => hq.mpr (hbox ⟨q.1.property,q.2.property⟩)
  obtain ⟨L,_,hcarry,hcof⟩ := compact_carriers I V hV ⟨y,hy⟩
  obtain ⟨C,hC,hsec⟩ := comeagre_sections_choose_compact d (· ∈ L) hcof
  obtain ⟨g,mg,hg⟩ := hcarry C hC
  obtain ⟨D,hD,hGD,hd⟩ := mem_residual.mp hsec
  let B : Set Z := (Subtype.val : W → Z) '' D
  have mB : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image' hGD.measurableSet
  have nB : ¬ IsMeagre B := by
    intro h
    have nD : IsMeagre D := by
      simpa only [B,Subtype.val_injective.preimage_image] using
        h.preimage_of_isOpenMap continuous_subtype_val hW.isOpenMap_subtype_val
    obtain ⟨w,hwd,hw⟩ := (dense_of_mem_residual (inter_mem (residual_of_dense_Gδ hGD hd) nD)).nonempty
    exact hw hwd
  obtain ⟨f,mf,hf,hfE⟩ := hE B mB nB
  refine ⟨fun x => (f x.1,(g x.2).val.val),(mf.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp (mg.comp measurable_snd))),?_,
    fun x y => and_congr (hfE _ _) (hg _ _)⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,hw,hf'⟩ := hf (mem_range_self x.1)
  change (f x.1,(g x.2).val.val) ∈ A
  rw [← hf']
  exact hD hw (g x.2).val (g x.2).property

/-- Transport the full Borel test through the product isomorphism. -/
private theorem transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {F : X → X → Prop} {G : Y → Y → Prop} (b : X ≃ₜ Y)
    (hb : ∀ x y, F x y ↔ G (b x) (b y)) (hF : Retains F) : Retains G := by
  intro A mA nA
  have n : ¬ IsMeagre (b ⁻¹' A) := by
    intro h
    apply nA
    have eq : b.symm ⁻¹' (b ⁻¹' A) = A := by ext y; simp
    rw [← eq]
    exact h.preimage_of_isOpenMap b.symm.continuous b.symm.isOpenMap
  obtain ⟨f,hf,hA,h⟩ := hF _ (mA.preimage b.measurable) n
  refine ⟨b ∘ f ∘ b.symm,b.measurable.comp (hf.comp b.symm.measurable),
    range_subset_iff.mpr fun y => hA (mem_range_self (b.symm y)),?_⟩
  intro x y
  have he := (hb (b.symm x) (b.symm y)).symm.trans
    ((h _ _).trans (hb _ _))
  simpa only [b.apply_symm_apply,comp_apply] using he

/-- Section 9.4.1(i). The product ranges over any nonempty countable index set,
including finite sets. The final factor is arbitrary in a witnessing Polish
presentation. Its graph need not be Borel for the retention implication. -/
theorem classification_clause_i :
    (∀ I : BorelNatIdeal,
      PolishSpace Base ∧ Equivalence (IdealHead I) ∧
      MeasurableSet {p : Base × Base | IdealHead I p.1 p.2} ∧
      (∀ V : Set Base, IsOpen V → V.Nonempty →
        ∃ A : Set (Candidate V), AnalyticSet A ∧ cofinalFamily (comparison I) A) ∧
      Retains (IdealHead I)) ∧
    (∀ (K : Type u) [Countable K] [Nonempty K] (J : K → BorelNatIdeal),
      (∃ (I : BorelNatIdeal) (b : Base ≃ₜ (K → Base)),
        ∀ x y, IdealHead I x y ↔ family J (b x) (b y)) ∧
      PolishSpace (K → Base) ∧ Retains (family J) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        (E : Z → Z → Prop), Retains E →
          Retains (fun x y : Z × (K → Base) => E x.1 y.1 ∧ family J x.2 y.2)) := by
  refine ⟨fun I => ⟨PolishSpace.mk,idealHead_eqv I,idealHead_borel I,
    compact_carriers I,copy_idealHead_nonmeagre I⟩,?_⟩
  intro K _ _ J
  let : BorelSpace Base := Pi.borelSpace (X := fun _ : ℕ => Row)
  let : SecondCountableTopology Base := inferInstance
  let : BorelSpace (K → Base) := Pi.borelSpace (X := fun _ : K => Base)
  let e : K × ℕ ≃ ℕ := Classical.choice inferInstance
  have iso := unflatten_iff J e
  refine ⟨⟨joined J e,unflatten e,iso⟩,PolishSpace.mk,
    transport (unflatten e) iso (copy_idealHead_nonmeagre _),?_⟩
  intro Z _ _ _ _ E hE
  exact transport ((Homeomorph.refl Z).prodCongr (unflatten e))
    (fun x y => and_congr_right fun _ => iso x.2 y.2) (extra_factor E hE (joined J e))

#print axioms unflatten_iff
#print axioms extra_factor
#print axioms classification_clause_i

end
end InvariantsUniversality.MarkedFreeze.Compact941
