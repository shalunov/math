import IUForestProductDegree
import IUPrintedCompactRectangleCriterionStock
import Mathlib.Topology.MetricSpace.PiNat

/-! A single compact image for the rank-zero case of Corollary 4.6.2. -/
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Function MeasureTheory Filter Topology TopologicalSpace Chapter4.CompactRectangles
open scoped Classical
noncomputable section
universe w

variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {E : Chapter1.Relation Z}

/-- Use retention on the image in Z of the dense Gδ parameter set. -/
theorem Retains.into_dense {W : Set Z} (hE : Retains E) (oW : IsOpen W) (nW : W.Nonempty)
    {B : Set W} (gB : IsGδ B) (dB : Dense B) :
    ∃ r : Z → B, Measurable r ∧ ∀ x y, E x y ↔ E (r x).1.1 (r y).1.1 := by
  let _ : PolishSpace W := oW.polishSpace
  let _ : Nonempty W := nW.to_subtype
  let A := (Subtype.val : W → Z) '' B
  have mA : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe oW.measurableSet).measurableSet_image' gB.measurableSet
  have nA : ¬ IsMeagre A := by
    intro hm
    have hB : IsMeagre B := by
      simpa only [A,Subtype.val_injective.preimage_image] using
        hm.preimage_of_isOpenMap continuous_subtype_val oW.isOpenMap_subtype_val
    obtain ⟨x,hx⟩ := (dense_of_mem_residual (inter_mem (residual_of_dense_Gδ gB dB) hB)).nonempty
    exact hx.2 hx.1
  obtain ⟨r,mr,hr⟩ := hE A mA nA
  let b (x : Z) : W := ⟨(r x).1, (Subtype.coe_image_subset _ _) (r x).2⟩
  have hb (x : Z) : b x ∈ B := by
    obtain ⟨t,ht,he⟩ := (r x).2
    exact (Subtype.ext he : t = b x) ▸ ht
  exact ⟨fun x => ⟨b x,hb x⟩, mr.subtype_val.subtype_mk.subtype_mk, hr⟩

/-- The compact-cell argument with one continuous injection of Cantor space.
    Its entire image lies in each selected section. -/
theorem Retains.times_cantor (hE : Retains E)
    (hC : ∀ A : Set (ℕ → Bool), ¬ IsMeagre A → BaireMeasurableSet A →
      ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ Injective f ∧ range f ⊆ A ∧
        ∀ x y, x = y ↔ f x = f y) :
    Retains (Times E (@Eq (ℕ → Bool))) := by
  let C := ℕ → Bool
  let _ : PolishSpace C := PolishSpace.mk
  let good (K : Set C) := ∃ f : C → C, Continuous f ∧ Injective f ∧ K = range f
  have carriers : CompactCarriersNonmeagerOf good := by
    intro A mA nA
    obtain ⟨f,cf,if',hf,_⟩ := hC A nA mA.baireMeasurableSet
    exact ⟨range f,isCompact_range cf,hf,f,cf,if',rfl⟩
  have cells := (compactRectanglePropertyOf_iff_nonmeager.{w} good).mpr carriers
  intro D mD nD
  obtain ⟨U,oU,⟨⟨z,x⟩,hx⟩,hu⟩ := nonmeager_borel_local_comeager D mD nD
  obtain ⟨W,T,oW,oT,hW,hT,hWT⟩ := isOpen_prod_iff.mp oU z x hx
  obtain ⟨_,⟨p,n,rfl⟩,hV,hVT⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hT oT
  let V := PiNat.cylinder p n
  have oV : IsOpen V := PiNat.isOpen_cylinder (fun _ => Bool) p n
  have hWV : W ×ˢ V ⊆ U := fun _ h => hWT ⟨h.1,hVT h.2⟩
  let _ : PolishSpace W := oW.polishSpace
  let _ : Nonempty W := ⟨⟨z,hW⟩⟩
  let d (p : W × V) : U := ⟨(p.1.1,p.2.1),hWV ⟨p.1.2,p.2.2⟩⟩
  have cd : Continuous d :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have od : IsOpenMap d :=
    (oW.isOpenMap_subtype_val.prodMap oV.isOpenMap_subtype_val).subtype_mk _
  let A : Set (W × V) := {p | (p.1.1,p.2.1) ∈ D}
  have mA : MeasurableSet A := ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)) mD
  have rA : A ∈ residual (W × V) := tendsto_residual_of_isOpenMap cd od hu
  obtain ⟨K,_,kV,⟨f,cf,if',rfl⟩,hSec⟩ := cells W V oV ⟨x,hV⟩ A mA rA
  obtain ⟨B,hB,gB,dB⟩ := mem_residual.mp hSec
  obtain ⟨r,mr,er⟩ := hE.into_dense oW ⟨z,hW⟩ gB dB
  have hOut (p : Z × C) : ((r p.1).1.1,f p.2) ∈ D :=
    hB (r p.1).2 ⟨f p.2,kV (mem_range_self p.2)⟩ (mem_range_self p.2)
  exact ⟨fun p => ⟨_,hOut p⟩,
    ((mr.subtype_val.subtype_val.comp measurable_fst).prodMk
      (cf.measurable.comp measurable_snd)).subtype_mk,
    fun p q => (er p.1 q.1).and if'.eq_iff.symm⟩

end
end InvariantsUniversality.Chapter4.MeagerSpectrum
