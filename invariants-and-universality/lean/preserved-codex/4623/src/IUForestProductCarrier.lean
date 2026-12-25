import IUForestProductDegree
import IUPrintedForestGenericCutStock
import IUCategoryProjectionPreservingAbsorptionStock

/-! The injective diagram product in its original subspace topology. -/
namespace InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
open Set Function MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
universe u v w

variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)

def onGeneric := Chapter1.restrictRel (F.Prefix F.height) F.genericSpace

theorem generic_gdelta : IsGδ F.genericSpace := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  have e : F.genericSpace = ⋂ m, (fun x : F.Space => x m) ⁻¹' printedGenericDiagrams (F.diagram m) := by
    ext x
    rw [mem_iInter]; rfl
  rw [e]
  exact IsGδ.iInter fun m =>
    (printedGenericDiagrams_isGdelta (F.diagram m)).preimage (continuous_apply m)

theorem generic_polish : PolishSpace F.genericSpace := by
  let _ : PolishSpace F.Space := F.space_polish
  exact CategoryAbsorption.gdelta_subtype_polish F.generic_gdelta

theorem generic_nonempty : Nonempty F.genericSpace := by
  let _ : PolishSpace F.Space := F.space_polish
  let _ : Nonempty F.Space := ⟨fun m => diagramDefault (F.diagram m)⟩
  exact (dense_of_mem_residual F.genericSpace_residual).nonempty.to_subtype

omit [Countable M] in
theorem onGeneric_equivalence : Equivalence F.onGeneric := by
  have h (m : M) := prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (F.height m)
  exact ⟨fun _ m => (h m).refl _, fun e m => (h m).symm (e m),
    fun e f m => (h m).trans (e m) (f m)⟩

theorem onGeneric_borel :
    MeasurableSet {p : F.genericSpace × F.genericSpace | F.onGeneric p.1 p.2} := by
  let proj (m : M) (p : F.genericSpace × F.genericSpace) := (p.1.1 m, p.2.1 m)
  have mp (m : M) : Measurable (proj m) :=
    ((measurable_pi_apply m).comp measurable_fst.subtype_val).prodMk
      ((measurable_pi_apply m).comp measurable_snd.subtype_val)
  change MeasurableSet {p : F.genericSpace × F.genericSpace |
    ∀ m, Interval.Prefix (F.diagram m) (F.height m) (p.1.1 m) (p.2.1 m)}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun m =>
    mp m (prefixBorel (F.ladder m) (F.count m) (F.diagram m) (F.height m))

/-- A vacuous product is used only when the list of positive heights is empty. -/
theorem empty_product [IsEmpty M]
    {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {E : Chapter1.Relation Z} (hE : MeagerSpectrum.Retains E) :
    MeagerSpectrum.Retains (MeagerSpectrum.Times E F.onGeneric) := by
  let _ : Nonempty F.genericSpace := F.generic_nonempty
  let _ : Subsingleton F.genericSpace := ⟨fun _ _ => Subtype.ext (funext fun i => isEmptyElim i)⟩
  let _ : Unique F.genericSpace := uniqueOfSubsingleton (Classical.arbitrary _)
  intro D mD nD
  let j := (Homeomorph.prodUnique Z F.genericSpace).symm
  have mj : Measurable j := measurable_id.prodMk measurable_const
  have hA : ¬ IsMeagre (j ⁻¹' D) := by
    intro h
    have h' := h.preimage_of_isOpenMap j.symm.continuous j.symm.isOpenMap
    have eq : j.symm ⁻¹' (j ⁻¹' D) = D := by ext x; simp
    exact nD (eq ▸ h')
  obtain ⟨r,mr,er⟩ := hE _ (mj mD) hA
  exact ⟨fun p => ⟨j (r p.1).1,(r p.1).2⟩, (mj.comp (mr.subtype_val.comp measurable_fst)).subtype_mk,
    fun p q => (er p.1 q.1).and ⟨fun _ i => isEmptyElim i,fun _ i => isEmptyElim i⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
