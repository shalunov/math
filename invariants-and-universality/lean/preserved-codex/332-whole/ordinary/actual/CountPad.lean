import CountConnect
import IU311FiniteSymbols

namespace InvariantsUniversality.CountArity.Dock.Bind
open Set Function
open scoped Classical
noncomputable section

/-- The two option representations induce exactly the same measurable sets. -/
theorem sameOption : IU311FiniteSymbols.paddedSpace =
    (inferInstance : MeasurableSpace (Option Cantor)) := by
  have cs : Continuous (some : Cantor → Option Cantor) :=
    tag_closed_embedding.isInducing.continuous_iff.mpr (continuous_const.prodMk continuous_id)
  have emb := cs.measurable.measurableEmbedding (Option.some_injective Cantor)
  have aux (s : Set (Option Cantor)) (hs : none ∉ s) :
      @MeasurableSet _ IU311FiniteSymbols.paddedSpace s ↔ MeasurableSet s := by
    constructor
    · intro h
      apply (emb.measurableSet_image' (h.preimage IU311FiniteSymbols.measurable_some)).congr
      ext o
      cases o <;> simp [hs]
    · intro h
      refine ⟨Sum.inl '' (some ⁻¹' s),(h.preimage cs.measurable).inl_image,?_⟩
      ext o
      cases o <;> simp [hs]
  apply MeasurableSpace.ext
  intro s
  by_cases h : none ∈ s
  · exact ⟨fun p => by simpa using ((aux sᶜ (not_not.mpr h)).mp p.compl).compl,
      fun p => by simpa using ((aux sᶜ (not_not.mpr h)).mpr p.compl).compl⟩
  exact aux s h

def defaultName : Names := Join.name 0 0

def total : Row → Names := extend (Subtype.val : Names → Row) id (fun _ => defaultName)

theorem total_meas : Measurable total :=
  (MeasurableEmbedding.subtype_coe read_infinite).measurable_extend measurable_id measurable_const

theorem total_eq {b : Row} (hb : (read b).Infinite) : total b = ⟨b,hb⟩ :=
  (Subtype.val_injective : Injective (Subtype.val : Names → Row)).extend_apply
    id (fun _ => defaultName) (⟨b,hb⟩ : Names)

def duo {Z : Type} (s t : Z) (d : s ≠ t) : Fin 2 ↪ Z :=
  ⟨fun i => if i = 0 then s else t, by
    intro i j h
    dsimp only at h
    split at h <;> split at h
    · exact ‹i = 0›.trans ‹j = 0›.symm
    · exact (d h).elim
    · exact (d h.symm).elim
    · omega⟩

theorem duo_zero {Z : Type} {s t : Z} (d : s ≠ t) : duo s t d 0 = s := rfl
theorem duo_one {Z : Type} {s t : Z} (d : s ≠ t) : duo s t d 1 = t := rfl

end
end InvariantsUniversality.CountArity.Dock.Bind
