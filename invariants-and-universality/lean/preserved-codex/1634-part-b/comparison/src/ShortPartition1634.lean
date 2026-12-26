import ExactTransfer1631

/-! §16.3.4. Cardinal preservation and non-surjectivity of partitions.
The two directions use the public collapse formula on unrestricted
W-names. Neither the smaller ordinal nor the covering graph is fixed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- A list of partitions gives an actual named graph on the checked
ordinal of its length. Coverage of all checked colors suffices to cover
an arbitrary name locally in the checked cardinal. -/
theorem noShortPartition (hh : (cardinalCollapseTruth κ : B) = ⊥)
    (hi : #I < κ) (x : I → Index B (Color κ)) :
    (⨅ i, ⨆ j, (x j).piece i) = ⊥ := by
  let d := (#I).ord
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#I))
  let f (j : d.ToType) := denote (x (e j))
  let G := namedFamilyGraph (ordLabel d) f
  let A : Name B := check (ordPreset κ.ord)
  let J : Name B := check (ordPreset d)
  have hj : mem J A = ⊤ := by
    rw [show A = check (ordPreset κ.ord) from rfl,checkedRoster_mem]
    let t := Ordinal.ToType.mk (⟨d,ord_lt_ord.mpr hi⟩ : Set.Iio κ.ord)
    have he : ordLabel κ.ord t = ordPreset d := by
      simp only [t,ordLabel,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
    exact top_unique (le_iSup_of_le t (by rw [he]; exact (beq_refl J).ge))
  let s := ⨅ i, ⨆ j, (x j).piece i
  have single (i a b : Name B) : mem i J ⊓ (mem (pair i a) G ⊓ mem (pair i b) G) ≤ beq a b := by
    unfold J
    rw [checkedRoster_mem,iSup_inf_eq]
    refine iSup_le fun k => ?_
    have h (w : Name B) : beq i (check (ordLabel d k)) ⊓ mem (pair i w) G ≤ beq w (f k) :=
      (predicate_graph G w i (check (ordLabel d k))).trans_eq
        (namedFamilyGraph_read (ordLabel d) f (ordLabel_inj d) k w)
    exact (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (h a))
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
        ((h b).trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)
  refine bot_unique (le_trans ?_ hh.le)
  refine le_iSup_of_le J (le_inf (le_top.trans hj.ge) (le_iSup_of_le G (le_inf ?_ ?_)))
  · refine le_iInf fun i => le_himp_iff.mpr (le_iInf fun a =>
      le_himp_iff.mpr (le_iInf fun b => le_himp_iff.mpr (le_himp_iff.mpr ?_)))
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      inf_le_right).trans (single i a b)
  · refine le_iInf fun a => le_himp_iff.mpr ?_
    rw [checkedRoster_mem,inf_iSup_eq]
    refine iSup_le fun i => (inf_le_inf_right _ (iInf_le _ i)).trans ?_
    rw [iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le (check (ordLabel d (e.symm j))) ?_
    rw [checkedRoster_mem_at,top_inf_eq,namedFamilyGraph_read _ _ (ordLabel_inj _)]
    unfold f
    rw [e.apply_symm_apply,← denote_at,beq_symm (denote (x j)),inf_comm]
    exact beq_trans _ _ _

/-- Partial rows can be completed outside the region of definition. -/
theorem noShortMatrix (hh : (cardinalCollapseTruth κ : B) = ⊥)
    (hi : #I < κ) (f : I → Color κ → B)
    (hu : ∀ i x y, x ≠ y → Disjoint (f i x) (f i y)) :
    (⨅ x, ⨆ i, f i x) = ⊥ := by
  obtain ⟨d⟩ := nonempty_ord_toType (bot_le.trans_lt hi).ne'
  choose g ht hg hfg using fun i => totalize_partial d (f i) (hu i)
  let x (i : I) : Index B (Color κ) := ⟨g i,ht i,fun _ _ h => hg i _ _ h⟩
  exact bot_unique ((iInf_mono fun j => iSup_mono fun i => hfg i j).trans
    (noShortPartition hh hi x).le)

end IU1634
end
