import RawEnumeration

/-! §16.3.1. From a named list to its range as a small named set. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU1631
open Cardinal EastonBV EastonBV.Name
universe u

theorem range_mem {B J : Type u} [CompleteBooleanAlgebra B] (f : J → Name B)
    (y : Name B) : mem y (namedFamilyValues f) = ⨆ j, beq y (f j) := by
  change (⨆ j, (⊤ : B) ⊓ beq y (f j)) = _
  simp only [top_inf_eq]

/-- The checked ordinal graph witnesses the internal size bound, even
when the list has repetitions or its entries agree only locally. -/
theorem range_small {B : Type u} [CompleteBooleanAlgebra B] {μ : Cardinal.{u}}
    (f : μ.ord.ToType → Name B) (j : μ.ord.ToType) :
    IU1632.Raw.smallValue (namedFamilyValues f) μ = ⊤ := by
  let G := namedFamilyGraph (ordLabel μ.ord) f
  have graphAt (i a : Name B) : mem (pair i a) G =
      ⨆ k, beq i (check (ordLabel μ.ord k)) ⊓ beq a (f k) := by
    change (⨆ k, (⊤ : B) ⊓ beq (pair i a) (pair (check (ordLabel μ.ord k)) (f k))) = _
    simp only [top_inf_eq, canonicalPair_beq_eq]
  have single (i a b : Name B) : mem (pair i a) G ⊓ mem (pair i b) G ≤ beq a b := by
    rw [graphAt i a, iSup_inf_eq]
    refine iSup_le fun k => ?_
    have h : beq i (check (ordLabel μ.ord k)) ⊓ mem (pair i b) G ≤ beq (f k) b :=
      (predicate_graph G b i (check (ordLabel μ.ord k))).trans_eq
        ((namedFamilyGraph_read (ordLabel μ.ord) f (ordLabel_inj μ.ord) k b).trans
          (beq_symm _ _))
    exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h)).trans
        (beq_trans _ _ _)
  refine top_unique (le_inf (le_iSup_of_le (f j) ?_) (le_iSup_of_le G (le_inf ?_ ?_)))
  · rw [range_mem]
    exact le_iSup_of_le j (beq_refl _).ge
  · exact le_iInf fun i => le_himp_iff.mpr (le_iInf fun a =>
      le_himp_iff.mpr (le_iInf fun b => le_himp_iff.mpr
        (le_himp_iff.mpr (inf_le_right.trans (single i a b)))))
  · refine le_iInf fun a => le_himp_iff.mpr ?_
    rw [top_inf_eq, range_mem]
    refine iSup_le fun k => le_iSup_of_le (check (ordLabel μ.ord k)) ?_
    rw [checkedRoster_mem_at, top_inf_eq]
    exact (namedFamilyGraph_read (ordLabel μ.ord) f (ordLabel_inj μ.ord) k a).ge

end IU1631

#print axioms IU1631.range_mem
#print axioms IU1631.range_small
