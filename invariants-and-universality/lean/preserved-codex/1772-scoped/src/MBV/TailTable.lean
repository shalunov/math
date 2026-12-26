import MBV.TailUpper

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Order EastonGround EastonBV EastonBV.Name
variable {P V : Type u} [Preorder P]

/-- Read each row on the checked roster, then use the row vertex as
the default when completing its partial function outside the context.
The completed table agrees on c with every checked assignment. -/
theorem EmbeddingAt.table {L : V → PSet.{u}} {c : PosetRO P}
    {X Y E : Name (PosetRO P)}
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y) (h : EmbeddingAt L c X Y E) :
    ∃ f : V → V → PosetRO P, Functional f ∧
      ∀ x i, c ⊓ f x i = c ⊓ assignedPairRead L E x (check (L i)) := by
  let g (x i : V) := c ⊓ assignedPairRead L E x (check (L i))
  have covers (x : V) : c ≤ ⨆ i, g x i := by
    unfold g
    rw [← inf_iSup_eq]
    refine le_inf le_rfl ((h.total x).trans (iSup_le fun z => ?_))
    rw [roster_at,iSup_inf_eq]
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    have he : beq z (check (L i)) ≤ beq (check (L x)) (check (L x)) := by
      rw [beq_refl]
      exact le_top
    exact (inf_le_inf (pair_congr he le_rfl) le_rfl).trans (mem_congr_item _ _ _)
  have single (x i j : V) (ne : i ≠ j) : Disjoint (g x i) (g x j) := by
    apply disjoint_iff_inf_le.mpr
    apply (inf_le_inf le_rfl inf_le_right).trans
    apply (h.fibre x (check (L i)) (check (L j))).trans
    rw [check_beq,ite_eq_right (fun e => ne (hl i j e))]
  choose f ft fs more using fun x => totalize_partial x (g x) (single x)
  refine ⟨f,⟨ft,fs⟩,?_⟩
  intro x i
  refine le_antisymm ?_ (le_inf inf_le_left (more x i))
  apply (inf_le_inf (covers x) le_rfl).trans
  rw [iSup_inf_eq]
  apply iSup_le
  intro j
  rcases eq_or_ne j i with rfl | ne
  · exact inf_le_left
  exact ((inf_le_inf (more x j) le_rfl).trans
    (disjoint_iff_inf_le.mp (fs x j i ne))).trans bot_le

#check EmbeddingAt.table
#print axioms EmbeddingAt.table
end MixedBV
end
