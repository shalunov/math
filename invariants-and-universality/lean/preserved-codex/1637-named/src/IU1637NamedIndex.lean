import IU1637Omitted
import ExactTransfer1631

/-! An ordinal list for one arbitrary set name, on its original Boolean condition.
The graph can vary on Boolean pieces. All occurrences of a name are on the
same carrier as in §16.3.1. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {μ : Cardinal.{u}} {p : PosetRO P}
  {M L : Name (PosetRO P)}

structure Indexing (μ : Cardinal.{u}) (p : PosetRO P) (M L : Name (PosetRO P)) : Prop where
  reads : p ≤ Raw.reads (Carrier μ) L
  member : ∀ i : Carrier μ, p ≤ mem (Raw.read L i) M
  full : ∀ x, p ⊓ mem x M ≤ ⨆ i : Carrier μ, beq x (Raw.read L i)

theorem named_index (hp : ⊥ < p) (hs : p ≤ Raw.smallValue M μ) :
    ∃ L : Name (PosetRO P), Indexing μ p M L := by
  obtain ⟨e,he,hall⟩ := Raw.enumerate hp hs
  refine ⟨graph e, le_top.trans (Raw.family_graph e).1.ge, fun i => ?_, fun x => ?_⟩
  · exact (le_inf (le_top.trans ((graph_read e i).ge.trans_eq (beq_symm _ _))) (he i)).trans
      (mem_congr_item _ _ _)
  · exact (hall x).trans (iSup_mono fun i =>
      (le_inf le_rfl (le_top.trans ((graph_read e i).ge.trans_eq (beq_symm _ _)))).trans
        (beq_trans _ _ _))

theorem Indexing.exact (h : Indexing μ p M L) (x : Name (PosetRO P)) :
    p ⊓ mem x M = p ⊓ ⨆ i : Carrier μ, beq x (Raw.read L i) := by
  refine le_antisymm (le_inf inf_le_left (h.full x)) (le_inf inf_le_left ?_)
  rw [inf_iSup_eq]
  exact iSup_le fun i => (le_inf (inf_le_right.trans_eq (beq_symm _ _))
    (inf_le_left.trans (h.member i))).trans (mem_congr_item _ _ _)

end IU1637.Normal
