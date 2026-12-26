import IU1637Omitted
import ExactTransfer1631

/-!
# Ordinal maps and their Boolean partitions

Read every ordinal value using the checked labels of §16.3.1.
A name typed just below p yields a total partition agreeing there.
Conversely the mixed graph of a partition is typed everywhere.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU1637.Normal
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632

variable {P : Type u} [Preorder P] {a b : Cardinal.{u}}
  {p : PosetRO P} {F : Name (PosetRO P)}

noncomputable def labelCell (F : Name (PosetRO P)) (i : Carrier a) (k : Carrier b) :
    PosetRO P :=
  beq (Raw.read F i) (check (ordLabel b.ord k))

/-- Substitution in equality on a fixed Boolean condition. -/
theorem local_beq {x y : Name (PosetRO P)} (h : p ≤ beq x y) (z : Name (PosetRO P)) :
    p ⊓ beq x z = p ⊓ beq y z := by
  apply le_antisymm
  · exact le_inf inf_le_left ((inf_le_inf_right _ (h.trans_eq (beq_symm x y))).trans
      (beq_trans y x z))
  · exact le_inf inf_le_left ((inf_le_inf_right _ h).trans (beq_trans x y z))

/-- The default label is used only off p, uniformly for the entire map. -/
theorem local_labels (hb : ℵ₀ ≤ b) (hf : p ≤ IU1631.typed (Carrier a) b F) :
    ∃ D : Labels P a b, ∀ i k, p ⊓ D.cell i k = p ⊓ labelCell F i k := by
  obtain ⟨d⟩ := nonempty_ord_toType (aleph0_pos.trans_le hb).ne'
  let D : Labels P a b :=
    ⟨fun i => (array d hf i).piece, fun i => (array d hf i).total,
      fun i _ _ h => (array d hf i).apart h⟩
  refine ⟨D, fun i k => ?_⟩
  change p ⊓ (array d hf i).piece k = p ⊓ beq (Raw.read F i) (check (ordLabel b.ord k))
  rw [← denote_at]
  exact (local_beq (array_at d hf i) _).symm

/-- Realize the given cells exactly, also for an empty argument type. -/
theorem labels_graph (D : Labels P a b) :
    ∃ F : Name (PosetRO P), typed (Carrier a) b F = ⊤ ∧
      ∀ i k, labelCell F i k = D.cell i k := by
  let row (i : Carrier a) : Index (PosetRO P) (Carrier b) :=
    ⟨D.cell i, D.total i, fun {_ _} h => D.unique i _ _ h⟩
  let f (i : Carrier a) := denote (row i)
  refine ⟨graph f, graph_typed f (fun i => denote_mem (row i)), fun i k => ?_⟩
  have h := local_beq (graph_read f i).ge (check (ordLabel b.ord k))
  rw [top_inf_eq, top_inf_eq] at h
  exact h.trans (denote_at (row i) k)

end IU1637.Normal
