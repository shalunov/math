import IUPrintedSmallForcing1771

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 950000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

variable {Q V : Type u} [Preorder Q] {L : V → PSet.{u}}
local notation "B" => PosetRO Q
local notation "N" => Name B

theorem graph_dense_equal {U : Type u} [Preorder U] (A D : PosetRO U)
    (h : ∀ p : U, ∃ q ≤ p, condition q ⊓ A = condition q ⊓ D) : A = D := by
  apply le_antisymm <;> apply le_of_positive_dense <;> intro p hp <;>
    obtain ⟨q,hq,he⟩ := h p <;> refine ⟨q,hq,(condition_le_iff _ _).1 ?_⟩
  · have hqa : condition q ≤ A := (condition_mono hq).trans ((condition_le_iff _ _).2 hp)
    exact (inf_eq_left.2 hqa).symm.trans_le (he.trans_le inf_le_right)
  · have hqd : condition q ≤ D := (condition_mono hq).trans ((condition_le_iff _ _).2 hp)
    exact (inf_eq_left.2 hqd).symm.trans_le (he.symm.trans_le inf_le_right)

theorem image_cover {p : Q} {z : N} (h : condition p ≤ mem z (check (ProofRoster V L))) :
    condition p ≤ ⨆ i, beq z (check (L i)) := by
  change condition p ≤ ⨆ i : V, (⊤ : B) ⊓ beq z (check (L i)) at h
  simpa only [top_inf_eq] using h

/-- A local induced embedding fixes both signs of a cross edge under
a common decision of the two possibly mixed vertex names. -/
theorem cross_sign (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {G H : BooleanSimpleGraph B V} {p q : Q} {f : V → N}
    (h : LocalNamedEmbedding L p G H f) (hq : q ≤ p) {j b x y : V}
    (hx : condition q ≤ beq (f j) (check (L x)))
    (hy : condition q ≤ beq (f b) (check (L y))) :
    condition q ⊓ G.bit j b = condition q ⊓ H.bit x y := by
  have he : condition q ⊓ G.bit j b = condition q ⊓ mem (pair (f j) (f b)) (H.readGraph L) := by
    have e := congrArg (condition q ⊓ ·) (h.2.2 j b)
    simpa only [← inf_assoc,inf_eq_left.2 (condition_mono hq)] using e
  rw [he,BooleanSimpleGraph.readGraph,← ground_graphMatrix_read L hl H.bit x y]
  have hj := pair_congr hx hy
  exact le_antisymm
    (le_inf inf_le_left ((inf_le_inf hj le_rfl).trans (mem_congr_item _ _ _)))
    (le_inf inf_le_left ((inf_le_inf (hj.trans (beq_symm _ _).le) le_rfl).trans
      (mem_congr_item _ _ _)))

#print axioms graph_dense_equal
#print axioms image_cover
#print axioms cross_sign
end MixedBV
end
